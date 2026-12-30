import SharedWalk
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Compressing a profile after binary generation (BitScale, Theorem 3.2).
Use longest paths instead of components and spanning trees. Each essential
binary term separates a comparison that no other retained term separates.
Vanishing on one longest path removes enough coordinates for the peak m. -/
namespace BitScale.Compression
open KleinSwap SharedWalk Finset
variable {V I : Type} {G : V → V → Prop}

theorem dagOfRank (rank : V → ℕ) (top : ∀ x y, G x y → rank x < rank y) :
    Acyclic G := by
  have h {s t : V} {p} (a : Walk G s t p) :
      rank s + p.length ≤ rank t := by
    induction a with
    | nil => simp
    | step e _ ih => have h := top _ _ e; simp only [List.length_cons]; omega
  intro x p path
  have b := h path
  exact List.length_eq_zero_iff.mp (by omega)

theorem longest [Fintype V] (dag : Acyclic G) :
    ∃ (d : V → ℤ) (l : Route V),
       (∀ x, 0 ≤ d x ∧ d x ≤ l.length) ∧ (∀ x y, G x y → d x < d y) ∧
       l.Nodup ∧ (∀ e ∈ l, G e.1 e.2) ∧
       (∀ w : Edge V → ℝ, ∃ b : V → ℝ, ∀ e ∈ l, b e.2 - b e.1 = w e) := by
  classical
  by_cases full : Nonempty V
  case neg =>
    have empty (x : V) : False := full ⟨x⟩
    exact ⟨fun _ => 0,[],fun x => (empty x).elim,fun x => (empty x).elim,
      by simp,by simp,fun _ => ⟨fun _ => 0,by simp⟩⟩
  let vs := (univ : Finset V).toList
  have allV (x : V) : x ∈ vs := by simp [vs]
  have best (t : V) : ∃ p : Route V, (∃ s, Walk G s t p) ∧
      ∀ s q, Walk G s t q → q.length ≤ p.length := by
    obtain ⟨p,_,hp,b⟩ := listBest (candidates vs vs.length)
      (fun p => ∃ s, Walk G s t p) (fun p => -(p.length:ℤ))
      ⟨[],covers vs allV [] _ (by simp),t,.nil t⟩
    refine ⟨p,hp,?_⟩
    intro s q hq
    have len := (simpleDAG dag hq).length_le_of_subset (l₂:=vs) (fun _ _ => allV _)
    simp [vertices] at len
    have le := b q (covers vs allV q _ (by omega)) ⟨s,hq⟩
    omega
  choose p good bound using best
  obtain ⟨t,_,mt⟩ := exists_max_image univ (fun v => (p v).length) univ_nonempty
  obtain ⟨s,route⟩ := good t
  refine ⟨fun x => (p x).length,p t,?_,?_,?_,?_,?_⟩
  · intro x; have := mt x (mem_univ _); dsimp; omega
  · intro x y e
    obtain ⟨u,a⟩ := good x
    have q := bound y u _ (a.join (.step e (.nil y)))
    simp at q; dsimp; omega
  · exact List.Nodup.of_map Prod.fst (simpleDAG dag route).of_append_left
  · have ok {s t : V} {l : Route V} (h : Walk G s t l) : ∀ e ∈ l, G e.1 e.2 := by
      induction h with
      | nil => simp
      | step e _ ih =>
        intro a ha
        rcases List.mem_cons.mp ha with rfl|m
        · exact e
        · exact ih a m
    exact ok route
  · intro w
    have pathPotential {x y : V} {l : Route V} (h : Walk G x y l) :
        ∃ b : V → ℝ, ∀ e ∈ l, b e.2 - b e.1 = w e := by
      induction h with
      | nil => exact ⟨fun _ => 0,by simp⟩
      | @step u v y l edge tail ih =>
        obtain ⟨b,hb⟩ := ih
        have nx : u ∉ vertices y l := (List.nodup_cons.mp
          (show (u::vertices y l).Nodup from simpleDAG dag (.step edge tail))).1
        have nt {i j : V} {r : Route V} (walk : Walk G i j r) :
            i ∈ vertices j r ∧ ∀ e ∈ r, e.1 ∈ vertices j r ∧ e.2 ∈ vertices j r := by
          induction walk with
          | nil => simp [vertices]
          | @step a c d r _ _ ih' =>
            change a ∈ a :: vertices d r ∧ _
            refine ⟨by simp,?_⟩
            intro e he
            rcases List.mem_cons.mp he with rfl | hm
            · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ ih'.1⟩
            · exact ⟨List.mem_cons_of_mem _ (ih'.2 e hm).1,List.mem_cons_of_mem _ (ih'.2 e hm).2⟩
        have ne {z : V} (h : z ∈ vertices y l) : z ≠ u := fun e => nx (e ▸ h)
        refine ⟨Function.update b u (b v - w (u,v)),?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl|hm
        · simp [Function.update_of_ne (ne (nt tail).1)]
        · obtain ⟨a,c⟩ := (nt tail).2 e hm
          rw [Function.update_of_ne (ne c),Function.update_of_ne (ne a),hb _ hm]
    exact pathPotential route
#print axioms longest
end BitScale.Compression

namespace BitScale.Compression
open KleinSwap SharedWalk Finset
variable {V I : Type} {G : V → V → Prop}

theorem pathSum {w : Edge V → ℝ} (a : I → Edge V → ℤ) (c : I → ℝ) (S : Finset I)
    (f : V → ℝ)
    (eq : ∀ u v, G u v → w (u,v) = f v - f u + ∑ i ∈ S, c i * (a i (u,v):ℝ))
    {x y : V} {p : Route V} (h : Walk G x y p) :
    cost w p = f y - f x + ∑ i ∈ S, c i * ((cost (a i) p : ℤ) : ℝ) := by
  induction h with
  | nil => simp [cost]
  | @step u v t p e _ ih =>
    have r : cost w ((u,v)::p) = w (u,v)+cost w p := by simp [cost]
    rw [r,eq u v e,ih]
    simp only [cost,List.map_cons,List.sum_cons,Int.cast_add,mul_add,sum_add_distrib]
    ring

def Separates (G : V → V → Prop) (root : V → Prop) (w : Edge V → ℝ)
    (a : I → Edge V → ℤ) (S : Finset I) :=
  ∀ x y p q, root x → Optimal G w x y p → Walk G x y q → cost w p < cost w q →
    ∃ i ∈ S, cost (a i) p < cost (a i) q

variable {root : V → Prop} {w : Edge V → ℝ} {a : I → Edge V → ℤ}

theorem genSeparates [Fintype I] (φ : V → ℝ) (c : I → ℝ)
    (rep : ∀ u v, G u v → w (u,v) = φ v - φ u + ∑ i, c i * (a i (u,v):ℝ))
    (keep : ∀ i s t p, root s → Optimal G w s t p → Optimal G (a i) s t p) :
    Separates G root w a univ := by
  intro x y p q r hp hq gap
  by_contra! h
  have eq (i : I) : cost (a i) p = cost (a i) q :=
    le_antisymm ((keep i _ _ _ r hp).2 q hq) (h i (mem_univ _))
  rw [pathSum a c univ φ rep hp.1,pathSum a c univ φ rep hq] at gap
  simp_rw [eq] at gap
  exact lt_irrefl _ gap

theorem minimal [Fintype I] (h : Separates G root w a univ) :
    ∃ S : Finset I, Separates G root w a S ∧
      ∀ i ∈ S, ∃ x y p q, root x ∧ Optimal G w x y p ∧ Walk G x y q ∧
        cost (a i) p < cost (a i) q ∧
        ∀ j ∈ S, j ≠ i → cost (a j) q ≤ cost (a j) p := by
  classical
  let U := (univ : Finset I).powerset.filter (Separates G root w a)
  obtain ⟨S,m,best⟩ := exists_min_image U Finset.card ⟨univ,by simp [U,h]⟩
  have sep := (mem_filter.mp m).2
  refine ⟨S,sep,?_⟩
  intro i hi
  have bad : ¬ Separates G root w a (S.erase i) :=
    fun e => (not_le.mpr (card_erase_lt_of_mem hi)) (best _ (mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _),e⟩))
  unfold Separates at bad
  push Not at bad
  obtain ⟨x,y,p,q,r,hp,hq,gap,none⟩ := bad
  obtain ⟨j,hj,win⟩ := sep _ _ _ _ r hp hq gap
  have eq : j = i := by
    by_contra ne
    exact (not_le.mpr win) (none j (mem_erase.mpr ⟨ne,hj⟩))
  subst j
  exact ⟨x,y,p,q,r,hp,hq,win,fun j hj ne => none j (mem_erase.mpr ⟨ne,hj⟩)⟩

theorem dimension [Fintype V] [DecidableRel G] (S : Finset I)
    (keep : ∀ i s t p, root s → Optimal G w s t p → Optimal G (a i) s t p)
    (essential : ∀ i ∈ S, ∃ x y p q, root x ∧ Optimal G w x y p ∧ Walk G x y q ∧
        cost (a i) p < cost (a i) q ∧
        ∀ j ∈ S, j ≠ i → cost (a j) q ≤ cost (a j) p)
    (l : Route V) (nd : l.Nodup) (valid : ∀ e ∈ l, G e.1 e.2)
    (prices : ∀ w : Edge V → ℝ, ∃ b : V → ℝ, ∀ e ∈ l, b e.2 - b e.1 = w e) :
    S.card + l.length ≤ (univ.filter (fun e : Edge V => G e.1 e.2)).card := by
  classical
  let E := univ.filter (fun e : Edge V => G e.1 e.2)
  let F := E \ l.toFinset
  choose b hb using fun i : ↥S => prices (fun e => (a i.val e : ℝ))
  let D : ↥S → ↥F → ℝ := fun i e => (a i.val e.val:ℝ) - (b i e.val.2 - b i e.val.1)
  have indep : LinearIndependent ℝ D := by
    apply Fintype.linearIndependent_iff.mpr
    intro c dep i
    have z (e : Edge V) (he : e ∈ E) :
        (∑ j, c j * ((a j.val e:ℝ) - (b j e.2 - b j e.1))) = 0 := by
      by_cases path : e ∈ l
      · apply sum_eq_zero
        intro j _
        rw [hb j e path]; ring
      · let m : ↥F := ⟨e,mem_sdiff.mpr ⟨he,by simpa using path⟩⟩
        have h := congrFun dep m
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
        exact h
    let φ := fun v => -(∑ j, c j * b j v)
    let A : ↥S → Edge V → ℤ := fun j => a j.val
    have eq (u v : V) (e : G u v) :
        (0:ℝ) = φ v - φ u + ∑ j, c j * (A j (u,v):ℝ) := by
      have t := z (u,v) (mem_filter.mpr ⟨mem_univ _,e⟩)
      simp only [mul_sub,sum_sub_distrib] at t
      unfold φ A
      linarith
    obtain ⟨x,y,p,q,r,hp,hq,gap,no⟩ := essential i.val i.property
    have ep := pathSum (w:=fun _ => 0) A c univ φ eq hp.1
    have eq' := pathSum (w:=fun _ => 0) A c univ φ eq hq
    have zero (r : Route V) : cost (fun _ => (0:ℝ)) r = 0 := by simp [cost]
    rw [zero] at ep eq'
    have cg : (∑ j, c j * (((cost (A j) q : ℤ) : ℝ) - ((cost (A j) p : ℤ):ℝ))) = 0 := by
      simp only [mul_sub,sum_sub_distrib]
      linarith
    rw [sum_eq_single_of_mem i (mem_univ i)] at cg
    · have nz : ((cost (A i) q : ℤ) : ℝ) - ((cost (A i) p : ℤ):ℝ) ≠ 0 :=
        ne_of_gt (sub_pos.mpr (by exact_mod_cast gap))
      exact (mul_eq_zero.mp cg).resolve_right nz
    · intro j _ ne
      have same : cost (A j) q = cost (A j) p :=
        le_antisymm (no j.val j.property (fun e => ne (Subtype.ext e)))
          ((keep j.val x y p r hp).2 q hq)
      rw [same]; ring
  have bound := indep.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at bound
  have hsub : l.toFinset ⊆ E := fun e he =>
    mem_filter.mpr ⟨mem_univ _,valid e (List.mem_toFinset.mp he)⟩
  change _ ≤ E.card
  unfold F at bound
  have h := card_le_card hsub
  rw [card_sdiff_of_subset hsub,List.toFinset_card_of_nodup nd] at bound
  rw [List.toFinset_card_of_nodup nd] at h
  omega
#print axioms dimension
end BitScale.Compression

namespace BitScale
open KleinSwap SharedWalk Finset Compression

theorem compressProfile {V J : Type} [Fintype V] [Fintype J]
    (G : V → V → Prop) [DecidableRel G] (rank : V → ℕ)
    (top : ∀ x y, G x y → rank x < rank y)
    (w : Edge V → ℝ) (pos : ∀ x y, G x y → 0 < w (x,y))
    (root : V → Prop) (a : J → Edge V → ℤ)
    (binary : ∀ i u v, G u v → a i (u,v) = 0 ∨ a i (u,v) = 1)
    (keep : ∀ i s t p, root s → Optimal G w s t p → Optimal G (a i) s t p)
    (φ : V → ℝ) (c : J → ℝ)
    (rep : ∀ u v, G u v → w (u,v) = φ v - φ u + ∑ i, c i * (a i (u,v):ℝ)) :
    ∃ W : Edge V → ℤ,
      (∀ u v, G u v → 1 ≤ W (u,v) ∧
        W (u,v) ≤ ((univ.filter (fun e : Edge V => G e.1 e.2)).card:ℤ)) ∧
      ∀ s t p, root s → (Optimal G w s t p ↔ Optimal G W s t p) := by
  classical
  obtain ⟨d,l,lim,inc,nd,valid,prices⟩ := longest (dagOfRank rank top)
  obtain ⟨S,sep,essential⟩ := Compression.minimal (genSeparates φ c rep keep)
  have size := Compression.dimension S keep essential l nd valid prices
  let W := fun e : Edge V => d e.2 - d e.1 + ∑ i ∈ S, a i e
  have val {x y p} (walk : Walk G x y p) :
      cost W p = d y - d x + ∑ i ∈ S, cost (a i) p := by
    induction walk with
    | nil => simp [cost]
    | @step u v t p e tail ih =>
      have eq : cost W ((u,v)::p) = W (u,v) + cost W p := by simp [cost]
      rw [eq,ih]
      simp only [cost,W,List.map_cons,List.sum_cons,Finset.sum_add_distrib]
      omega
  refine ⟨W,?_,?_⟩
  · intro u v e
    have up := inc u v e
    have low := (lim u).1
    have high := (lim v).2
    have bottom : 0 ≤ ∑ i ∈ S, a i (u,v) := by
      exact sum_nonneg (fun i _ => by rcases binary i u v e with h|h <;> simp [h])
    have upper : ∑ i ∈ S, a i (u,v) ≤ (S.card:ℤ) := by
      have ub : ∑ i ∈ S, a i (u,v) ≤ ∑ _i ∈ S, (1:ℤ) :=
        sum_le_sum (fun i _ => by rcases binary i u v e with h|h <;> simp [h])
      simpa using ub
    change 1 ≤ d v - d u + ∑ i ∈ S, a i (u,v) ∧ d v - d u + ∑ i ∈ S, a i (u,v) ≤ _
    omega
  · intro x y p r
    constructor
    · intro h
      refine ⟨h.1,fun q path => ?_⟩
      rw [val h.1,val path]
      exact add_le_add le_rfl (sum_le_sum (fun i _ => (keep i _ _ _ r h).2 q path))
    · intro h
      obtain ⟨q,old⟩ := existsOptimal (univ.toList) (by simp) pos h.1
      refine ⟨h.1,fun l hl => ?_⟩
      apply le_trans _ (old.2 _ hl)
      by_contra! worse
      obtain ⟨i,hi,lt⟩ := sep _ _ _ _ r old h.1 worse
      have strict := Finset.sum_lt_sum
        (fun j (_ : j ∈ S) => (keep j _ _ _ r old).2 p h.1) ⟨i,hi,lt⟩
      have win := h.2 q old.1
      rw [val h.1,val old.1] at win
      omega
#print axioms compressProfile
end BitScale
