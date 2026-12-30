import WidthProfile
namespace BitScale.Width
open KleinSwap Matrix Finset
theorem detCeiling (B : ℤ) (hb : 0 ≤ B) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (rows : ∀ i, ∑ j, |A i j| ≤ B) : |A.det| ≤ B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have minor (j : Fin (n+1)) :
        |(A.submatrix Fin.succ j.succAbove).det| ≤ B^n := by
      apply ih
      intro i
      have h := rows i.succ
      rw [Fin.sum_univ_succAbove _ j] at h
      simp only [submatrix_apply]
      linarith [abs_nonneg (A i.succ j)]
    rw [det_succ_row_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, |A 0 j| * B^n := by
        apply Finset.sum_le_sum
        intro j _
        simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact mul_le_mul_of_nonneg_left (minor j) (abs_nonneg _)
      _ ≤ B^(n+1) := by
        rw [← Finset.sum_mul,pow_succ,mul_comm (B^n)]
        exact mul_le_mul_of_nonneg_right (rows 0) (by positivity)

variable {n m : ℕ}
theorem unitMass (j : Fin m) : ∑ k, |unitRow j k| = 1 := by
  simp [unitRow,apply_ite abs]

theorem incMass (p : List (Fin m)) : ∑ j, |inc p j| = (p.length:ℤ) := by
  have h := incInt p (fun _ => 1)
  have abs (j) : |inc p j| = inc p j := abs_of_nonneg (by unfold inc; positivity)
  simp only [abs]
  simpa [dot] using h

theorem rowMass (e : Arcs n → Fin m) (P : Paths n)
    (length : ∀ s u, (P s u).length ≤ n) (i : Idx n m) :
    ∑ j, |recovery e P i j| ≤ (n:ℤ)*2+1 := by
  rcases i with j|⟨s,u,v⟩
  · rw [recovery,unitMass]; omega
  · have h (k : Fin m) : |recovery e P (.inr (s,u,v)) k| ≤
        |inc ((P s u).map e) k| + |inc ((P s v).map e) k| + |unitRow (e (u,v)) k| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    apply (sum_le_sum (s:=univ) (fun j _ => h j)).trans
    rw [sum_add_distrib,sum_add_distrib,incMass,incMass,unitMass,List.length_map,List.length_map]
    have := length s u; have := length s v; omega

theorem simpleMinor (e : Arcs n → Fin m) (P : Paths n)
    (length : ∀ s u, (P s u).length ≤ n) :
    MinorBound (signedRow (recovery e P)) (((n:ℤ)*2+2)^m) := by
  intro A d h j
  apply detCeiling _ (by positivity)
  intro i
  have mass : (∑ k, |A i k|) ≤ (n:ℤ)*2+1 := by
    rcases (h i).1 with ⟨⟨k,p⟩,eq⟩|⟨k,eq⟩
    · rw [eq]
      cases p <;> simpa [signedRow] using rowMass e P length k
    · rw [eq,unitMass]; omega
  have add (k : Fin m) : |A.updateCol j d i k| ≤ |A i k| + (if j = k then 1 else 0) := by
    rw [updateCol_apply]
    by_cases eq : k=j
    · subst k
      rcases (h i).2 with g|g <;> simp [g] <;> positivity
    · simp [eq,Ne.symm eq]
  apply (sum_le_sum (fun k _ => add k)).trans
  rw [sum_add_distrib]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  linarith

theorem pathTable (G : Fin n → Fin n → Prop) (w : Edge (Fin n) → ℝ)
    (pos : ∀ u v, G u v → 0 < w (u,v)) :
    ∃ P : Paths n, (∀ s, P s s = []) ∧ (∀ s u, (P s u).length ≤ n) ∧
      (∀ s u, Reach G s u → Optimal G w s u (P s u)) := by
  classical
  have ex (s u : Fin n) : ∃ p, (s = u → p = []) ∧ (p : Route (Fin n)).length ≤ n ∧
      (Reach G s u → Optimal G w s u p) := by
    by_cases eq : s=u
    · subst u
      refine ⟨[],fun _ => rfl,by simp,fun _ => ⟨.nil _,fun q h => ?_⟩⟩
      have a : Admissible G w (fun _ => 0) := by
        intro x y e; simpa using (pos x y e).le
      simpa [cost] using (telescope a h).1
    by_cases r : Reach G s u
    · obtain ⟨q,hq⟩ := r
      obtain ⟨p,hp⟩ := existsOptimal (List.finRange n) List.mem_finRange pos hq
      obtain ⟨z,g,nd,le,_⟩ := simplifyWalk pos hp.1
      have len := nd.length_le_of_subset (l₂:=List.finRange n) (fun _ _ => List.mem_finRange _)
      simp [vertices] at len
      exact ⟨z,fun h => (eq h).elim,by omega,fun _ => ⟨g,fun l hl => le.trans (hp.2 _ hl)⟩⟩
    · exact ⟨[],fun _ => rfl,by simp,fun h => (r h).elim⟩
  choose P ok using ex
  exact ⟨P,fun s => (ok s s).1 rfl,fun s u => (ok s u).2.1,fun s u => (ok s u).2.2⟩

theorem planarCeiling (G : Fin n → Fin n → Prop) (e : Arcs n → Fin m) (x : Point m)
    (pos : ∀ j, 0 < x j) :
    ∃ W, Fits G W ((n*2+2).log2*m + m + 1) ∧
      ∀ s t p, Optimal G (x ∘ e) s t p ↔ Optimal G W s t p := by
  obtain ⟨P,start,len,table⟩ := pathTable G (x ∘ e) (fun _ _ _ => pos _)
  obtain ⟨z,ok,profile⟩ := weightedProfile e P x pos start table _ (simpleMinor e P len)
  refine ⟨z ∘ e,fun u v g => ⟨(ok _).1, ?_⟩,profile⟩
  have h : (n*2+2)^m ≤ 2^((n*2+2).log2*m + m) := by
    have p := Nat.pow_le_pow_left (Nat.lt_log2_self (n:=n*2+2)).le m
    rwa [←pow_mul,Nat.add_mul,Nat.one_mul] at p
  apply lt_of_le_of_lt (ok (e (u,v))).2
  exact_mod_cast h.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

theorem linearEdges (G : Fin n → Fin n → Prop) [DecidableRel G]
    (w : Edge (Fin n) → ℝ) (pos : ∀ u v, G u v → 0 < w (u,v))
    (sparse : Fintype.card {e : Arcs n // G e.1 e.2} ≤ 6*n) :
    ∃ W, Fits G W (((n*2+2).log2+1)*(6*n)+1) ∧
      ∀ s t p, Optimal G w s t p ↔ Optimal G W s t p := by
  let E := {e : Arcs n // G e.1 e.2}
  let k := Fintype.card E
  by_cases h : k=0
  · have no (a b) : ¬ G a b := by
      intro g
      have : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨(a,b),g⟩⟩
      omega
    refine ⟨fun _ => 1,fun a b g => (no a b g).elim,?_⟩
    have same {s t p} (path : Walk G s t p) : p = [] := by
      cases path with
      | nil => rfl
      | step g _ => exact (no _ _ g).elim
    intro s t p
    by_cases hp : Walk G s t p
    · have opt {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (z : Edge (Fin n) → R) :
          Optimal G z s t p := ⟨hp,fun q hq => by rw [same hp,same hq]⟩
      exact iff_of_true (opt _) (opt _)
    · simp [Optimal,hp]
  let a := Fintype.equivFin E
  let e := fun i : Arcs n => if h' : G i.1 i.2 then a ⟨i,h'⟩ else ⟨0,Nat.pos_of_ne_zero h⟩
  let x : Point k := fun j => w (a.symm j).val
  have pw (j) : 0 < x j := pos _ _ (a.symm j).property
  obtain ⟨W,fit,keep⟩ := planarCeiling G e x pw
  have cap : (n*2+2).log2*k + k + 1 ≤ ((n*2+2).log2+1)*(6*n)+1 := by
    change k ≤ 6*n at sparse
    nlinarith [Nat.mul_le_mul_left ((n*2+2).log2+1) sparse]
  refine ⟨W,fun u v g => ⟨(fit u v g).1,
    lt_of_lt_of_le (fit u v g).2 (pow_le_pow_right₀ (by norm_num) cap)⟩,?_⟩
  have costs {s t p} (hp : Walk G s t p) : cost (x ∘ e) p = cost w p := by
    induction hp with
    | nil => rfl
    | step g _ ih => simp [cost,x,e,g] at ih ⊢; exact ih
  intro s t p
  rw [← keep]
  by_cases hp : Walk G s t p
  · exact ⟨fun h => ⟨hp,fun q hq => by rw [costs hp,costs hq];exact h.2 _ hq⟩,
      fun h => ⟨hp,fun q hq => by rw [←costs hp,←costs hq];exact h.2 _ hq⟩⟩
  · simp [Optimal,hp]
#print axioms linearEdges
end BitScale.Width
