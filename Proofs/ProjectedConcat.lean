import ProjectedEndpoint
namespace BitScale.Projected
open Finset KleinSwap BitScale
variable {G : Type} [AddCommGroup G] {A : G → Prop} {R : ℕ}

structure Frame (G : Type) [AddCommGroup G] where
  D : G ≃+ G
  b : G
  p : G

def entry (T : Frame G) (u : G) := T.D u + T.p
def output (T : Frame G) (u : G) := T.D u + T.p + (T.b + T.b)
def step (T : Frame G) (s : G) := T.D s + T.b
def undo (T : Frame G) (s : G) := T.D.symm (s-T.b)
def preserves (T : Frame G) (A : G → Prop) := ∀ x, A (step T x) ↔ A x

theorem undoOK {T : Frame G} (h : preserves T A) {x : G} (hx : A x) : A (undo T x) := by
  apply (h _).mp
  simpa [step,undo]

theorem undoShift (T : Frame G) {u v x y : G} (h : output T v = entry T u + x + y) :
    undo T x + undo T y = v-u := by
  apply T.D.injective
  simp only [undo,map_add,map_sub,AddEquiv.apply_symm_apply]
  unfold output entry at h
  have g : T.D v = T.D u + T.p + x + y - (T.b+T.b) - T.p :=
    eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr h)
  rw [g]; abel

theorem shift (T : Frame G) (u σ : G) :
    output T (u+(σ+σ)) = entry T u + step T σ + step T σ := by
  simp only [output,entry,step,map_add]
  abel

theorem bridgeUnique (T T' : Frame G) {a b : G} (h : output T a = output T b) :
    entry T' a = entry T' b := by
  have eq := T.D.injective (add_right_cancel (add_right_cancel h))
  rw [eq]

def track (α σ : G) (x : ℕ) := α + (2*x) • σ

theorem trackStep (α σ : G) (x : ℕ) :
    track α σ (x+1) = track α σ x + (σ+σ) := by
  simp [track,Nat.mul_succ,add_nsmul,two_nsmul,add_assoc]

theorem forceTrack (rig : Rigid A (2*R)) (F : ℕ → Frame G)
    (perm : ∀ i < R, preserves (F i) A)
    (α σ : G) (active : A σ) (u : ℕ → G) (x y : ℕ → G)
    (start : u 0 = α) (finish : u R = track α σ R)
    (localSteps : ∀ i < R, A (x i) ∧ A (y i) ∧
      output (F i) (u (i+1)) = entry (F i) (u i) + x i + y i) :
    (∀ i ≤ R, u i = track α σ i) ∧
    ∀ i < R, x i = step (F i) σ ∧ y i = step (F i) σ := by
  let S := range R ×ˢ (univ : Finset Bool)
  let f := fun a : ℕ × Bool => undo (F a.1) (if a.2 then x a.1 else y a.1)
  have card : S.card = 2*R := by simp [S,mul_comm]
  have move (i) (hi : i < R) : f (i,true) + f (i,false) = u (i+1)-u i :=
    undoShift (F i) (localSteps i hi).2.2
  have sum : ∑ a ∈ S, f a = S.card • σ := by
    rw [card]
    unfold S
    rw [sum_product]
    simp only [Fintype.sum_bool]
    rw [sum_congr rfl (fun i hi => move i (mem_range.mp hi)),sum_range_sub,start,finish]
    simp [track]
  have ok (a : ℕ × Bool) (ha : a ∈ S) : A (f a) := by
    have hi := mem_range.mp (mem_product.mp ha).1
    apply undoOK (perm a.1 hi)
    split
    · exact (localSteps _ hi).1
    · exact (localSteps _ hi).2.1
  have equal := rig _ S f σ card.le active ok sum
  have pair (i) (hi : i < R) (b) : f (i,b) = σ :=
    equal _ (mem_product.mpr ⟨mem_range.mpr hi,mem_univ b⟩)
  constructor
  · intro i hi
    induction i with
    | zero => simpa [track]
    | succ i ih =>
      have h := move i hi
      rw [pair i hi,pair i hi,ih (by omega)] at h
      exact (sub_eq_iff_eq_add'.mp h.symm).trans (trackStep α σ i).symm
  · intro i hi
    have inv (z : G) (h : undo (F i) z = σ) : z = step (F i) σ := by
      rw [←h]; simp [step,undo]
    exact ⟨inv _ (pair i hi true), inv _ (pair i hi false)⟩

theorem lineUnique {a b lam mu : ℤ} {i j : ℕ} (lt : i < j)
    (eq₁ : a + lam*i = b + mu*i) (eq₂ : a + lam*j = b + mu*j) :
    a=b ∧ lam=mu := by
  have e : (lam-mu)*((j:ℤ)-i)=0 := by linarith
  have g := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by omega))
  subst mu; exact ⟨by linarith,rfl⟩

theorem distinctOD (rig : Rigid A (2*R)) (long : 2 ≤ R)
    (F : ℤ → ℤ → ℕ → Frame G) {a b lam mu : ℤ} {α β σ τ : G}
    (asig : A σ) (atau : A τ)
    (startHeight : a = b)
    (endHeight : a + lam*((R-1:ℕ):ℤ) = b + mu*((R-1:ℕ):ℤ))
    (startVertex : entry (F a lam 0) α = entry (F b mu 0) β)
    (endVertex : output (F a lam (R-1)) (track α σ R) =
      output (F b mu (R-1)) (track β τ R)) :
    a=b ∧ lam=mu ∧ α=β ∧ σ=τ := by
  obtain ⟨e,g⟩ := lineUnique (i:=0) (j:=R-1) (by omega) (by simpa using startHeight) endHeight
  subst b mu
  have h : α=β := (F a lam 0).D.injective (add_right_cancel startVertex)
  subst β
  have eq := (F a lam (R-1)).D.injective (add_right_cancel (add_right_cancel endVertex))
  exact ⟨rfl,rfl,rfl,times_inj rig (by omega : 0 < 2*R) le_rfl asig atau (add_left_cancel eq)⟩
#print axioms forceTrack
#print axioms distinctOD
end BitScale.Projected

namespace BitScale.Projected
open Finset KleinSwap BitScale
variable {G : Type} [AddCommGroup G] {A : G → Prop} {R : ℕ}

def BridgeBill (C : ℤ) (R : ℕ) (slopes : ℕ → ℤ) :=
  (R*C + 1) * ∑ i ∈ range (R-1), (1 + slopes i^2)

theorem slopeDichotomy (h : ℕ → ℤ) (a lam : ℤ)
    (start : h 0 = a) (finish : h (R-1) = a + lam * ((R-1:ℕ):ℤ))
    (slopes : ℕ → ℤ) (s : ∀ i < R-1, h (i+1) = h i + slopes i) :
    ((∀ i < R-1, slopes i = lam) ∧ ∀ i < R, h i = a+lam*i) ∨
      (∑ i ∈ range (R-1), (1+lam^2)) + 1 ≤ ∑ i ∈ range (R-1), (1+slopes i^2) := by
  by_cases eq : ∀ i < R-1, slopes i = lam
  · left
    refine ⟨eq,?_⟩
    intro i hi
    induction i with
    | zero => simp [start]
    | succ i ih =>
      rw [s i (by omega),eq i (by omega),ih (by omega),Nat.cast_succ]
      ring
  right
  push Not at eq
  obtain ⟨j,hj,ne⟩ := eq
  have t : ∑ i ∈ range (R-1), slopes i = lam*((R-1:ℕ):ℤ) := by
    have each (i) (hi : i ∈ range (R-1)) : slopes i = h (i+1) - h i := by
      rw [s i (mem_range.mp hi)]; ring
    rw [sum_congr rfl each,sum_range_sub,finish,start]; ring
  have pos : (0:ℤ) < ∑ i ∈ range (R-1), (slopes i-lam)^2 :=
    sum_pos' (fun i _ => sq_nonneg _) ⟨j,mem_range.mpr hj,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)⟩
  have sq (i) : (slopes i-lam)^2 = slopes i^2 - 2*lam*slopes i + lam^2 := by ring
  simp_rw [sq] at pos
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,t,sum_const,card_range,nsmul_eq_mul] at pos
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have plus := Int.add_one_le_of_lt pos
  linarith only [plus]

theorem bridgeGap (C : ℤ) (pc : 0 ≤ C) (lam : ℤ) (b : ℕ → ℤ)
    (h : (∑ _ ∈ range (R-1), (1+lam^2)) + 1 ≤ ∑ i ∈ range (R-1), (1+b i^2)) :
    BridgeBill C R (fun _ => lam) + R*C < BridgeBill C R b := by
  have e := mul_le_mul_of_nonneg_left h (show 0 ≤ R*C+1 by positivity)
  unfold BridgeBill; linarith

theorem joinedCost {V : Type} (T : ℕ → Frame G) (rig : Rigid A (2*R))
    (α σ : G) (active : A σ) (perm : ∀ i < R, preserves (T i) A)
    (D : ℕ → V → V → Prop) (w : ℕ → Edge V → ℤ) (init terminal : ℕ → G → V)
    (P Q : ℕ → Route V) (C : ℤ) (pc : 0 ≤ C)
    (chosen : ∀ i < R, Optimal (D i) (w i) (init i (entry (T i) (track α σ i)))
      (terminal i (output (T i) (track α σ (i+1)))) (P i))
    (cap : ∀ i < R, cost (w i) (P i) ≤ C)
    (nonneg : ∀ i < R, 0 ≤ cost (w i) (Q i))
    (h : ℕ → ℤ) (a lam : ℤ) (start : h 0 = a)
    (finish : h (R-1) = a+lam*((R-1:ℕ):ℤ))
    (slopes : ℕ → ℤ) (s : ∀ i < R-1, h (i+1) = h i + slopes i)
    (project : ∀ i < R, ∀ u v,
      Walk (D i) (init i (entry (T i) u)) (terminal i (output (T i) v)) (Q i) →
      ∃ x y, A x ∧ A y ∧ output (T i) v = entry (T i) u + x + y)
    (sameLine : (∀ i < R-1, slopes i = lam) → (∀ i < R, h i = a+lam*i) →
      ∃ u : ℕ → G, u 0 = α ∧ u R = track α σ R ∧ ∀ i < R,
       Walk (D i) (init i (entry (T i) (u i))) (terminal i (output (T i) (u (i+1)))) (Q i)) :
    (∑ i ∈ range R, cost (w i) (P i)) + BridgeBill C R (fun _ => lam) ≤
      (∑ i ∈ range R, cost (w i) (Q i)) + BridgeBill C R slopes := by
  classical
  rcases slopeDichotomy h a lam start finish slopes s with ⟨eq,line⟩|gap
  · obtain ⟨u,w0,wR,path⟩ := sameLine eq line
    have moves (i : ℕ) : ∃ x y, i < R → A x ∧ A y ∧
        output (T i) (u (i+1)) = entry (T i) (u i) + x + y := by
      by_cases hi : i < R
      · obtain ⟨x,y,e⟩ := project i hi _ _ (path i hi)
        exact ⟨x,y,fun _ => e⟩
      · exact ⟨0,0,fun g => (hi g).elim⟩
    choose x y ok using moves
    have fix := (forceTrack rig T perm α σ active u x y w0 wR ok).1
    have same : BridgeBill C R slopes = BridgeBill C R (fun _ => lam) := by
      unfold BridgeBill
      congr 1
      exact sum_congr rfl (fun i hi => by rw [eq i (mem_range.mp hi)])
    rw [same]
    apply add_le_add_left
    apply sum_le_sum
    intro i hi
    have p := path i (mem_range.mp hi)
    rw [fix i (mem_range.mp hi).le,fix (i+1) (mem_range.mp hi)] at p
    exact (chosen i (mem_range.mp hi)).2 _ p
  · have g := bridgeGap C pc lam slopes gap
    have b := sum_le_card_nsmul (range R) (fun i => cost (w i) (P i)) C
      (fun i hi => cap i (mem_range.mp hi))
    rw [card_range,nsmul_eq_mul] at b
    have t : (0:ℤ) ≤ ∑ i ∈ range R, cost (w i) (Q i) :=
      sum_nonneg (fun i hi => nonneg i (mem_range.mp hi))
    linarith
#print axioms joinedCost
end BitScale.Projected

namespace BitScale.Projected
open Finset KleinSwap BitScale
variable {G : Type} [AddCommGroup G] {A : G → Prop} {R : ℕ} {V : Type}

def HasBridge (F : ℤ → ℤ → ℕ → Frame G) (L E : ℤ → ℤ → ℕ → G → V)
    (i : ℕ) (h k : ℤ) (x y : V) :=
  ∃ c lam z, h = c+lam*i ∧ k = c+lam*((i+1:ℕ):ℤ) ∧
    x = E c lam i (output (F c lam i) z) ∧ y = L c lam (i+1) (entry (F c lam (i+1)) z)

theorem readBridges (F : ℤ → ℤ → ℕ → Frame G) (L E : ℤ → ℤ → ℕ → G → V)
    (a lam : ℤ) (α σ : G) (h : ℕ → ℤ) (X Y : ℕ → V) (pos : 0 < R)
    (first : X 0 = L a lam 0 (entry (F a lam 0) α))
    (last : Y (R-1) = E a lam (R-1) (output (F a lam (R-1)) (track α σ R)))
    (bridges : ∀ i < R-1, HasBridge F L E i (h i) (h (i+1)) (Y i) (X (i+1)))
    (line : ∀ i < R, h i = a+lam*i) :
    ∃ u : ℕ → G, u 0 = α ∧ u R = track α σ R ∧ ∀ i < R,
      X i = L a lam i (entry (F a lam i) (u i)) ∧
      Y i = E a lam i (output (F a lam i) (u (i+1))) := by
  classical
  have atBridge (i : ℕ) : ∃ z, i < R-1 →
      Y i = E a lam i (output (F a lam i) z) ∧
      X (i+1) = L a lam (i+1) (entry (F a lam (i+1)) z) := by
    by_cases e : i < R-1
    · obtain ⟨c,d,z,c₁,c₂,arc⟩ := bridges _ e
      obtain ⟨rfl,rfl⟩ := lineUnique (Nat.lt_succ_self i)
        ((line i (by omega)).symm.trans c₁) ((line (i+1) (by omega)).symm.trans c₂)
      exact ⟨z,fun _ => arc⟩
    exact ⟨0,fun f => (e f).elim⟩
  choose z hz using atBridge
  let u := fun i : ℕ => if i=0 then α else if i=R then track α σ R else z (i-1)
  refine ⟨u,by simp [u],by simp [u,pos.ne'],fun i hi => ?_⟩
  constructor
  · cases i with
    | zero => simpa [u]
    | succ i =>
      simpa [u,hi.ne] using (hz i (by omega)).2
  · by_cases e : i+1=R
    · have le : i = R-1 := by omega
      rw [show u (i+1) = track α σ R by simp [u,e,pos.ne'],le]
      exact last
    · simpa [u,e] using (hz i (by omega)).1

theorem bridgeMinimum
    (F : ℤ → ℤ → ℕ → Frame G) (L E : ℤ → ℤ → ℕ → G → V)
    (rig : Rigid A (2*R)) (rpos : 0 < R) (α σ : G) (active : A σ)
    (a lam : ℤ) (perm : ∀ i < R, preserves (F a lam i) A)
    (D : ℕ → ℤ → V → V → Prop) (w : ℕ → ℤ → Edge V → ℤ)
    (P Q : ℕ → Route V) (C : ℤ) (pc : 0 ≤ C)
    (chosen : ∀ i < R, Optimal (D i (a+lam*i)) (w i (a+lam*i))
      (L a lam i (entry (F a lam i) (track α σ i)))
      (E a lam i (output (F a lam i) (track α σ (i+1)))) (P i))
    (cap : ∀ i < R, cost (w i (a+lam*i)) (P i) ≤ C)
    (h : ℕ → ℤ) (start : h 0 = a) (finish : h (R-1) = a+lam*((R-1:ℕ):ℤ))
    (X Y : ℕ → V)
    (first : X 0 = L a lam 0 (entry (F a lam 0) α))
    (last : Y (R-1) = E a lam (R-1) (output (F a lam (R-1)) (track α σ R)))
    (bridges : ∀ i < R-1, HasBridge F L E i (h i) (h (i+1)) (Y i) (X (i+1)))
    (walk : ∀ i < R, Walk (D i (h i)) (X i) (Y i) (Q i))
    (nonneg : ∀ i < R, 0 ≤ cost (w i (h i)) (Q i))
    (project : ∀ i < R, ∀ u v,
      Walk (D i (a+lam*i)) (L a lam i (entry (F a lam i) u))
        (E a lam i (output (F a lam i) v)) (Q i) →
      ∃ x y, A x ∧ A y ∧ output (F a lam i) v = entry (F a lam i) u + x + y) :
    (∑ i ∈ range R, cost (w i (a+lam*i)) (P i)) + BridgeBill C R (fun _ => lam) ≤
      (∑ i ∈ range R, cost (w i (h i)) (Q i)) + BridgeBill C R (fun i => h (i+1)-h i) := by
  let slopes := fun i => h (i+1)-h i
  have s (i : ℕ) (_ : i < R-1) : h (i+1) = h i + slopes i := by unfold slopes;ring
  rcases slopeDichotomy h a lam start finish slopes s with ⟨equal,line⟩|gap
  · have r := readBridges F L E a lam α σ h X Y rpos first last bridges line
    have sum : (∑ i ∈ range R, cost (w i (h i)) (Q i)) =
        ∑ i ∈ range R, cost (w i (a+lam*i)) (Q i) :=
      sum_congr rfl (fun i hi => by rw [line i (mem_range.mp hi)])
    rw [sum]
    refine joinedCost (F a lam) rig α σ active perm (fun i => D i (a+lam*i))
      (fun i => w i (a+lam*i)) (L a lam) (E a lam) P Q C pc chosen cap
      (fun i hi => by rw [←line i hi]; exact nonneg _ hi) h a lam start finish slopes s project ?_
    intro _ _
    obtain ⟨u,c,d,atLayer⟩ := r
    refine ⟨u,c,d,fun i hi => ?_⟩
    have path := walk i hi
    rw [line i hi,(atLayer i hi).1,(atLayer i hi).2] at path
    exact path
  · have g := bridgeGap C pc lam slopes gap
    have b := sum_le_card_nsmul (range R) (fun i => cost (w i (a+lam*i)) (P i)) C
      (fun i hi => cap i (mem_range.mp hi))
    rw [card_range,nsmul_eq_mul] at b
    have t : (0:ℤ) ≤ ∑ i ∈ range R, cost (w i (h i)) (Q i) :=
      sum_nonneg (fun i hi => nonneg i (mem_range.mp hi))
    unfold slopes at g
    linarith only [g,b,t]
#print axioms bridgeMinimum
end BitScale.Projected
