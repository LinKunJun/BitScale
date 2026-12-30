import AnalysisBounds
import Review

namespace BitScale.Projected
open Finset
variable {G : Type} [AddCommGroup G]

/-- Unique averages for all test families of size at most K. -/
def Rigid (A : G → Prop) (K : ℕ) :=
  ∀ (I : Type) (S : Finset I) (f : I → G) (x : G),
    S.card ≤ K → A x → (∀ i ∈ S, A (f i)) →
    (∑ i ∈ S, f i) = S.card • x → ∀ i ∈ S, f i = x

theorem product {A : G → Prop} {K : ℕ} (h : Rigid A K) (J : Type) :
    Rigid (fun x : J → G => ∀ j, A (x j)) K := by
  intro I S f x le ax af eq i hi
  funext j
  have e := congrFun eq j
  have e := (Finset.sum_apply j S f).symm.trans e
  exact h I S (fun i => f i j) (x j) le (ax j) (fun k hk => af k hk j) e i hi

theorem times_inj {A : G → Prop} {K k : ℕ} (h : Rigid A K)
    (pk : 0 < k) (hk : k ≤ K) {x y : G} (ax : A x) (ay : A y)
    (eq : k • x = k • y) : x = y := by
  exact h ℕ (range k) (fun _ => x) y (by simpa) ay (fun _ _ => ax)
    (by simpa using eq) 0 (mem_range.mpr pk)

theorem pair_rigid {A : G → Prop} {K : ℕ} (h : Rigid A K) (hk : 2 ≤ K)
    {x y z : G} (ax : A x) (ay : A y) (az : A z) (eq : x+y = z+z) :
    x = z ∧ y = z := by
  let f : Bool → G := fun b => if b then x else y
  have g := h Bool univ f z (by simpa) az (by intro b _; cases b <;> simp [f,ax,ay])
    (by simpa [f,Fintype.sum_bool,two_nsmul,add_comm] using eq)
  exact ⟨g true (mem_univ _),g false (mem_univ _)⟩

abbrev Digits (b : ℕ) := Fin b × Fin b
abbrev Word (b Q : ℕ) := Option (Digits b) → ZMod Q

def Balanced {b Q : ℕ} (x : Word b Q) : Prop :=
  ((x none).val = 0 ∨ (x none).val = 1) ∧
  ∃ π : Equiv.Perm (Digits b), ∀ j, (x (some j)).val = (π j).1.val

def energy {b Q : ℕ} (x : Word b Q) :=
  (∑ j, ((x j).val : ℤ)^2) - (x none).val

theorem energy_fixed {b Q : ℕ} (x : Word b Q) (a : Balanced x) :
    energy x = ∑ j : Digits b, (j.1.val:ℤ)^2 := by
  obtain ⟨last,p,eq⟩ := a
  unfold energy
  rw [Fintype.sum_option]
  simp_rw [eq]
  rw [Equiv.sum_comp p (fun j => (j.1.val:ℤ)^2)]
  rcases last with l|l <;> simp [l]

theorem lowDigit {b Q : ℕ} (pb : 2 ≤ b) (x : Word b Q) (hx : Balanced x)
    (j : Option (Digits b)) : (x j).val < b := by
  obtain ⟨last,p,eq⟩ := hx
  cases j with
  | none => omega
  | some j => rw [eq]; exact (p j).1.isLt

theorem liftSum {I : Type} {Q b : ℕ} [NeZero Q] (S : Finset I) (f : I → ZMod Q)
    (z : ZMod Q) (low : ∀ i ∈ S, (f i).val < b) (lz : z.val < b)
    (size : S.card*b < Q) (eq : ∑ i ∈ S, f i = S.card • z) :
    ∑ i ∈ S, ((f i).val:ℤ) = (S.card:ℤ)*z.val := by
  have s1 : (∑ i ∈ S, (f i).val) < Q := by
    have h := sum_le_sum (s:=S) (fun i hi => (low i hi).le)
    simpa using lt_of_le_of_lt h (show ∑ _i ∈ S, b < Q by simpa using size)
  have s2 := lt_of_le_of_lt (Nat.mul_le_mul_left S.card lz.le) size
  have modEq : ((∑ i ∈ S, (f i).val : ℕ):ZMod Q) = ↑(S.card * z.val) := by
    simpa only [Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,nsmul_eq_mul] using
      (show ((∑ i ∈ S, (f i).val : ℕ):ZMod Q) = ↑(S.card * z.val) by
        rw [Nat.cast_sum,Nat.cast_mul]
        simp only [ZMod.natCast_zmod_val]
        simpa [nsmul_eq_mul] using eq)
  have g := congrArg ZMod.val modEq
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt s1,Nat.mod_eq_of_lt s2] at g
  exact_mod_cast g

theorem digitRigidity (b Q K : ℕ) [NeZero Q] (pb : 2 ≤ b) (pq : K*b < Q) :
    Rigid (Balanced (b:=b) (Q:=Q)) K := by
  intro I S f x le ax af eq i hi
  let v := fun i j => ((f i j).val:ℤ)
  let u := fun j => ((x j).val:ℤ)
  have averages (j) : (∑ i ∈ S, v i j) = (S.card:ℤ)*u j := by
    have e := congrFun eq j
    have e := (Finset.sum_apply j S f).symm.trans e
    exact liftSum S _ _ (fun l hl => lowDigit pb _ (af l hl) j) (lowDigit pb _ ax j)
      (lt_of_le_of_lt (Nat.mul_le_mul_right b le) pq) e
  have sumsquares :
      (∑ l ∈ S, ∑ j, (v l j)^2) = (S.card:ℤ) * (∑ j, (u j)^2) := by
    have h := sum_congr (s₁:=S) rfl (fun l hl => (energy_fixed (f l) (af l hl)).trans
      (energy_fixed x ax).symm)
    change (∑ l ∈ S, ((∑ j, (v l j)^2) - v l none)) = ∑ _l ∈ S, ((∑ j, (u j)^2) - u none) at h
    rw [sum_sub_distrib,averages,sum_const,nsmul_eq_mul] at h
    linarith only [h]
  have cross : (∑ l ∈ S, ∑ j, 2*u j*v l j) = 2*(S.card:ℤ)*(∑ j, (u j)^2) := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [←mul_sum,averages]
    ring
  have exp (l : I) : (∑ j, (v l j-u j)^2) =
      (∑ j, (v l j)^2) - (∑ j, 2*u j*v l j) + (∑ j, (u j)^2) := by
    rw [←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have van : (∑ l ∈ S, ∑ j, (v l j-u j)^2) = 0 := by
    simp_rw [exp]
    rw [sum_add_distrib,sum_sub_distrib,sumsquares,cross,sum_const,nsmul_eq_mul]
    ring
  have zero := (sum_eq_zero_iff_of_nonneg (fun l _ => sum_nonneg (fun j _ =>
    sq_nonneg (v l j-u j)))).mp van i hi
  funext j
  have h := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v i j-u j))).mp zero j (mem_univ _)
  exact ZMod.val_injective Q (Int.ofNat_inj.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp h)))

#print axioms digitRigidity
end BitScale.Projected
