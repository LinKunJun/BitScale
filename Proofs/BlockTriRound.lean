import BlockTriMask
import RotationGroup
import OccWidth

namespace BitScale.Recursion
open Minor OrderF Rotation Shift Real Finset
noncomputable section
variable {b p k : ℕ}

theorem oneGroup
    (perm : Children b p) (d : Shifts b p) (n : Groups p → ℕ)
    (big : 10000000 ≤ log (b:ℝ))
    (z : ℂ) (unit : ‖z‖=1) (phaseBound : ‖1 + star z‖ ≤ 1)
    (σ : Masks p) (g : Groups p) (fresh : σ g = none)
    (l t : List (Blocks b p)) (split : Occ.lineup perm d g = l ++ t)
    (len : n g = l.length)
    (mode : (l = [] ∧ ∀ i ∈ t, price d i = 1/4) ∨
       ((b:ℝ) ≤ 32000000*t.length ∧
       (∀ i ∈ l, price d i = Real.exp (Real.log b/4000)) ∧
       (∀ i ∈ t, price d i = ((b:ℝ)^3)⁻¹)))
    (f : (Blocks b p → ℂ) →ₗ[ℂ] ℂ) :
    let U := Arows perm d n z σ
    let Y := fun v => Arows perm d n z (Function.update σ g (some v))
    let S := Occ.groupSet d g
    Occ.Pattern (n g) 1 b (∑ i ∈ S, ‖f (U i)‖^2) (fun v => ∑ i ∈ S, ‖f (Y v i)‖^2) ∧
    ∀ v, (∑ i ∈ S, ‖f (U i)‖^2) ≤ (b:ℝ)^4*∑ i ∈ S, ‖f (Y v i)‖^2 := by
  let options := fun v => flags n (Function.update σ g (some v))
  have flagEq (v) : options v g = cutoff l.length v := by
    simp [options,flags,len]
  have pred (a : Blocks b p) (j k : List (Blocks b p)) (e : l++t = j++a::k) : beforeRow perm d a = j.getLast? :=
    beforeRow_eq perm d g a j k (split.trans e)
  have mem (x) (h : x ∈ l++t) : group d x = g :=
    (Occ.byGroup perm d g x).mp (split.symm ▸ h)
  have size := Occ.lengthLe perm d g
  rw [split] at size
  dsimp only
  rw [len,← Occ.asSet perm d g,split]
  exact rowPattern perm (group d) g z unit phaseBound big l t size split options flagEq
    (price d) (beforeRow perm d) pred mode
    (Arows perm d n z σ) (fun v => Arows perm d n z (Function.update σ g (some v)))
    (fun i h => oldAt perm d n z σ g fresh i (mem i h))
    (fun v i h => newAt perm d n z σ g v i (mem i h)) f
#print axioms oneGroup
end
end BitScale.Recursion
namespace BitScale.Recursion
open Minor OrderF Rotation Shift Real Finset
variable {b p k : ℕ}
theorem roundVerified (perm : Equiv.Perm (Fin p)) (d : Shifts b p)
    (big : 10000000 ≤ log (b:ℝ)) : Round b p k perm d := by
  let M : Children b p := fun _ => perm
  apply roundFromPattern perm d (Occ.width M d)
  intro z hu hz σ g fresh f
  obtain ⟨l,t,split,len,mode⟩ := Occ.widthLaw M d g big
  exact oneGroup M d (Occ.width M d) big z hu hz σ g fresh l t split len mode f
#print axioms roundVerified
end BitScale.Recursion
