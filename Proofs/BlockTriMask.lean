import BlockTriPrev
import OccBridge
import RotationScalar
import RecursionStep

namespace BitScale.Recursion
open OrderF Minor Rotation Shift Matrix Finset Real
noncomputable section
variable {b p k : ℕ}
def flags (n : Groups p → ℕ) (σ : Masks p) (g : Groups p) : Bits :=
  cutoff (n g) ((σ g).getD (fun _ => false))

def sortOrder (perm : Children b p) (d : Shifts b p) (n : Groups p → ℕ) (σ : Masks p) :=
  OrderF.moved (group d) (OrderF.rank perm) (rank_inj perm) (flags n σ)

def oldRows (perm : Children b p) (d : Shifts b p) (z : ℂ) :=
  Minor.weighted (rowBody perm (base (group d) (OrderF.rank perm) (rank_inj perm)) z)
    (price d) (beforeRow perm d)

def Arows (perm : Children b p) (d : Shifts b p) (n : Groups p → ℕ)
    (z : ℂ) (σ : Masks p) : Matrix (Blocks b p) (Blocks b p) ℂ :=
  Matrix.of fun i j => if σ (group d i) = none then oldRows perm d z i j
    else rowBody perm (sortOrder perm d n σ) z i j

theorem oldAt (perm : Children b p) (d : Shifts b p) (n : Groups p → ℕ)
    (z : ℂ) (σ : Masks p) (g : Groups p) (fresh : σ g = none) (i : Blocks b p)
    (mem : group d i = g) : Arows perm d n z σ i = oldRows perm d z i := by
  funext j
  simp only [Arows,of_apply,mem,fresh,↓reduceIte]

theorem newAt (perm : Children b p) (d : Shifts b p) (n : Groups p → ℕ)
    (z : ℂ) (σ : Masks p) (g : Groups p) (v : Bits) (i : Blocks b p)
    (mem : group d i = g) :
    Arows perm d n z (Function.update σ g (some v)) i =
      rowBody perm (sortOrder perm d n (Function.update σ g (some v))) z i := by
  funext j
  simp [Arows,mem]

theorem outer (perm : Children b p) (d : Shifts b p) (n : Groups p → ℕ)
    (z : ℂ) (σ : Masks p) (g : Groups p) (v : Bits) (i : Blocks b p)
    (away : i ∉ Occ.groupSet d g) :
    Arows perm d n z σ i = Arows perm d n z (Function.update σ g (some v)) i := by
  have diff : group d i ≠ g := by simpa [Occ.groupSet] using away
  have eq : flags n σ (group d i) = flags n (Function.update σ g (some v)) (group d i) :=
    by simp [flags,diff]
  have same := movedStable perm (group d) _ _ i eq z
  funext j
  simp only [Arows,of_apply,Function.update_of_ne diff,sortOrder,same]

theorem full (perm : Children b p) (d : Shifts b p) (n : Groups p → ℕ)
    (z : ℂ) (σ : Masks p) (made : ∀ i, σ i ≠ none) :
    Arows perm d n z σ = rowBody perm (sortOrder perm d n σ) z := by
  ext i j
  simp [Arows,made]

theorem initial (perm : Children b p) (d : Shifts b p) (n : Groups p → ℕ)
    (z : ℂ) (unit : ‖z‖ = 1) (k : ℕ) :
    Occ.Selected (fun j => phase (perm j) z) k (price d)
      (Arows perm d n z (fun _ => none)) (occ d) := by
  have e : Arows perm d n z (fun _ => none) = oldRows perm d z := by
    ext i j; simp [Arows]
  rw [e]
  exact baseSelected perm d z unit _ (fun _ => Real.exp_pos _) _ _

def LocalStep (perm : Children b p) (d : Shifts b p) (n : Groups p → ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖=1 → ‖1 + star z‖ ≤ 1 →
    ∀ (σ : Masks p) (g : Groups p), σ g = none →
      ∀ f : (Blocks b p → ℂ) →ₗ[ℂ] ℂ,
        let U := Arows perm d n z σ
        let Y := fun v => Arows perm d n z (Function.update σ g (some v))
        let S := Occ.groupSet d g
        Occ.Pattern (n g) 1 b (∑ i ∈ S, ‖f (U i)‖^2)
          (fun v => ∑ i ∈ S, ‖f (Y v i)‖^2) ∧
        ∀ v, (∑ i ∈ S, ‖f (U i)‖^2) ≤ (b:ℝ)^4 * ∑ i ∈ S, ‖f (Y v i)‖^2

theorem roundFromPattern (perm : Equiv.Perm (Fin p)) (d : Shifts b p)
    (n : Groups p → ℕ) (pattern : LocalStep (fun _ => perm) d n) :
    Round b p k perm d := by
  let perms : Children b p := fun _ => perm
  refine ⟨n,sortOrder perms d n,fun z unit good => ?_⟩
  refine ⟨Arows perms d n z,initial perms d n z unit k,?_,full perms d n z⟩
  intro σ g fresh i
  apply Occ.sliceOfRows
  exact ⟨outer perms d n z σ g,pattern z unit good σ g fresh⟩
#print axioms roundFromPattern
#print axioms outer
#print axioms initial
end
end BitScale.Recursion
