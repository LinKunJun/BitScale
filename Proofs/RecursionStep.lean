import RecursionLaw
import RecursionBase
import OccMass
import ShiftOcc
import BlockTriReindex

namespace BitScale.Recursion
open Finset Real Matrix Minor
noncomputable section

/-- Only the final states of the mask are needed for the expectation. -/
theorem completed {G : Type} [DecidableEq G] (n : G → ℕ) (l : List G)
    (σ : Occ.Mask G) {f g : Occ.Mask G → ℝ}
    (agree : ∀ ω, (∀ i, ω i ≠ none) → f ω = g ω)
    (rest : ∀ i, i ∉ l → σ i ≠ none) :
    Occ.draws n l f σ = Occ.draws n l g σ := by
  induction l generalizing σ with
  | nil => exact agree _ (fun i => rest i (by simp))
  | cons i l ih =>
    rw [Occ.draws,Occ.draws]
    apply congrArg (Rotation.avg _)
    funext v
    apply ih
    intro j nj
    by_cases e : j=i
    · simp [e]
    · rw [Function.update_of_ne e];exact rest j (by simp [e,nj])

variable {b p k P : ℕ}
abbrev Masks (p : ℕ) := Occ.Mask (Shift.Groups p)
def price (d : Shift.Shifts b p) (x : Blocks b p) := exp (Shift.pay x.2 x.1 d)
def correction (t : Table b p k) (d : Shift.Shifts b p) :=
  gain (price d) t - 4 * (Occ.collisions Shift.a (Shift.occ d (rows t))
    (univ : Finset (Shift.Groups p)).toList : ℝ) * log b

def Round (b p k : ℕ) (perm : Equiv.Perm (Fin p)) (d : Shift.Shifts b p) : Prop :=
  ∃ (n : Shift.Groups p → ℕ) (ord : Masks p → Order b p),
    ∀ z : ℂ, ‖z‖=1 → ‖1 + star z‖ ≤ 1 →
      ∃ A : Masks p → Matrix (Blocks b p) (Blocks b p) ℂ,
        Occ.Selected (fun _ : Fin b => phase perm z) k (price d)
          (A (fun _ => none)) (Shift.occ d) ∧
        (∀ σ g, σ g = none → ∀ i, Occ.Slice (n g) (Shift.a i g) b
          (occupied (A σ) (Shift.occ d) (k*b) i)
          (fun v => occupied (A (Function.update σ g (some v))) (Shift.occ d) (k*b) i)) ∧
        ∀ ω, (∀ g, ω g ≠ none) → A ω = rowBody (fun _ => perm) (ord ω) z

theorem shiftProfit (t : Table b p k)
    (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b)
    (pc : 256000*b ≤ P) (eq : p=P*k) :
    (b:ℝ)*k*log b/32000 ≤ Shift.avg (correction t) := by
  have z := Shift.shiftGain (fun j => (t j).1.val) (fun j => (t j).1.property) big bb pc eq
  change _ ≤ Shift.avg (fun d => correction t d)
  simpa only [correction,gain,price,log_exp,Shift.collision_eq t] using z

theorem meanProfit (M : Family b p) (h : ∀ j, 0 < Z k (M j))
    (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b)
    (pc : 256000*b ≤ P) (eq : p=P*k) :
    (b:ℝ)*k*log b/32000 ≤ Shift.avg (fun d =>
      ∑ t, Occ.prob M k t * correction t d) := by
  rw [Shift.avgSum univ (fun d t => Occ.prob M k t * correction t d)]
  have le := sum_le_sum (s:=univ) fun t _ => mul_le_mul_of_nonneg_left
     (shiftProfit t big bb pc eq) (Occ.prob_nonneg M h t)
  rw [←sum_mul,Occ.prob_sum M h,one_mul] at le
  simp_rw [Shift.scale]
  exact le

def score (k : ℕ) (z : ℂ) (perm : Equiv.Perm (Fin p)) := log (Z k (phase perm z))

theorem grow (perm : Equiv.Perm (Fin p)) (hk : k ≤ p)
    (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b)
    (pc : 256000*b ≤ P) (eq : p=P*k)
    (step : ∀ d, Round b p k perm d) :
    ∃ E : Expect (Equiv.Perm (Fin (b*p))), Law E ∧
      ∀ z : ℂ, ‖z‖=1 → ‖1+star z‖ ≤ 1 →
      (b:ℝ)*score k z perm + (b:ℝ)*k*log b/32000 ≤ E (score (k*b) z) := by
  classical
  unfold Round at step
  choose n ord spec using step
  let l := (univ : Finset (Shift.Groups p)).toList
  let start : Masks p := fun _ => none
  let samp (d : Shift.Shifts b p) (ω : Masks p) := parent (fun _ => perm) (ord d ω)
  let F := fun d (f : Equiv.Perm (Fin (b*p)) → ℝ) =>
    Occ.draws (n d) l (fun ω => f (samp d ω)) start
  refine ⟨fun f => Shift.avg (fun d => F d f),bind (F:=F) (uniform _) (fun d =>
    map (mask (n d) l start) (samp d)),?_⟩
  intro z unit small
  let M : Family b p := fun _ => phase perm z
  have pos (j : Fin b) : 0 < Z k (M j) := zero_lt_one.trans_le (phaseMass perm hk unit small)
  have bp : 0 < (b:ℝ) := lt_of_lt_of_le (by norm_num) bb
  let val (d : Shift.Shifts b p) := ∑ t, Occ.prob M k t * correction t d
  have each (d : Shift.Shifts b p) :
      (b:ℝ) * score k z perm + val d ≤ F d (score (k*b) z) := by
    obtain ⟨A,select,slices,actual⟩ := spec d z unit small
    have est := Occ.recurse (n d) Shift.a A (Shift.occ d) bp big M k
      (price d) select pos slices l (nodup_toList _)
    have e : ∑ j, log (Z k (M j)) = b * score k z perm := by
      simp only [M,score,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [e] at est
    apply est.trans_eq
    apply completed
    · intro ω all
      rw [actual ω all,rowBodyZ]; rfl
    · simp [l]
  have e := Shift.mono each
  rw [Shift.plus,Shift.const] at e
  exact le_trans (add_le_add le_rfl (meanProfit M pos big bb pc eq)) e

#print axioms grow
end
end BitScale.Recursion
