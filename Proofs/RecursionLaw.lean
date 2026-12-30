import Shift
import Occ

namespace BitScale.Recursion
open Finset
noncomputable section
abbrev Expect (X : Type) := (X → ℝ) → ℝ
def Law {X : Type} (E : Expect X) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (pr : Ω → ℝ) (x : Ω → X),
    (∀ w, 0 ≤ pr w) ∧ (∑ w, pr w = 1) ∧ ∀ f, E f = ∑ w, pr w*f (x w)
variable {X Y : Type}
theorem point (x : X) : Law (fun f => f x) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => x,fun _ => zero_le_one,by simp,by simp⟩

theorem bind {E : Expect X} {F : X → Expect Y}
    (he : Law E) (hf : ∀ x, Law (F x)) : Law (fun f => E (fun x => F x f)) := by
  classical
  obtain ⟨Ω,inst,p,x,pp,pu,pe⟩ := he
  unfold Law at hf
  choose Δ fint r y hr hu hy using hf
  letI : ∀ i : Ω, Fintype (Δ (x i)) := fun i => fint (x i)
  refine ⟨Σ i, Δ (x i),inferInstance,fun w => p w.1 * r (x w.1) w.2,
    fun w => y (x w.1) w.2,fun w => mul_nonneg (pp _) (hr _ _),?_,?_⟩
  · rw [Fintype.sum_sigma]
    simp only [←mul_sum,hu,mul_one,pu]
  · intro f
    dsimp only
    rw [pe,Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => by simp only [hy,mul_sum,mul_assoc]

theorem map {E : Expect X} (h : Law E) (g : X → Y) : Law (fun f => E (fun x => f (g x))) :=
  bind (F:=fun x f => f (g x)) h (fun x => point _)

theorem mono {E : Expect X} (h : Law E) {f g : X → ℝ} (le : ∀ x, f x ≤ g x) : E f ≤ E g := by
  obtain ⟨Ω,inst,p,x,pp,pu,pe⟩ := h
  rw [pe,pe]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le _) (pp _))

theorem affine {E : Expect X} (h : Law E) (f : X → ℝ) (a c : ℝ) :
    E (fun x => a*f x + c) = a * E f + c := by
  obtain ⟨Ω,inst,p,x,pp,pu,pe⟩ := h
  rw [pe,pe]
  simp only [mul_add,sum_add_distrib,←sum_mul,pu,one_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem coin (a b : Expect X) (ha : Law a) (hb : Law b) :
    Law (fun f => (a f+b f)/2) := by
  obtain ⟨Ω,inst,p,x,pp,pu,pe⟩ := ha
  obtain ⟨Δ,j,q,y,qp,qu,qe⟩ := hb
  refine ⟨Ω ⊕ Δ,inferInstance,Sum.elim (fun w => p w/2) (fun w => q w/2),Sum.elim x y,?_,?_,?_⟩
  · rintro (i|i)
    · exact div_nonneg (pp i) (by norm_num)
    · exact div_nonneg (qp i) (by norm_num)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,div_eq_mul_inv,←sum_mul,pu,qu]
    norm_num
  · intro f
    dsimp only
    rw [Fintype.sum_sum_type,pe,qe]
    simp only [Sum.elim_inl,Sum.elim_inr,div_eq_mul_inv,add_mul,sum_mul]
    exact congrArg₂ (·+·) (sum_congr rfl fun i _ => by ring) (sum_congr rfl fun i _ => by ring)

theorem uniform (X : Type) [Fintype X] [Nonempty X] : Law (Shift.avg (I:=X)) := by
  have p : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨X,inferInstance,fun _ => (Fintype.card X:ℝ)⁻¹,id,fun _ => by positivity,
    by simp [p.ne'],fun f => by simp only [Shift.avg,mul_sum,id]⟩

theorem bits (n : ℕ) : Law (Rotation.avg n) := by
  induction n with
  | zero => exact point (fun _ => false)
  | succ n ih =>
    exact coin _ _ (map ih (Rotation.front false)) (map ih (Rotation.front true))

theorem mask {G : Type} [DecidableEq G] (n : G → ℕ) (l : List G) (σ : Occ.Mask G) :
    Law (fun f => Occ.draws n l f σ) := by
  induction l generalizing σ with
  | nil => exact point σ
  | cons g l ih =>
    exact bind (F:=fun v f => Occ.draws n l f (Function.update σ g (some v))) (bits (n g)) (fun v => ih _)

#print axioms mask
end
end BitScale.Recursion
