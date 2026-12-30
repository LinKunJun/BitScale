import RotationTail
namespace BitScale.Rotation
open Complex

noncomputable def gap (a : ℂ) : List ℂ → ℝ
 | [] => 0
 | b::l => normSq (b-a)+gap b l

theorem gapLe (a z : ℂ) (l : List ℂ) : gap a l ≤ energy (coeff a l z) := by
  induction l generalizing a with
  | nil => simp [gap,coeff,energy,normSq_nonneg]
  | cons b l ih =>
    rw [gap,coeff,energy];exact add_le_add le_rfl (ih b)

theorem gapUpper (a : ℂ) (l : List ℂ) :
    gap a l ≤ 2*normSq a + 4*energy l := by
  have h := (gapLe a 0 l).trans (coeffBound a 0 l)
  simpa using h

noncomputable def gains (l : List ℂ) (α : ℂ) (v : Bits) : List ℂ → ℝ
  | [] => 0
  | x::t => normSq (run α l v x) + gains l α v t
noncomputable def weight (l : List ℂ) : List ℂ → ℝ
  | [] => 0
  | x::t => energy (coeff 0 l x) + weight l t

theorem weightLow (l t : List ℂ) : (t.length:ℝ)*gap 0 l ≤ weight l t := by
  induction t with
  | nil => simp [weight]
  | cons x t ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,weight]
    linarith [gapLe 0 x l]

theorem avgCauchy (n : ℕ) (f g : Bits → ℝ) (x y : ℝ) (px : 0 < x) (py : 0 < y)
    (ex : avg n (fun v => f v ^ 2) ≤ 48*x^2) (ey : avg n (fun v => g v ^ 2) ≤ 48*y^2) :
    avg n (fun v => (f v+g v)^2) ≤ 48*(x+y)^2 := by
  apply le_of_mul_le_mul_left _ (mul_pos px py)
  have b := avgLe n (f:=fun v => x*y*(f v+g v)^2)
      (g:=fun v => (x*y+y^2)*(f v)^2 + (x*y+x^2)*(g v)^2) (by
        intro v; linarith only [sq_nonneg (y*f v-x*g v)])
  rw [avgMul,avgPlus,avgMul,avgMul] at b
  linarith only [b,mul_le_mul_of_nonneg_left ex (show 0 ≤ x*y+y^2 by positivity),
    mul_le_mul_of_nonneg_left ey (show 0 ≤ x*y+x^2 by positivity)]

theorem gainMom (α : ℂ) (unit : normSq α = 1) (small : normSq ((1+α)/2) ≤ 1/4)
    (l t : List ℂ) (g : 0 < gap 0 l) :
    weight l t / 3 ≤ avg l.length (fun v => gains l α v t) ∧
    avg l.length (fun v => (gains l α v t)^2) ≤ 48 * (weight l t)^2 := by
  induction t with
  | nil => simp [gains,weight,avgConst]
  | cons x t ih =>
    have lin := runMoment α 1 0 x 0 1 l
    have sq := runMoment α 2 0 x 0 1 l
    simp only [one_mul,zero_add,sub_zero,pow_one] at lin sq
    obtain ⟨h,_,w⟩ := moments α unit small (coeff 0 l x)
    rw [←lin] at h
    rw [←sq] at w
    simp only [gains,weight]
    constructor
    · rw [avgPlus]; linarith [ih.1]
    · by_cases e : t = []
      · subst t
        simpa [gains,weight] using w
      · have nn : 0 < t.length := List.length_pos_of_ne_nil e
        exact avgCauchy _ _ _ _ _ (lt_of_lt_of_le g (gapLe _ _ _))
          ((mul_pos (Nat.cast_pos.mpr nn) g).trans_le (weightLow l t)) w ih.2

theorem positiveTail (α : ℂ) (unit : normSq α = 1) (small : normSq ((1+α)/2) ≤ 1/4)
    (l t : List ℂ) (g : 0 < gap 0 l) (len : t ≠ []) (S : Bits → ℝ)
    (bound : ∀ v, gains l α v t ≤ S v) :
    1/1728 ≤ avg l.length (fun v => if (t.length:ℝ)*gap 0 l/6 ≤ S v then 1 else 0) := by
  have w := weightLow l t
  have pos := (mul_pos (Nat.cast_pos.mpr (List.length_pos_of_ne_nil len)) g).trans_le w
  let V := weight l t
  let U := gains l α
  let event := fun v => if (t.length:ℝ)*gap 0 l/6 ≤ S v then (1:ℝ) else 0
  have point (v) : 576*V*U v t ≤ (U v t)^2 + 96*V^2 + 82944*V^2*event v := by
    have p : 0 < V := pos
    unfold event; split
    · linarith only [sq_nonneg (U v t - 288*V),sq_nonneg V]
    · rename_i h
      have e : U v t ≤ V/6 := (bound v).trans ((lt_of_not_ge h).le.trans
        (div_le_div_of_nonneg_right w (by norm_num)))
      linarith only [sq_nonneg (U v t),mul_le_mul_of_nonneg_left e p.le]
  have b := avgLe l.length point
  rw [avgMul,avgPlus,avgPlus,avgConst,avgMul] at b
  obtain ⟨lo,hi⟩ := gainMom α unit small l t g
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  unfold V U event at b
  linarith only [b,hi,mul_le_mul_of_nonneg_left lo pos.le]
#print axioms positiveTail
end BitScale.Rotation
