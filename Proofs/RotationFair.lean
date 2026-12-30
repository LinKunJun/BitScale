import Rotation
namespace BitScale.Rotation
open Complex
abbrev Bits := ℕ → Bool
def front (b : Bool) (v : Bits) : Bits := fun n => match n with
  | 0 => b
  | k+1 => v k

def shift (v : Bits) := fun i => v (i+1)
@[simp] theorem front0 (b : Bool) (v : Bits) : front b v 0 = b := rfl
@[simp] theorem shiftFront (b : Bool) (v : Bits) : shift (front b v) = v := rfl

noncomputable def avg : ℕ → (Bits → ℝ) → ℝ
  | 0,f => f (fun _ => false)
  | n+1,f => (avg n (fun v => f (front false v))+avg n (fun v => f (front true v)))/2

theorem avgConst (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg,ih];ring

theorem avgPlus (n : ℕ) (f g : Bits → ℝ) :
    avg n (fun v => f v+g v) = avg n f + avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih]
    ring

theorem avgMul (n : ℕ) (c : ℝ) (f : Bits → ℝ) :
    avg n (fun v => c*f v) = c * avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih]
    ring

theorem avgLe (n : ℕ) {f g : Bits → ℝ} (h : ∀ v, f v ≤ g v) :
    avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [avg,avg]
    exact div_le_div_of_nonneg_right (add_le_add
      (ih (fun v => h (front false v))) (ih (fun v => h (front true v)))) (by norm_num)

theorem avgShift (n : ℕ) (f : Bits → ℝ) : avg (n+1) (fun v => f (shift v)) = avg n f := by
  simp only [avg,shiftFront];ring

noncomputable def chosen : List ℝ → Bits → ℝ
  | [],_ => 0
  | x::l,v => (if v 0 then x else 0) + chosen l (shift v)

theorem chosenMean (l : List ℝ) : avg l.length (chosen l) = l.sum/2 := by
  induction l with
  | nil => simp [avg,chosen]
  | cons x l ih =>
    simp only [List.length_cons,avg,chosen,front0,shiftFront,Bool.false_eq_true,↓reduceIte,zero_add,List.sum_cons]
    rw [avgPlus,avgConst,ih];ring

theorem chosenVariance (l : List ℝ) (t : ℝ) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ t) :
    avg l.length (fun v => (chosen l v - l.sum/2)^2) ≤ t * l.sum / 4 := by
  induction l with
  | nil => simp [avg,chosen]
  | cons x l ih =>
    have b := h x (by simp)
    have c := ih (by intro a ha;exact h a (by simp [ha]))
    let u := fun v => chosen l v - l.sum/2
    have e : avg (x::l).length (fun v => (chosen (x::l) v - (x::l).sum/2)^2)
        = avg l.length (fun v => (u v)^2) + x^2/4 := by
      simp only [List.length_cons,avg,chosen,front0,shiftFront,Bool.false_eq_true,↓reduceIte,zero_add,List.sum_cons]
      rw [← avgPlus]
      have eq : ∀ v, (chosen l v - (x+l.sum)/2)^2 + (x + chosen l v - (x+l.sum)/2)^2 =
          2 * (u v)^2 + x^2/2 := by intro v; unfold u; ring
      simp only [eq]
      rw [avgPlus,avgConst,avgMul];ring
    rw [e,List.sum_cons]
    unfold u
    linarith only [c,mul_le_mul_of_nonneg_left b.2 b.1]

noncomputable def run (α : ℂ) : List ℂ → Bits → ℂ → ℂ
  | [],_,z => z
  | x::l,v,z => if v 0 then x + α * (run α l (shift v) z - x)
      else run α l (shift v) z

noncomputable def output (α : ℂ) : List ℂ → Bits → ℝ
  | [],_ => 0
  | x::l,v => (if v 0 then normSq x else 0) + output α l (shift v)

-- A selected entry stays fixed, while an unselected j is transformed by exactly its selected prefix.
noncomputable def rows (α : ℂ) (l : List ℂ) (v : Bits) : ℝ :=
  ((l.zipIdx.map fun e => normSq (if v e.2 then e.1 else
    run α (l.take e.2) v e.1))).sum

noncomputable def coeff (a : ℂ) : List ℂ → ℂ → List ℂ
  | [],z => [z-a]
  | b::l,z => (b-a)::coeff b l z

theorem runMoment (α : ℂ) (k : ℕ) (a z A x : ℂ) (l : List ℂ) :
    avg l.length (fun v => normSq (A+x*(run α l v z-a))^k) =
    moment k α A x (coeff a l z) := by
  induction l generalizing a A x with
  | nil => simp [avg,coeff,run,moment]
  | cons b l ih =>
    simp only [List.length_cons,avg,run,front0,shiftFront,Bool.false_eq_true,↓reduceIte,coeff,moment]
    rw [← ih b (A+x*(b-a)) x,← ih b (A+x*(b-a)) (α*x)]
    congr 2
    all_goals apply congrArg (avg l.length); funext v; congr 2; ring

theorem coeffBound (a z : ℂ) (l : List ℂ) :
    energy (coeff a l z) ≤ 2*normSq a+4*energy l+2*normSq z := by
  have norm (x y : ℂ) : normSq (x-y) ≤ 2*normSq x+2*normSq y := by
    have e := normSq_nonneg (x+y)
    rw [normSq_add] at e; rw [normSq_sub];linarith
  induction l generalizing a with
  | nil => simp only [coeff,energy];linarith [norm z a]
  | cons b l ih =>
    rw [coeff,energy,energy]
    linarith [ih b,norm b a]

theorem remainder (α : ℂ) (unit : normSq α = 1) (small : normSq ((1+α)/2) ≤ 1/4)
    (l : List ℂ) :
    avg l.length (fun v => normSq (run α l v 0)) ≤ 16*energy l := by
  have h := runMoment α 1 0 0 0 1 l
  simp only [one_mul,zero_add,sub_zero,pow_one] at h
  rw [h]
  have e := coeffBound 0 0 l
  simp at e
  linarith [(moments α unit small (coeff 0 l 0)).2.1]
#print axioms remainder
#print axioms chosenVariance
end BitScale.Rotation
