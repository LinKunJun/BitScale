import AnalysisBounds
namespace BitScale.Rotation
open Complex

noncomputable def energy : List ℂ → ℝ
  | [] => 0
  | a :: t => normSq a + energy t

noncomputable def head (r : ℂ) : List ℂ → ℂ
  | [] => 0
  | a :: t => a + r * head r t

noncomputable def mass (r : ℂ) : List ℂ → ℝ
  | [] => 0
  | _ :: t => normSq (head r t) + mass r t

-- Average of |A+x(a₀+α^ν₁ a₁+α^(ν₁+ν₂) a₂+...)|^(2k) over independent fair bits.
noncomputable def moment (k : ℕ) (α : ℂ) (A x : ℂ) : List ℂ → ℝ
  | [] => normSq A ^ k
  | a :: t => (moment k α (A+x*a) x t + moment k α (A+x*a) (α*x) t)/2

theorem nonneg (l : List ℂ) (r : ℂ) : 0 ≤ energy l ∧ 0 ≤ mass r l := by
  induction l with
  | nil => simp [energy,mass]
  | cons a l ih =>
    exact ⟨add_nonneg (normSq_nonneg _) ih.1, add_nonneg (normSq_nonneg _) ih.2⟩

theorem normSandwich (l : List ℂ) {r : ℂ} (small : normSq r ≤ 1/4) :
    (4:ℝ)/9 * energy l ≤ normSq (head r l) + mass r l ∧
    normSq (head r l) + mass r l ≤ 4 * energy l := by
  have bounds : 4 * energy l ≤ 6*normSq (head r l) + 9 * mass r l ∧
      2*normSq (head r l) + mass r l ≤ 4 * energy l := by
    induction l with
    | nil => simp [head,energy,mass]
    | cons a l ih =>
      have h := mul_le_mul_of_nonneg_right small (normSq_nonneg (head r l))
      rw [← normSq_mul] at h
      have s1 := normSq_nonneg (a+3*(r*head r l))
      have s2 := normSq_nonneg (a-r*head r l)
      have s3 : 2*normSq a ≤ 3*normSq (a+r*head r l)+6*normSq (r*head r l) := by
        simp only [normSq_apply,add_re,add_im,mul_re,mul_im] at *
        norm_num at *
        linarith
      simp only [head,mass,energy]
      constructor
      · linarith only [h,s3,ih.1]
      · have s4 : normSq (a+r*head r l) ≤ 2*normSq a+2*normSq (r*head r l) := by
          rw [normSq_sub] at s2
          rw [normSq_add];linarith
        linarith only [h,s4,ih.2]
  constructor <;> linarith [normSq_nonneg (head r l)]

theorem fourthStep (A z : ℂ) :
    normSq (A+z)^2 + normSq (A-z)^2 ≤
    2 * ((normSq A)^2 + 6 * normSq A * normSq z + (normSq z)^2) := by
  have h := sq_le_sq.mpr (show |(A * (starRingEnd ℂ) z).re| ≤ |‖A * (starRingEnd ℂ) z‖| by
    rw [abs_of_nonneg (norm_nonneg _)]; exact abs_re_le_norm _)
  rw [Complex.sq_norm,normSq_mul] at h
  simp only [normSq_conj] at h
  rw [normSq_add,normSq_sub]
  linarith only [h]

theorem centerVar (α r : ℂ) (unit : normSq α = 1) (eq : r = (1+α)/2) :
    normSq (1-r) = 1 - normSq r := by
  subst r
  have h : 1 - (1+α)/2 = (1-α)/2 := by ring
  rw [h,normSq_div,normSq_div,normSq_sub,normSq_add,unit]
  norm_num [normSq_apply] at *
  linarith
end BitScale.Rotation
namespace BitScale.Rotation
open Complex

theorem conditional (α r : ℂ) (unit : normSq α = 1) (eq : r = (1+α)/2)
    (l : List ℂ) (A x : ℂ) (ux : normSq x = 1) :
    let E := normSq (A+x*head r l)
    let V := (1 - normSq r) * mass r l
    moment 1 α A x l = E + V ∧
      moment 2 α A x l ≤ E^2 + 6*E*V + 3*V^2 := by
  induction l generalizing A x with
  | nil => simp [moment,head,mass]
  | cons a l ih =>
    let B := A+x*head r (a::l)
    let z := (1-r)*x*head r l
    let V := (1 - normSq r) * mass r l
    have iz := ih (A+x*a) x ux
    have ia := ih (A+x*a) (α*x) (by rw [normSq_mul,unit,ux,one_mul])
    have id1 : A+x*a+x*head r l = B+z := by unfold B z;rw [head];ring
    have id2 : A+x*a+α*x*head r l = B-z := by unfold B z;rw [head,eq];ring
    dsimp only at iz ia
    rw [id1] at iz
    rw [id2] at ia
    have var : (1 - normSq r)*mass r (a::l) = normSq z + V := by
      unfold z V
      rw [normSq_mul,normSq_mul,ux,centerVar α r unit eq,mass]
      ring
    have sum : normSq (B+z)+normSq (B-z) = 2*(normSq B + normSq z) := by
      rw [normSq_add,normSq_sub]; ring
    dsimp only
    rw [var,moment,moment]
    change _ = normSq B + _ ∧ _ ≤ normSq B ^ 2 + 6*normSq B*(normSq z+V)+3*(normSq z+V)^2
    constructor
    · unfold V; linarith only [iz.1,ia.1,sum]
    · unfold V
      linarith only [iz.2,ia.2,fourthStep B z,
        congrArg (fun c : ℝ => c*((1-normSq r)*mass r l)) sum,sq_nonneg (normSq z)]

theorem moments (α : ℂ) (unit : normSq α = 1) (small : normSq ((1+α)/2) ≤ 1/4)
    (l : List ℂ) :
    energy l / 3 ≤ moment 1 α 0 1 l ∧ moment 1 α 0 1 l ≤ 4*energy l ∧
      moment 2 α 0 1 l ≤ 48*energy l^2 := by
  let r := (1+α)/2
  have g := conditional α r unit rfl l 0 1 (by simp)
  simp only [one_mul,zero_add] at g
  have h := normSandwich l small
  have e := normSq_nonneg (head r l)
  have b := (nonneg l r).2
  have p := mul_le_mul_of_nonneg_right small b
  have q := mul_nonneg (normSq_nonneg r) b
  change normSq r ≤ _ at small
  change 4/9*energy l ≤ normSq (head r l) + mass r l ∧ _ at h
  have lo : energy l / 3 ≤ moment 1 α 0 1 l := by linarith only [h.1,e,p,g.1]
  have hi : moment 1 α 0 1 l ≤ 4*energy l := by linarith only [h.2,q,g.1]
  have sq := pow_le_pow_left₀ (by linarith [(nonneg l r).1]) hi 2
  rw [g.1] at sq
  exact ⟨lo,hi,by linarith only [g.2,sq,sq_nonneg (normSq (head r l))]⟩
#print axioms moments
end BitScale.Rotation
