import OccBlock
namespace BitScale.Occ
open Finset Matrix Minor
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]
variable {I : Type} [Fintype I] [DecidableEq I]

def flip (S : Finset X) (i : I) :
    Equiv.Perm ((I → ↥S) × ↥S) where
  toFun x := (Function.update x.1 i x.2,x.1 i)
  invFun x := (Function.update x.1 i x.2,x.1 i)
  left_inv := by rintro ⟨x,a⟩; simp
  right_inv := by rintro ⟨x,a⟩; simp

theorem doubleSum (S : Finset X) (i : I) (f : (I → ↥S) → ℝ) :
    (∑ x, ∑ a : ↥S, f (Function.update x i a)) = S.card * ∑ x, f x := by
  have h := Equiv.sum_comp (flip S i) (fun a => f a.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have l : (∑ x, ∑ a : ↥S, f (Function.update x i a)) = ∑ x, ∑ _ : ↥S, f x := h
  simp only [l,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,← mul_sum]

def term (S : Finset X) (A : I → Matrix X X ℂ) (F : (I → X → ℂ) → ℂ)
    (x : I → ↥S) := ‖F (fun i => A i (x i))‖^2

theorem changeStep (W Y : Matrix X X ℂ) (S : Finset X) (C : ℝ) (i : I)
    (bound : ∀ f : (X → ℂ) →ₗ[ℂ] ℂ, ∑ j ∈ S, ‖f (W j)‖^2 ≤ C*∑ j ∈ S, ‖f (Y j)‖^2)
    (F : (I → X → ℂ) → ℂ)
    (lin : ∀ (u : I → X → ℂ) (i : I), ∃ f : (X → ℂ) →ₗ[ℂ] ℂ,
        ∀ v, F (Function.update u i v) = f v)
    (A : I → Matrix X X ℂ) :
    (∑ x, term S (Function.update A i W) F x) ≤ C*∑ x, term S (Function.update A i Y) F x := by
  classical
  by_cases e : S.Nonempty
  · have sp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr e
    apply le_of_mul_le_mul_left _ sp
    rw [mul_left_comm _ C,←doubleSum S i,←doubleSum S i,mul_sum]
    apply sum_le_sum
    intro x _
    let u := fun l => A l (x l)
    obtain ⟨f,hf⟩ := lin u i
    have eq (B : Matrix X X ℂ) (v : ↥S) :
        term S (Function.update A i B) F (Function.update x i v) = ‖f (B v)‖^2 := by
      unfold term
      rw [←hf]
      congr 3
      funext l
      by_cases same : l = i
      · subst l; simp
      · simp [Function.update_of_ne same,u]
    simp only [eq]
    have h := bound f
    rw [sum_subtype S (p:=fun l => l ∈ S) (fun l => Iff.rfl),sum_subtype S (p:=fun l => l ∈ S) (fun l => Iff.rfl)] at h
    exact h
  · have empty : IsEmpty (I → ↥S) := ⟨fun x => e ⟨_,(x i).property⟩⟩
    simp

theorem tensor (W Y : Matrix X X ℂ) (S : Finset X) (C : ℝ) (pos : 0 ≤ C)
    (bound : ∀ f : (X → ℂ) →ₗ[ℂ] ℂ, ∑ j ∈ S, ‖f (W j)‖^2 ≤ C*∑ j ∈ S, ‖f (Y j)‖^2)
    (F : (I → X → ℂ) → ℂ)
    (lin : ∀ (u : I → X → ℂ) (i : I), ∃ f : (X → ℂ) →ₗ[ℂ] ℂ,
        ∀ v, F (Function.update u i v) = f v) :
    (∑ x : I → ↥S, ‖F (fun j => W (x j))‖^2) ≤ C^(Fintype.card I)*
        ∑ x : I → ↥S, ‖F (fun j => Y (x j))‖^2 := by
  classical
  let A := fun (s : Finset I) (i : I) => if i ∈ s then W else Y
  have step (s : Finset I) :
      (∑ x, term S (A s) F x) ≤ C^s.card * ∑ x, term S (A ∅) F x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s out ih =>
      have e : Function.update (A s) i W = A (insert i s) := by
        funext l
        by_cases eq : l = i
        · subst l;simp [A]
        · simp [A,eq]
      have h : Function.update (A s) i Y = A s := by
        conv_lhs =>
          arg 3
          rw [show Y = A s i by simp [A,out]]
        exact Function.update_eq_self _ _
      have a := changeStep W Y S C i bound F lin (A s)
      rw [e,h] at a
      apply a.trans
      rw [card_insert_of_notMem out,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left ih pos
  simpa [term,A] using step univ
#print axioms tensor
end
end BitScale.Occ
