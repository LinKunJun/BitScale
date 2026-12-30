import SamplingProduct
namespace BitScale.Sampling
open Finset Real
variable {X Y B C K A D : Type}
abbrev Label (A D B X C Y : Type) := (A × B × X) ⊕ (D × (B × X) × (C × Y))
abbrev Draw (A D B C K X : Type) := (A ⊕ D) × B × C × K × X

structure Motion (K X Y : Type) where
  step : K → Equiv.Perm Y
  enter : K → X → Y → Equiv.Perm X
  translation : ∀ k x y, Function.Bijective (fun t => enter k t y x)
  transitive : ∀ y i l, ∃ e : Equiv.Perm K, ∀ k, step k y = i ↔ step (e k) y = l

def assign (M : Motion K X Y) (d : Draw A D B C K X) (j : X × Y) : Label A D B X C Y :=
  let (r,b,c,k,t) := d
  let x := M.enter k t j.2 j.1
  let y := M.step k j.2
  match r with
  | .inl a => .inl (a,b,x)
  | .inr g => .inr (g,(b,x),(c,y))

variable [Fintype X] [Fintype Y] [Fintype B] [Fintype C] [Fintype A] [Fintype D] [Fintype K]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B] [DecidableEq C] [DecidableEq A] [DecidableEq D]

theorem stepUniform (M : Motion K X Y) (y i : Y) :
    (∑ k, if M.step k y = i then (1:ℝ) else 0) * Fintype.card Y = Fintype.card K := by
  have same (l : Y) : (∑ k, if M.step k y = i then (1:ℝ) else 0) =
      ∑ k, if M.step k y = l then (1:ℝ) else 0 := by
    obtain ⟨e,h⟩ := M.transitive y i l
    exact Fintype.sum_equiv e _ _ (fun k => by simp only [h])
  calc
    _ = ∑ _l : Y, ∑ k, if M.step k y = i then (1:ℝ) else 0 := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ = ∑ l, ∑ k, if M.step k y = l then (1:ℝ) else 0 := sum_congr rfl fun l _ => same l
    _ = _ := by rw [sum_comm];simp

theorem enterUniform (M : Motion K X Y) (k : K) (x : X) (y : Y) (f : X → ℝ) :
    ∑ t, f (M.enter k t y x) = ∑ t, f t :=
  Equiv.sum_comp (Equiv.ofBijective _ (M.translation k x y)) f

theorem rowCount (M : Motion K X Y) (j : X × Y) (a : A) (b : B) (x : X) :
    ((univ.filter (fun d : Draw A D B C K X => assign M d j = .inl (a,b,x))).card:ℝ)
      = Fintype.card C * (Fintype.card K:ℝ) := by
  have e (r : A) (u : B) (k : K) :
      (∑ t, if r=a ∧ u=b ∧ M.enter k t j.2 j.1 = x then (1:ℝ) else 0) =
        if r=a then (if u=b then (1:ℝ) else 0) else 0 := by
    rw [enterUniform M k j.1 j.2 (fun v => if r=a ∧ u=b ∧ v=x then (1:ℝ) else 0)]
    by_cases h : r=a <;> by_cases g : u=b <;> simp [h,g]
  rw [card_filter,Nat.cast_sum]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [assign,
    Sum.inl.injEq,Prod.mk.injEq,reduceCtorEq,ite_false,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp only [e,sum_const_zero,add_zero,sum_const,card_univ,nsmul_eq_mul]
  simp [←mul_sum]

theorem cellCount (M : Motion K X Y) (j : X × Y) (a : D) (b : B) (x : X) (c : C) (y : Y) :
    ((univ.filter (fun d : Draw A D B C K X => assign M d j = .inr (a,(b,x),(c,y)))).card:ℝ)
      * Fintype.card Y = Fintype.card K := by
  have e (r : D) (u : B) (v : C) (k : K) :
      (∑ t, if r=a ∧ (u=b ∧ M.enter k t j.2 j.1 = x) ∧ v=c ∧ M.step k j.2 = y then (1:ℝ) else 0) =
        if r=a then (if u=b then (if v=c then (if M.step k j.2 = y then (1:ℝ) else 0) else 0) else 0) else 0 := by
    rw [enterUniform M k j.1 j.2 (fun l => if r=a ∧ (u=b ∧ l=x) ∧ v=c ∧ M.step k j.2 = y then (1:ℝ) else 0)]
    by_cases h : r=a <;> by_cases g : u=b <;> by_cases f : v=c <;> by_cases q : M.step k j.2 = y <;>
      simp [h,g,f,q]
  rw [card_filter,Nat.cast_sum]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [assign,
    Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq,ite_false,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp only [e,sum_const_zero,zero_add,← ite_sum_zero,sum_ite_eq',mem_univ,↓reduceIte]
  exact stepUniform M j.2 y
end BitScale.Sampling
