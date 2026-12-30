import FractionLoss
namespace BitScale.Fraction
open Finset
variable {A D R C : Type} [Fintype A] [Fintype D] [Fintype R] [Fintype C]
variable [Nonempty A] [Nonempty R] [Nonempty C]

abbrev Label (A D R C : Type) := (A × R) ⊕ (D × R × C)
open scoped Classical
noncomputable def missRows (bad : Label A D R C → Bool) : Finset R :=
  univ.filter fun i => ∃ a, bad (.inl (a,i)) = true
noncomputable def missCells (bad : Label A D R C → Bool) (i : R) : Finset C :=
  univ.filter fun j => ∃ a, bad (.inr (a,i,j)) = true

theorem smallMass (bad : Label A D R C → Bool) (p : Label A D R C → ℝ)
    (r : ℝ) (d : ℕ) (rp : 0 < r)
    (pr : ∀ a i, p (.inl (a,i)) = 1 / (r * Fintype.card R))
    (pc : ∀ a i j, p (.inr (a,i,j)) = 1 / (r * Fintype.card R * Fintype.card C))
    (bound : (∑ i ∈ univ.filter fun i => bad i = true, p i) ≤
      1 / (((4:ℝ)*32^d)^2 * r)) :
    sparseRows (Fintype.card C) d (missCells bad) (missRows bad) := by
  classical
  let m := Fintype.card R
  let n := Fintype.card C
  have mp : (0:ℝ) < m := by exact_mod_cast (Fintype.card_pos (α:=R))
  have np : (0:ℝ) < n := by exact_mod_cast (Fintype.card_pos (α:=C))
  let z := fun i => if bad i = true then p i else 0
  have mass : ((∑ i, z i) * (r*m*n)) =
       ((univ.filter (fun a : A × R => bad (.inl a) = true)).card:ℝ)*n +
       ((univ.filter (fun a : D × R × C => bad (.inr a) = true)).card:ℝ) := by
    have row (e : A × R) : z (.inl e) * (r*m*n) = (if bad (.inl e) then (1:ℝ) else 0)*n := by
      obtain ⟨a,i⟩ := e
      unfold z
      by_cases h : bad (.inl (a,i)) = true
      · rw [ite_eq_left h,ite_eq_left h,pr]
        change 1 / (r*m) * (r*m*n) = 1*n
        field_simp
      · simp [h]
    have col (e : D × R × C) : z (.inr e) * (r*m*n) = if bad (.inr e) then (1:ℝ) else 0 := by
      obtain ⟨a,i,j⟩ := e
      unfold z
      by_cases h : bad (.inr (a,i,j)) = true
      · rw [ite_eq_left h,ite_eq_left h,pc]
        exact one_div_mul_cancel (by positivity : r*m*n ≠ 0)
      · simp [h]
    rw [Fintype.sum_sum_type,add_mul,sum_mul,sum_mul]
    simp only [row,col,←sum_mul,sum_boole]
  have rows : (missRows bad).card ≤ (univ.filter (fun a : A × R => bad (.inl a) = true)).card := by
    let S := (univ.filter (fun a : A × R => bad (.inl a) = true))
    have sub : missRows bad ⊆ S.image Prod.snd := by
      intro i h
      obtain ⟨a,ha⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨(a,i),mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
    exact (card_le_card sub).trans card_image_le
  have cells : (∑ i, (missCells bad i).card) ≤
      (univ.filter (fun a : D × R × C => bad (.inr a) = true)).card := by
    let S := (univ.filter (fun a : D × R × C => bad (.inr a) = true))
    rw [←filterSigma (missCells bad)]
    have sub : (univ.filter fun x : R × C => x.2 ∈ missCells bad x.1) ⊆ S.image Prod.snd := by
      rintro ⟨i,j⟩ h
      obtain ⟨a,ha⟩ := (mem_filter.mp (mem_filter.mp h).2).2
      exact mem_image.mpr ⟨(a,i,j),mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
    exact (card_le_card sub).trans card_image_le
  let β := ((4:ℝ)*32^d)^2
  have bp : 0 < β := by unfold β; positivity
  have sum (x : ℝ) (h : x ≤ 1/(β*r)) : β*(x*(r*m*n)) ≤ (m:ℝ)*n := by
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) bp.le)
    exact le_of_eq (by field_simp)
  rw [sum_filter] at bound
  have h := sum (∑ i, z i) bound
  rw [mass] at h
  have g := Nat.add_le_add (Nat.mul_le_mul_right n rows) cells
  have h' := mul_le_mul_of_nonneg_left
    (show ((missRows bad).card:ℝ)*n + ((∑ i, (missCells bad i).card:ℕ):ℝ) ≤ _ from
      (by exact_mod_cast g : ((missRows bad).card:ℝ)*n + ((∑ i, (missCells bad i).card:ℕ):ℝ) ≤
         ((univ.filter (fun a : A × R => bad (.inl a) = true)).card:ℝ)*n +
         ((univ.filter (fun a : D × R × C => bad (.inr a) = true)).card:ℝ))) bp.le
  have finish := h'.trans h
  unfold sparseRows
  unfold β n m at finish
  exact_mod_cast finish

theorem failedMass {E F : Type} [Fintype E] [Fintype F] [Nonempty E] [Nonempty F]
    (bad : Label A D R C → Bool) (p : Label A D R C → ℝ)
    (r : ℝ) (d : ℕ) (rp : 0 < r)
    (pr : ∀ a i, p (.inl (a,i)) = 1 / (r * Fintype.card R))
    (pc : ∀ a i j, p (.inr (a,i,j)) = 1 / (r * Fintype.card R * Fintype.card C))
    {P : Box R E} {Q : Box C F} (SR : Strong P d) (SC : Strong Q d)
    (s : R → Row) (a : R → C → Cell) (peak : ℤ)
    (rk : ∀ i, i ∉ missRows bad → totalRow (s i) peak)
    (cl : ∀ i, i ∉ missRows bad → ∀ j, j ∉ missCells bad i → completed (s i) (a i j))
    (inside : ∀ i, i ∉ missRows bad → ∀ j k, j ∉ missCells bad i → k ∉ missCells bad i → Q.adj j k →
      cross (a i j).g (a i k).v (s i).z)
    (outside : ∀ i j, i ∉ missRows bad → j ∉ missRows bad → P.adj i j → forward (s i) (s j))
    (b : ℕ) (exponent : b*(8^d)^2 ≤ Fintype.card R * (Fintype.card C - 8^d))
    (small : peak < 2^b) :
    1 / (((4:ℝ)*32^d)^2 * r) < ∑ i ∈ univ.filter (fun i => bad i = true), p i := by
  by_contra! low
  have g := twoLevel SR SC _ _ (smallMass bad p r d rp pr pc low) s a peak rk cl inside outside b exponent
  omega
#print axioms failedMass
end BitScale.Fraction
