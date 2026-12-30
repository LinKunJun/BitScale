import FractionWalk
namespace BitScale.Fraction
open KleinSwap Finset
section
variable {A E B F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Nonempty A] [Nonempty B] [Nonempty E] [Nonempty F]
theorem twoLevelVary {d : ℕ} {R : Box A E} {C : A → Box B F} (SR : Strong R d) (SC : ∀ i, Strong (C i) d)
    (D : A → Finset B) (M : Finset A)
    (size : sparseRows (Fintype.card B) d D M)
    (s : A → Row) (a : A → B → Cell) (peak : ℤ)
    (rk : ∀ i, i ∉ M → totalRow (s i) peak)
    (cl : ∀ i, i ∉ M → ∀ j, j ∉ D i → completed (s i) (a i j))
    (inside : ∀ i, i ∉ M → ∀ j k, j ∉ D i → k ∉ D i → (C i).adj j k →
      cross (a i j).g (a i k).v (s i).z)
    (outside : ∀ i j, i ∉ M → j ∉ M → R.adj i j → forward (s i) (s j))
    (b : ℕ) (exponent : b*(8^d)^2 ≤ Fintype.card A * (Fintype.card B - 8^d)) :
    2^b + 1 ≤ peak := by
  classical
  obtain ⟨Z,sz,good⟩ := rowBudget D M size
  obtain ⟨x,y,k,p,len⟩ := surviving SR Z sz
  let l := (Fintype.card B + 8^d - 1)/8^d
  have ceil (j : ℕ) : l ≤ j ↔ Fintype.card B ≤ 8^d*j := by
    have den : 0 < 8^d := by positivity
    unfold l; rw [Nat.div_le_iff_le_mul_add_pred den]; omega
  have long (i : A) (h : i ∉ Z) : 2^(l-1) * low (s i) ≤ high (s i) := by
    obtain ⟨hm,bd⟩ := good i h
    obtain ⟨u,v,t,q,nt⟩ := surviving (SC i) (D i) bd
    have lower := (rowControl (rk i hm)).1
    have h1 := growCells q (fun j => input (a i j)) (low (s i)) (high (s i))
      (fun j hj => (cellControl (cl i hm j hj)).1)
      (fun j r hj hr o => crossingDouble (rk i hm) (cl i hm j hj) (cl i hm r hr) (inside i hm j r hj hr o))
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (Nat.sub_le_sub_right ((ceil t).mpr nt) 1)) (by omega)) h1
  have h2 := grow p (fun i => low (s i)) (fun i => high (s i)) (l-1) long
    (fun i j hi hj h => outerPass (outside i j (good i hi).1 (good j hj).1 h))
  have p8 : 0 < 8^d := by positivity
  have posB : 0 < Fintype.card B := Fintype.card_pos
  have full := (ceil l).mp le_rfl
  have lp : 1 ≤ l := by
    by_contra! fail
    have z : l = 0 := Nat.lt_one_iff.mp fail
    rw [z,mul_zero] at full;omega
  have ass : Fintype.card B - 8^d ≤ 8^d*(l-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have bigger : b ≤ k*(l-1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (8^d)^2 by positivity)
    linarith only [exponent,Nat.mul_le_mul len ass]
  have le := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) bigger
  have start := (rowControl (rk x (good x p.first).1)).1
  have last := (rowControl (rk y (good y p.last).1)).2.1
  have hh := mul_le_mul_of_nonneg_left start (show (0:ℤ) ≤ 2^(k*(l-1)) by positivity)
  linarith only [le,hh,h2,last]

end
variable {V A D R C E F : Type} [Fintype V] [Fintype A] [Fintype D] [Fintype R]
  [Fintype C] [Fintype E] [Fintype F] [Nonempty A] [Nonempty R] [Nonempty C]
  [Nonempty E] [Nonempty F]
variable {G : V → V → Prop} {w : Edge V → ℤ}
theorem failedMassVary {E F : Type} [Fintype E] [Fintype F] [Nonempty E] [Nonempty F]
    (bad : Label A D R C → Bool) (p : Label A D R C → ℝ)
    (r : ℝ) (d : ℕ) (rp : 0 < r)
    (pr : ∀ a i, p (.inl (a,i)) = 1 / (r * Fintype.card R))
    (pc : ∀ a i j, p (.inr (a,i,j)) = 1 / (r * Fintype.card R * Fintype.card C))
    {P : Box R E} {Q : R → Box C F} (SR : Strong P d) (SC : ∀ i, Strong (Q i) d)
    (s : R → Row) (a : R → C → Cell) (peak : ℤ)
    (rk : ∀ i, i ∉ missRows bad → totalRow (s i) peak)
    (cl : ∀ i, i ∉ missRows bad → ∀ j, j ∉ missCells bad i → completed (s i) (a i j))
    (inside : ∀ i, i ∉ missRows bad → ∀ j k, j ∉ missCells bad i → k ∉ missCells bad i → (Q i).adj j k →
      cross (a i j).g (a i k).v (s i).z)
    (outside : ∀ i j, i ∉ missRows bad → j ∉ missRows bad → P.adj i j → forward (s i) (s j))
    (b : ℕ) (exponent : b*(8^d)^2 ≤ Fintype.card R * (Fintype.card C - 8^d))
    (small : peak < 2^b) :
    1 / (((4:ℝ)*32^d)^2 * r) < ∑ i ∈ univ.filter (fun i => bad i = true), p i := by
  by_contra! low
  have g := twoLevelVary SR SC _ _ (smallMass bad p r d rp pr pc low) s a peak rk cl inside outside b exponent
  omega
theorem localFailureVary
    (bad : Label A D R C → Bool) (p : Label A D R C → ℝ)
    (r : ℝ) (d : ℕ) (rp : 0 < r)
    (pr : ∀ a i, p (.inl (a,i)) = 1 / (r * Fintype.card R))
    (pc : ∀ a i j, p (.inr (a,i,j)) = 1 / (r * Fintype.card R * Fintype.card C))
    {P : Box R E} {Q : R → Box C F} (SR : Strong P d) (SC : ∀ i, Strong (Q i) d)
    (roots : R → Roots V) (s : R → RowNodes V) (a : R → C → ColNodes V)
    (rk : ∀ i, i ∉ missRows bad → rowRequests G w (roots i) (s i))
    (cl : ∀ i, i ∉ missRows bad → ∀ j, j ∉ missCells bad i →
      cellRequests G w (roots i) (s i) (a i j))
    (inside : ∀ i, i ∉ missRows bad → ∀ j k, j ∉ missCells bad i → k ∉ missCells bad i → (Q i).adj j k →
      crossRequests G w (roots i) (a i j).g (a i k).v (s i).z)
    (outside : ∀ i j, i ∉ missRows bad → j ∉ missRows bad → P.adj i j →
      outerRequests G w (roots i) (roots j) (s i) (s j))
    (b : ℕ) (exponent : b*(8^d)^2 ≤ Fintype.card R * (Fintype.card C - 8^d))
    (fit : Fits G w b) :
    1 / (((4:ℝ)*32^d)^2 * r) < ∑ i ∈ univ.filter (fun i => bad i = true), p i := by
  have pos : ∀ i j, G i j → 0 < w (i,j) := fun i j h => (fit i j h).1
  have up : ∀ i j, G i j → w (i,j) ≤ 2^b-1 := by intro i j h;have := (fit i j h).2;omega
  obtain ⟨t⟩ := hasDist pos
  exact failedMassVary bad p r d rp pr pc SR SC
    (fun i => asRow t (roots i) (s i)) (fun i j => asCell t (roots i) (a i j)) (2^b-1)
    (fun i h => forceRow t pos up (rk i h))
    (fun i h j m => forceCell t (cl i h j m))
    (fun i h j k m n o => forceCross t (inside i h j k m n o))
    (fun i j h l o => forceOuter t (outside i j h l o))
    b exponent (by omega)

#print axioms localFailureVary
end BitScale.Fraction
