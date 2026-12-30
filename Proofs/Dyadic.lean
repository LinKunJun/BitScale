import SurviveDefs
import AnalysisBounds

namespace BitScale.Survive
open Finset

/-- Standard Alon–Roichman expander theorem in its cyclic, dyadic
specialization. A symmetric random walk with O(log n) generators and
second singular value at most 1/16. We state just its squared norm bound
for real mean-zero functions. N. Alon and Y. Roichman,
Random Cayley graphs and expanders, Random Structures & Algorithms 5 (1994),
https://web.math.princeton.edu/~nalon/PDFS/exp1.pdf .
Absolute eigenvalue formulation: https://www.math.cmu.edu/~lohp/docs/research/thesis2004.pdf
For finitely many small orders one uses every shift and increases C. -/
def Cayley : Prop :=
  ∃ C : ℕ, ∀ j : ℕ, ∃ (D : Finset ℕ) (P : ℕ → ℕ → ℝ),
    D.card ≤ C*(j+1) ∧
    (∀ x ∈ range (2^j), ∑ y ∈ range (2^j), P x y = 1) ∧
    (∀ x ∈ range (2^j), ∀ y ∈ range (2^j), P x y ≠ 0 →
      ∃ d ∈ D, (x+d) % 2^j = y) ∧
    ∀ f : ℕ → ℝ, (∑ x ∈ range (2^j), f x) = 0 →
      256 * ∑ x ∈ range (2^j), (∑ y ∈ range (2^j), P x y * f y)^2 ≤
        ∑ x ∈ range (2^j), (f x)^2

theorem edgeHit {m : ℕ} (p : 0 < m) (P : ℕ → ℕ → ℝ)
    (unit : ∀ x ∈ range m, ∑ y ∈ range m, P x y = 1)
    (contract : ∀ f : ℕ → ℝ, (∑ x ∈ range m, f x) = 0 →
      256 * ∑ x ∈ range m, (∑ y ∈ range m, P x y * f y)^2 ≤
        ∑ x ∈ range m, (f x)^2)
    (S T : Finset ℕ) (s : S ⊆ range m) (t : T ⊆ range m)
    (hs : m ≤ 8*S.card) (ht : m ≤ 8*T.card) :
    ∃ x ∈ S, ∃ y ∈ T, P x y ≠ 0 := by
  by_contra! no
  let f := fun y => (if y ∈ T then (m:ℝ) else 0) - T.card
  have pos : (0:ℝ) < m := by exact_mod_cast p
  have z : (∑ y ∈ range m, f y) = 0 := by
    simp only [f,sum_sub_distrib,←sum_filter,sum_const,card_range,nsmul_eq_mul,
      filter_mem_eq_inter,inter_eq_right.mpr t]
    ring
  have upper : (∑ y ∈ range m, (f y)^2) ≤ (T.card:ℝ)*m^2 := by
    have sq (y) : (f y)^2 =
        (if y ∈ T then (m:ℝ)^2 - 2*m*T.card else 0) + (T.card:ℝ)^2 := by
      unfold f; split <;> ring
    simp only [sq,sum_add_distrib,←sum_filter,sum_const,card_range,nsmul_eq_mul,
      filter_mem_eq_inter,inter_eq_right.mpr t]
    linarith only [mul_nonneg pos.le (sq_nonneg (T.card:ℝ))]
  have atS (x) (hx : x ∈ S) : (∑ y ∈ range m, P x y * f y) = -(T.card:ℝ) := by
    have e (y) : P x y * f y = P x y * (-(T.card:ℝ)) := by
      by_cases h : y ∈ T
      · simp [no x hx y h]
      · simp [f,h]
    simp only [e,←sum_mul,unit x (s hx),one_mul]
  have low := sum_le_sum_of_subset_of_nonneg (f:=fun x => (∑ y ∈ range m, P x y * f y)^2)
    s (by intros;exact sq_nonneg _)
  rw [sum_congr rfl (fun x hx => congrArg (fun v : ℝ => v^2) (atS x hx)),sum_const,nsmul_eq_mul] at low
  have b := (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 256)).trans
    ((contract f z).trans upper)
  have a : (m:ℝ) ≤ 8*S.card := by exact_mod_cast hs
  have c : (m:ℝ) ≤ 8*T.card := by exact_mod_cast ht
  have tc : (0:ℝ) < T.card := by linarith
  have h := mul_le_mul_of_nonneg_left (mul_le_mul a c pos.le (by positivity)) tc.le
  linarith only [b,h,mul_pos tc (pow_pos pos 2)]

theorem injectResidue {S : Finset ℕ} {a t m : ℕ}
    (h : S ⊆ Ico a (a+t)) (l : t ≤ m) :
    (S.image (fun x => x%m)).card = S.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have a1 := mem_Ico.mp (h hx)
  have a2 := mem_Ico.mp (h hy)
  have he' : Nat.ModEq m (a+(x-a)) (a+(y-a)) := by
    rw [Nat.add_sub_of_le a1.1,Nat.add_sub_of_le a2.1]
    exact he
  have e := (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he').eq_of_lt_of_lt
    (by omega) (by omega)
  omega

def lengths (m : ℕ) (D : Finset ℕ) :=
  (D ×ˢ range 3).image (fun p => p.1 % m + m * p.2)

theorem liftLength {m d x y : ℕ} (hm : 0 < m) (le : x < y) (sh : y-x ≤ 2*m)
    (eq : (x%m+d)%m = y%m) (D : Finset ℕ) (hd : d ∈ D) : y-x ∈ lengths m D := by
  rw [Nat.mod_add_mod] at eq
  have rel : Nat.ModEq m (x+d) (x+(y-x)) := by rw [Nat.add_sub_of_le le.le]; exact eq
  have md : d%m = (y-x)%m := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) rel
  have bound : (y-x)/m < 3 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  exact mem_image.mpr ⟨(d,(y-x)/m),mem_product.mpr ⟨hd,mem_range.mpr bound⟩,
    by dsimp only; rw [md,Nat.mod_add_div]⟩
end BitScale.Survive
namespace BitScale.Survive
open Finset

/-- One dyadic modulus just above the interval length suffices.
It avoids boundary losses and needs only three lifts of each shift. -/
theorem sparseExpansion (ar : Cayley) :
    ∃ C : ℕ, ∀ k : ℕ, ∃ D : Finset ℕ,
      D.card ≤ C * (k.log2+2)^2 ∧ (∀ i ∈ D, 0 < i) ∧
      Local k (fun x y => x < y ∧ y-x ∈ D) := by
  obtain ⟨C,g⟩ := ar
  choose D P cap unit supp contraction using g
  refine ⟨3*C,fun k => ?_⟩
  let U := (range (k.log2+2)).biUnion (fun i => lengths (2^i) (D i))
  refine ⟨U.erase 0,?_,fun i hi => Nat.pos_of_ne_zero (mem_erase.mp hi).1,?_⟩
  · have size (j) (hj : j ∈ range (k.log2+2)) :
        (lengths (2^j) (D j)).card ≤ C*(k.log2+2)*3 := by
      unfold lengths
      apply card_image_le.trans
      rw [card_product,card_range]
      exact Nat.mul_le_mul_right _ ((cap j).trans
        (Nat.mul_le_mul_left _ (mem_range.mp hj)))
    apply card_erase_le.trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ _ size).trans
    rw [card_range,smul_eq_mul]
    exact le_of_eq (by ring)
  · intro a t gap ht hg hk S T ss st sa ta
    let j := t.log2+1
    let m := 2^j
    have l : t < m := Nat.lt_log2_self
    have p : 0 < m := ht.trans l
    have u : m ≤ 2*t := by
      unfold m j
      rw [pow_succ',mul_comm 2 t]
      have e := Nat.log2_self_le ht.ne'
      omega
    have big : j ∈ range (k.log2+2) := by
      have lt : t < 2^(k.log2+1) := lt_of_le_of_lt (by omega) Nat.lt_log2_self
      have c := (Nat.log2_lt ht.ne').mpr lt
      simp [j];omega
    let f := fun i : ℕ => i % m
    have sub (L : Finset ℕ) : L.image f ⊆ range m := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ p)
    have s1 : m ≤ 8*(S.image f).card := by
      rw [show (S.image f).card = S.card from injectResidue ss l.le]
      omega
    have t1 : m ≤ 8*(T.image f).card := by
      have b : T ⊆ Ico (a+t+gap) (a+t+gap+t) := by
        rw [show a+t+gap+t=a+2*t+gap by omega]; exact st
      rw [show (T.image f).card = T.card from injectResidue b l.le]
      omega
    obtain ⟨x,xs,y,ys,v⟩ := edgeHit p (P j) (unit j) (contraction j)
       (S.image f) (T.image f) (sub _) (sub _) s1 t1
    obtain ⟨d,hd,e⟩ := supp j x (sub S xs) y (sub T ys) v
    obtain ⟨x,hx,rfl⟩ := mem_image.mp xs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ys
    obtain ⟨b,c⟩ := mem_Ico.mp (ss hx)
    obtain ⟨d1,d2⟩ := mem_Ico.mp (st hy)
    have o : x < y := by omega
    refine ⟨x,hx,y,hy,o,mem_erase.mpr ⟨by omega,mem_biUnion.mpr ⟨j,big,?_⟩⟩⟩
    exact liftLength p o (by omega) e _ hd
#print axioms sparseExpansion
end BitScale.Survive
