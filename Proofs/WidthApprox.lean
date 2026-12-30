import WidthPlanar
namespace BitScale.Width
open Finset Matrix KleinSwap
variable {m n : ℕ}

def Dictionary (P : Paths n) (e : Arcs n → Fin m) (q j : ℕ) : Prop :=
  ∃ (v : Fin q → Fin m → ℝ) (u : Fin n → Fin n → Fin q → ℝ),
    ∀ s t, ∑ k, ((inc ((P s t).map e) k : ℝ) - ∑ a, u s t a * v a k)^2 ≤ 2^j

def FitsWidth (P : Paths n) (e : Arcs n → Fin m) (a : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ q, q*2^j ≤ a ∧ Dictionary P e q j

theorem identityDict (P : Paths n) (e : Arcs n → Fin m) (j : ℕ) :
    Dictionary P e m j := by
  refine ⟨fun a k => if a = k then 1 else 0, fun s t a => (inc ((P s t).map e) a : ℝ),?_⟩
  intro s t
  simp [mul_ite]

theorem lastEmpty (P : Paths n) (e : Arcs n → Fin m) (a : ℕ)
    (h : FitsWidth P e a) :
    ∃ (J : ℕ) (q : ℕ → ℕ), q J = 0 ∧ (∀ i, q i ≤ m) ∧ (∀ i, q i * 2^i ≤ m+a) ∧
      ∀ i ≤ J, Dictionary P e (q i) i := by
  have ex (j : ℕ) : ∃ q, q ≤ m ∧ q*2^j ≤ m+a ∧ Dictionary P e q j := by
    by_cases z : j = 0
    · subst j; exact ⟨m,le_rfl,by simp,identityDict _ _ _⟩
    obtain ⟨q,sz,d⟩ := h j (by omega)
    by_cases b : q ≤ m
    · exact ⟨q,b,by omega,d⟩
    exact ⟨m,le_rfl,(Nat.mul_le_mul_right _ (by omega : m ≤ q)).trans (by omega),
      identityDict _ _ _⟩
  choose q b sz good using ex
  let J := (m+a).log2+1
  refine ⟨J,q,?_,b,sz,fun i _ => good i⟩
  by_contra! bad
  have g : 2^J ≤ q J * 2^J := Nat.le_mul_of_pos_left _ (by omega)
  exact (not_le.mpr Nat.lt_log2_self) (g.trans (sz J))
end BitScale.Width
namespace BitScale.Width
open Finset Matrix KleinSwap
variable {m n : ℕ}

theorem basisApprox (P : Paths n) (e : Arcs n → Fin m) {j q : ℕ} (h : Dictionary P e q j)
    (A : Matrix (Fin m) (Fin m) ℤ) (d : Fin m → ℤ)
    (ok : ∀ i, Admitted (signedRow (recovery e P)) (A i) ∧ (d i = 0 ∨ d i = 1))
    (l : Fin m) : Approx (A.updateCol l d) q j := by
  obtain ⟨v,u,dic⟩ := h
  let val := fun (c : Fin q → ℝ) k => ∑ a, c a * v a k
  let err := fun (r : Row m) (c : Fin q → ℝ) k => ((r k:ℝ) - val c k)^2
  have unit (i : Fin m) : ∑ k, err (unitRow i) 0 k = 1 := by
    simp [err,val,unitRow,apply_ite]
  have scale : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have simple (i : Idx n m) : ∃ c, ∑ k, err (recovery e P i) c k ≤ 9*2^j := by
    rcases i with i|⟨s,a,b⟩
    · exact ⟨0,by rw [recovery,unit]; linarith⟩
    let f := fun i => ((inc ((P s a).map e) i:ℝ) - val (u s a) i)
    let g := fun i => ((inc ((P s b).map e) i:ℝ) - val (u s b) i)
    have fl : ∑ i, f i ^ 2 ≤ 2^j := dic s a
    have gl : ∑ i, g i ^ 2 ≤ 2^j := dic s b
    let k := e (a,b)
    refine ⟨u s a - u s b,?_⟩
    have each (i : Fin m) :
        err (recovery e P (.inr (s,a,b))) (u s a-u s b) i ≤
        3 * (f i ^ 2 + g i ^ 2 + err (unitRow k) 0 i) := by
      have bound (x y z : ℝ) : (x-y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
        linarith only [sq_nonneg (x+y),sq_nonneg (x-z),sq_nonneg (y+z)]
      have r := bound (f i) (g i) (unitRow k i)
      have diff : val (u s a-u s b) i = val (u s a) i - val (u s b) i := by
        simp [val,sub_mul,sum_sub_distrib]
      have zero : val 0 i = 0 := by simp [val]
      simp only [err,recovery,Int.cast_add,Int.cast_sub,diff,zero,sub_zero]
      convert r using 2
      unfold f g k
      ring
    apply (sum_le_sum (fun i _ => each i)).trans
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,unit]
    linarith
  have row (i : Fin m) : ∃ c, ∑ k, err (A i) c k ≤ 9*2^j := by
    rcases (ok i).1 with ⟨⟨l,b⟩,eq⟩|⟨k,eq⟩
    · obtain ⟨c,hc⟩ := simple l
      rw [eq]
      cases b
      · refine ⟨-c,?_⟩
        have neg (k) : val (-c) k = -val c k := by simp [val,Finset.sum_neg_distrib]
        have o (k) : err (signedRow (recovery e P) (l,false)) (-c) k =
            err (recovery e P l) c k := by
          simp only [signedRow,Bool.false_eq_true,↓reduceIte,err,neg,Pi.neg_apply,Int.cast_neg]
          ring
        simp only [o]; exact hc
      · exact ⟨c,hc⟩
    · exact ⟨0,by rw [eq,unit];linarith⟩
  choose c up using row
  refine ⟨c,fun a k => if k = l then 0 else v a k,?_⟩
  intro i
  have each (k) : (((A.updateCol l d) i k:ℝ) -
      ∑ a, c i a*(if k=l then 0 else v a k))^2 ≤
      err (A i) (c i) k + (if k=l then 1 else 0) := by
    rw [updateCol_apply]
    by_cases b : k=l
    · subst k
      have non : 0 ≤ err (A i) (c i) l := sq_nonneg _
      rcases (ok i).2 with g|g <;> simp [g] <;> linarith
    · simp [b,err,val]
  apply (sum_le_sum (fun k _ => each k)).trans
  rw [sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,↓reduceIte]
  linarith [up i]

theorem widthUpper {G : Fin n → Fin n → Prop} (e : Arcs n → Fin m)
    (P : Paths n) (x : Point m) (hm : 0 < m)
    (pos : ∀ i, 0 < x i) (init : ∀ s, P s s = [])
    (table : ∀ s u, Reach G s u → Optimal G (x ∘ e) s u (P s u))
    (a : ℕ) (dic : FitsWidth P e a)
    (svd : ∀ M : Matrix (Fin m) (Fin m) ℤ, ClassicalSVD M) :
    ∃ W, Fits G W (m*(((m+a)/m).log2+7)+1) ∧
      ∀ s t p, Optimal G (x ∘ e) s t p ↔ Optimal G W s t p := by
  obtain ⟨J,q,last,b,sz,cover⟩ := lastEmpty P e a dic
  have sum := rankSum q _ _ J _ b sz (scaleChoice m (m+a) hm)
  let B := 4*m + ∑ j ∈ range J, q j
  have bound : MinorBound (signedRow (recovery e P)) (2^B) := by
    intro A d ok l
    exact determinant _ J q (svd _) last (fun i hi => basisApprox P e (cover i hi) A d ok l)
  obtain ⟨z,ok,h⟩ := weightedProfile e P x pos init table _ bound
  have high : B < m*(((m+a)/m).log2+7)+1 := by unfold B; linarith
  exact ⟨z ∘ e,fun u v _ => ⟨(ok _).1,lt_of_le_of_lt (ok _).2
    (pow_lt_pow_right₀ (by norm_num) high)⟩,h⟩
#print axioms basisApprox
#print axioms widthUpper
end BitScale.Width
