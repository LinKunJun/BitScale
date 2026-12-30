import NearInner
namespace BitScale.Digits
open Finset Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}
theorem rowValues {j k : Idx b} (h : (j,k) ∈ rowX b D) :
    outerEntry (rowJoint D j k) = junction (scale (M b)) (levelH (M b) j.val)
      (levelL (M b) k.val) (clock j.val k.val) ∧
    alt (rowJoint D j k) = clock j.val k.val ∧ j.val < k.val := by
  obtain ⟨l,r⟩ := (mem_filter.mp h).2
  rw [rowJoint,dite_eq_left r]
  simp only [outerEntry,alt,Nat.add_sub_of_le (show j.val ≤ k.val from l.le)]
  exact ⟨trivial,trivial,l⟩
theorem outerG (j : Idx b) {x y : V b D}
    (e : (x,y) ∈ ((concreteArray b D).rowLine j).gLine) :
    onG (outerEntry x) (outerEntry y) (chainW (x,y)) := by
  have ib (k : Idx b) : k.val < M b := k.isLt.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have h := localBounds (ib j) (ib j)
  unfold chainW
  cases rowGArc j e with
  | empty =>
    change onG (rightOuter (scale (M b)) (levelH (M b) j.val))
      (junction (scale (M b)) (levelH (M b) j.val) (scale (M b)) (cap b)) (cap b-0)
    simp only [onG,junction,rightOuter,cap];omega
  | first k m =>
    obtain ⟨a,c,l⟩ := rowValues m
    rw [a,c]
    exact (enterOuter _ _ _ _ (rowRanks l) (by omega) (by unfold clock;omega)).1
  | next k l m n lt =>
    have kl : k.val < l.val := lt
    rw [(rowValues m).1,(rowValues n).1,(rowValues m).2.1,(rowValues n).2.1]
    apply passG
    · unfold levelL;apply pow_le_pow_right₀ (by norm_num)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ kl.le) _
    · unfold clock;omega
  | last k m =>
    rw [(rowValues m).1,(rowValues m).2.1]
    have u := localBounds (ib k) (ib k)
    apply passG
    · omega
    · unfold clock cap;have := ib j;have := ib k;omega

theorem outerV (j : Idx b) {x y : V b D}
    (e : (x,y) ∈ ((concreteArray b D).rowLine j).vLine) :
    onV (outerEntry x) (outerEntry y) (chainW (x,y)) := by
  have ib (k : Idx b) : k.val < M b := k.isLt.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have h := localBounds (ib j) (ib j)
  unfold chainW
  cases rowVArc j e with
  | empty =>
    change onV (leftEnd (scale (M b)) (levelL (M b) j.val))
      (junction (scale (M b)) (scale (M b)) (levelL (M b) j.val) (cap b)) (cap b-1)
    simp only [onV,junction,leftEnd,cap];omega
  | first k m =>
    obtain ⟨a,c,l⟩ := rowValues m
    rw [a,c]
    have u := localBounds (ib k) (ib k)
    exact (enterOuter _ _ _ _ (rowRanks l) (by omega) (by unfold clock;omega)).2
  | next k l m n lt =>
    have kl : k.val < l.val := lt
    rw [(rowValues m).1,(rowValues n).1,(rowValues m).2.1,(rowValues n).2.1]
    apply passV
    · unfold levelH;apply pow_le_pow_right₀ (by norm_num)
      exact Nat.mul_le_mul_right _ (by omega)
    · unfold clock;omega
  | last k m =>
    rw [(rowValues m).1,(rowValues m).2.1]
    have u := localBounds (ib k) (ib k)
    apply passV
    · omega
    · unfold clock cap;have := ib j;have := ib k;omega
#print axioms outerG
#print axioms outerV
end BitScale.Digits
