import NearChainDefs
namespace BitScale.Digits
open Finset Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}
theorem cellOrder {j k : Physical b} (h : (j,k) ∈ cellX b D) :
    j.val < k.val ∧ (j.val,k.val) ∈ crossings (2^b) b D := by
  refine ⟨?_,(mem_filter.mp h).2⟩
  obtain ⟨⟨a,x,y⟩,m,e⟩ := mem_image.mp (mem_filter.mp h).2
  obtain ⟨s,lt,_⟩ := mem_filter.mp m
  obtain ⟨_,s⟩ := mem_product.mp s
  have hy := mem_range.mp (mem_product.mp s).2
  obtain ⟨l,r⟩ := Prod.mk.inj e
  rw [←l,←r]
  exact Nat.add_lt_add_left (offsetMono (by positivity) lt hy) _
theorem innerG (i : Idx b) (j : Physical b) {x y : V b D}
    (e : (x,y) ∈ ((concreteArray b D).cellLine j).gLine) :
    onG (innerEntry i x) (innerEntry i y) (chainW (x,y)) := by
  have ib : i.val < M b := i.isLt.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have h := localBounds ib j.isLt
  cases cellGArc j e with
  | empty =>
    change onG (cell (scale (M b)) (levelX (M b) i.val j.val)).g
      (junction (scale (M b)) (2*levelX (M b) i.val j.val) (scale (M b)) (cap b)) (cap b-0)
    simp only [onG,junction,cell,cap];omega
  | first k m =>
    obtain ⟨lt,mem⟩ := cellOrder m
    rw [cellJoint,dite_eq_left mem]
    exact (enterInner _ _ _ (clock j.val k.val) (crossRanks (M:=M b) (i:=i.val) lt)
      (by omega) (by unfold clock;omega)).1
  | next k l m n lt =>
    have kl : k.val < l.val := lt
    rw [cellJoint,dite_eq_left (cellOrder m).2,cellJoint,dite_eq_left (cellOrder n).2]
    exact passG _ _ (levelX (M b) i.val k.val) (levelX (M b) i.val l.val)
      (clock j.val k.val) (clock j.val l.val)
      (by unfold levelX;apply pow_le_pow_right₀ (by norm_num);omega) (by unfold clock;omega)
  | last k m =>
    rw [cellJoint,dite_eq_left (cellOrder m).2]
    have u := localBounds ib k.isLt
    exact passG _ _ (levelX (M b) i.val k.val) (scale (M b)) (clock j.val k.val) (cap b)
      (by omega) (by unfold clock cap;omega)
theorem innerV (i : Idx b) (j : Physical b) {x y : V b D}
    (e : (x,y) ∈ ((concreteArray b D).cellLine j).vLine) :
    onV (innerEntry i x) (innerEntry i y) (chainW (x,y)) := by
  have ib : i.val < M b := i.isLt.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have h := localBounds ib j.isLt
  cases cellVArc j e with
  | empty =>
    change onV (cell (scale (M b)) (levelX (M b) i.val j.val)).v
      (junction (scale (M b)) (scale (M b)) (levelX (M b) i.val j.val) (cap b)) (cap b-0)
    simp only [onV,junction,cell,cap];omega
  | first k m =>
    obtain ⟨lt,mem⟩ := cellOrder m
    rw [cellJoint,dite_eq_left mem]
    have u := localBounds ib k.isLt
    exact (enterInner _ _ _ (clock k.val j.val) (crossRanks (M:=M b) (i:=i.val) lt)
      (by omega) (by unfold clock;omega)).2
  | next k l m n lt =>
    have kl : k.val < l.val := lt
    rw [cellJoint,dite_eq_left (cellOrder m).2,cellJoint,dite_eq_left (cellOrder n).2]
    exact passV _ (2*levelX (M b) i.val k.val) (2*levelX (M b) i.val l.val) _
      (clock k.val j.val) (clock l.val j.val)
      (by apply mul_le_mul_of_nonneg_left _ (by norm_num);unfold levelX;apply pow_le_pow_right₀ (by norm_num);omega)
      (by unfold clock;omega)
  | last k m =>
    rw [cellJoint,dite_eq_left (cellOrder m).2]
    have u := localBounds ib k.isLt
    exact passV _ (2*levelX (M b) i.val k.val) (scale (M b)) _ (clock k.val j.val) (cap b)
      (by omega) (by unfold clock cap;omega)
#print axioms innerG
#print axioms innerV
end BitScale.Digits
