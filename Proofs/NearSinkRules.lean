import NearPotential
namespace BitScale.Digits
open Fraction KleinSwap
variable {b : ℕ}
theorem sigDiff (i j : Idx b) : (key i j).val-(phys i j).val = i.val := by simp [key]
theorem signalPos (i : Idx b) (j : Physical b) (r : Fin 6) (a : Fin 5) :
    0 < colPrice i r j a := by
  have z := levelsNear i j
  rcases rFive a with rfl|rfl|rfl|rfl|rfl <;> simp [colPrice] <;> (try split_ifs) <;> omega
theorem privPos (i : Idx b) (r : Fin 6) (a : Fin 4) :
    0 < localPrice i r a := by
  have z := rowBounds i
  rcases rFour a with rfl|rfl|rfl|rfl <;> simp [localPrice] <;> (try split_ifs) <;> omega

theorem sigSink (i j : Idx b) (a : Fin 5) (d : Fin 10) (r : Fin 3)
    (pos : 0 < sigCharge (key i j) d (phys i j) a)
    (all : ∀ u : Fin 6, u.val < 3 → cellValue i (phys i j) u d ≤
      colPrice i u (phys i j) a + sigCharge (key i j) d (phys i j) a)
    (hit : cellValue i (phys i j) (ir r) d =
      colPrice i (ir r) (phys i j) a + sigCharge (key i j) d (phys i j) a) :
    Exact (insideM i r) (.sig (phys i j) a) (.cellSink (key i j) d) := by
  refine ⟨⟨pos,?_⟩,by simpa only [phi,raw,insideM,sinkAt,charge] using hit⟩
  rintro ⟨_|k,u⟩ v h
  · exact ⟨trivial,by simpa [phi,raw,sinkVal,charge] using pos.le⟩
  refine ⟨trivial,?_⟩
  by_cases e : k=i
  · subst k;simpa only [phi,raw,sinkAt,charge] using all u (v.resolve_left (by simp))
  · have z := otherSink e (h k rfl) u d
    simp only [phi,raw,z,charge];exact add_nonneg (signalPos _ _ _ _).le pos.le

theorem privSink (i j : Idx b) (a : Fin 4) (d : Fin 10) (r : Fin 3)
    (pos : 0 < charge (.priv i a) (.cellSink (key i j) d))
    (all : ∀ u : Fin 6, u.val < 3 → cellValue i (phys i j) u d ≤
      localPrice i u a + charge (.priv i a) (.cellSink (key i j) d))
    (hit : cellValue i (phys i j) (ir r) d =
      localPrice i (ir r) a + charge (.priv i a) (.cellSink (key i j) d)) :
    Exact (insideM i r) (.priv i a) (.cellSink (key i j) d) := by
  refine ⟨⟨pos,?_⟩,by simpa only [phi,raw,insideM,sinkAt] using hit⟩
  rintro ⟨k,u⟩ v h
  refine ⟨trivial,?_⟩
  rcases (show k = none ∨ k = some i from h.1) with rfl|rfl
  · exact add_nonneg (privPos i u a).le pos.le
  · simpa only [phi,raw,sinkAt] using all u (v.resolve_left (by simp))
#print axioms sigSink
end BitScale.Digits
