import OccBlock
import ShiftOcc

namespace BitScale.Occ
open Finset Matrix Minor Shift
noncomputable section
variable {b p : ℕ}

abbrev RowSet (b p : ℕ) := Finset (Blocks b p)
def groupSet (d : Shifts b p) (g : Groups p) : RowSet b p :=
  univ.filter fun x => group d x = g
def pairs (d : Shifts b p) (i : Signature b p) (K : ℕ) :
    Finset (RowSet b p × RowSet b p) := by
  classical
  exact univ.filter fun x => occ d x.1 = i ∧ x.1.card = K ∧ x.2.card = K
def outside (S : RowSet b p) (x : RowSet b p × RowSet b p) := (x.1 \ S, x.2)
def shells (d : Shifts b p) (g : Groups p) (i : Signature b p) (K : ℕ) :=
  (pairs d i K).image (outside (groupSet d g))

theorem amount (d : Shifts b p) (g : Groups p) (s : RowSet b p) :
    a (occ d s) g = (s ∩ groupSet d g).card := by
  have eq : s ∩ groupSet d g = s.filter (fun x => group d x = g) := by ext; simp [groupSet]
  rw [eq];rfl

theorem sameOcc (d : Shifts b p) (g : Groups p) (s v : RowSet b p)
    (sub : v ⊆ groupSet d g) (sz : v.card = a (occ d s) g) :
    occ d (s \ groupSet d g ∪ v) = occ d s := by
  funext j
  apply Fin.ext
  change a _ _ = a _ _
  rw [amount,amount]
  by_cases e : j=g
  · subst j
    have h : (s \ groupSet d g ∪ v) ∩ groupSet d g = v := by
      ext x; simp only [mem_inter,mem_union,mem_sdiff]
      exact ⟨fun z => z.1.resolve_left (fun a => a.2 z.2),fun z => ⟨.inr z,sub z⟩⟩
    rw [h,sz,amount]
  · congr 1
    ext x
    by_cases m : group d x = j
    · have no : group d x ≠ g := by rw [m];exact e
      have nv : x ∉ v := fun a => no (mem_filter.mp (sub a)).2
      simp [groupSet,nv,m,e]
    · simp [groupSet,m]

theorem props (d : Shifts b p) (g : Groups p) (i : Signature b p) (K : ℕ)
    (z : RowSet b p × RowSet b p) (hz : z ∈ shells d g i K) :
    Disjoint z.1 (groupSet d g) ∧ z.1.card + a i g = z.2.card := by
  obtain ⟨⟨s,t⟩,h,rfl⟩ := mem_image.mp hz
  obtain ⟨eq,r,c⟩ := (mem_filter.mp h).2
  change occ d s = i at eq
  subst i
  refine ⟨disjoint_left.mpr (fun e he => (mem_sdiff.mp he).2),?_⟩
  rw [amount]
  exact (card_sdiff_add_card_inter s (groupSet d g)).trans (r.trans c.symm)

theorem completeFiber (d : Shifts b p) (g : Groups p) (i : Signature b p) (K : ℕ)
    (z : RowSet b p × RowSet b p) (hz : z ∈ shells d g i K)
    (w : RowSet b p × RowSet b p → ℝ) :
    (∑ x ∈ pairs d i K with outside (groupSet d g) x = z, w x) =
      ∑ v ∈ (groupSet d g).powersetCard (a i g), w (z.1 ∪ v,z.2) := by
  obtain ⟨dis,size⟩ := props d g i K z hz
  let S := groupSet d g
  symm
  apply sum_nbij' (fun v => (z.1 ∪ v,z.2)) (fun x => x.1 ∩ S)
  · intro v hv
    obtain ⟨sv,hv⟩ := mem_powersetCard.mp hv
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩,?_⟩
    · obtain ⟨⟨s,t⟩,h,rfl⟩ := mem_image.mp hz
      have e : occ d s = i := (mem_filter.mp h).2.1
      exact (sameOcc d g s v sv (by rw [e];exact hv)).trans e
    · have h : z.2.card = K := by
        obtain ⟨⟨s,t⟩,m,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp m).2.2.2
      exact (card_union_of_disjoint (dis.mono_right sv)).trans (by rw [hv,size,h])
    · obtain ⟨⟨s,t⟩,m,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp m).2.2.2
    · refine Prod.ext ?_ rfl
      change (z.1 ∪ v) \ groupSet d g = z.1
      ext e
      simp only [mem_sdiff,mem_union]
      exact ⟨fun a => a.1.resolve_right (fun p => a.2 (sv p)),
        fun a => ⟨.inl a,disjoint_left.mp dis a⟩⟩
  · intro x hx
    have h := (mem_filter.mp (mem_filter.mp hx).1).2.1
    exact mem_powersetCard.mpr ⟨inter_subset_right,by rw [←h,amount]⟩
  · intro v hv
    have sv := (mem_powersetCard.mp hv).1
    change (z.1 ∪ v) ∩ groupSet d g = v
    ext e
    simp only [mem_inter,mem_union]
    exact ⟨fun a => a.1.resolve_left (fun p => disjoint_left.mp dis p a.2),
      fun a => ⟨.inr a,sv a⟩⟩
  · intro x hx
    rw [← (mem_filter.mp hx).2]
    exact Prod.ext (sdiff_union_inter x.1 S) rfl
  · intro v _; rfl

theorem occupiedBlocks (d : Shifts b p) (g : Groups p) (i : Signature b p) (K : ℕ)
    (A : Matrix (Blocks b p) (Blocks b p) ℂ) :
    occupied A (occ d) K i =
       ∑ z ∈ shells d g i K, block A (groupSet d g) z.1 z.2 (a i g) := by
  classical
  let w := fun x : RowSet b p × RowSet b p => ‖minor A x.1 x.2‖^2
  have eq : occupied A (occ d) K i = ∑ x ∈ pairs d i K, w x := by
    rw [pairs,sum_filter,Fintype.sum_prod_type]
    unfold occupied
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro t _
    by_cases h : s.card = t.card
    · simp only [h,w,and_self]
    · simp [w,minor,h]
  rw [eq,← sum_fiberwise_of_maps_to (g:=outside (groupSet d g)) (t:=shells d g i K)
    (fun x hx => mem_image_of_mem _ hx) w]
  exact sum_congr rfl (fun z hz => completeFiber d g i K z hz w)

theorem mkSlice (d : Shifts b p) (g : Groups p) (i : Signature b p) (K n : ℕ)
    (W : Matrix (Blocks b p) (Blocks b p) ℂ)
    (Y : Rotation.Bits → Matrix (Blocks b p) (Blocks b p) ℂ)
    (pat : ∀ u t : RowSet b p, Disjoint u (groupSet d g) → u.card + a i g = t.card →
      Pattern n (a i g) b (block W (groupSet d g) u t (a i g))
        (fun v => block (Y v) (groupSet d g) u t (a i g))) :
    Slice n (a i g) b (occupied W (occ d) K i)
      (fun v => occupied (Y v) (occ d) K i) := by
  classical
  refine ⟨↥(shells d g i K),inferInstance,
    fun z => block W (groupSet d g) z.val.1 z.val.2 (a i g),
    fun z v => block (Y v) (groupSet d g) z.val.1 z.val.2 (a i g),?_,?_,?_⟩
  · rw [occupiedBlocks d g]
    exact (sum_attach _ _).symm
  · intro v
    dsimp only
    rw [occupiedBlocks d g]
    exact (sum_attach _ _).symm
  · intro z
    have h := props d g i K z.val z.property
    exact ⟨blocknn _ _ _ _ _,pat _ _ h.1 h.2⟩
#print axioms mkSlice
end
end BitScale.Occ
