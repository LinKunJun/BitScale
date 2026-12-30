import CrossListLayout
namespace BitScale.Digits
open KleinSwap Fraction Finset
variable {b : ℕ} {D : Finset ℕ}

theorem rowDirectSource (i : Idx b) (r : RowTag) :
    rowSource (D:=D) i r = (rowDirect i r).1 := by
  rcases r with a|⟨⟨d,a,c⟩⟩|j
  · cases a <;> rfl
  · rcases finSeven d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> rfl
  · have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem cellDirectSource (i j : Idx b) (r : CellTag) :
    cellSource (D:=D) i r = (cellDirect i j r).1 := by
  rcases r with ⟨d,a,c⟩|⟨⟨k,x⟩⟩|⟨⟨u,v⟩⟩|s
  · rcases finSeven d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> rfl
  · have h : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases h with rfl|rfl|rfl <;> rfl
  · cases u <;> cases v <;> rfl
  · have h : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem rowActual (i : Idx b) (r : RowTag) :
    Walk (actualGraph b D) (rowSource i r) ((concreteArray b D).row i r).2
      ((concreteArray b D).row i r).1 := by
  rw [rowDirectSource]
  rcases r with a|⟨d⟩|j
  · exact directWalk _ _ _ (rowUse i (.inl a))
  · exact directWalk _ _ _ (rowUse i (.inr (.inl d)))
  · exact chainWalk (L:=(concreteArray b D).rowLine i) topRoots (nodes i).r (nodes i).l
      (ref 0) j (rowG i) (rowV i) (rowUse i (rowChain j))

theorem cellActual (i j : Idx b) (r : CellTag) :
    Walk (actualGraph b D) (cellSource i r) ((concreteArray b D).cell i j r).2
      ((concreteArray b D).cell i j r).1 := by
  rw [cellDirectSource i j r]
  rcases r with a|⟨k⟩|⟨u⟩|s
  · exact directWalk _ _ _ (cellUse i j (.inl a))
  · exact directWalk _ _ _ (cellUse i j (.inr (.inl k)))
  · exact directWalk _ _ _ (cellUse i j (.inr (.inr (.inl u))))
  · exact chainWalk (L:=(concreteArray b D).cellLine (phys i j)) (roots i) (cols (phys i j)).g
      (cols (phys i j)).v (nodes i).z s (cellG i j) (cellV i j) (cellUse i j (cellChain s))

theorem activePair (j k : Physical b) (e : (j.val,k.val) ∈ crossings (2^b) b D) :
    ∃ i x y : Idx b, j=phys i x ∧ k=phys i y := by
  obtain ⟨⟨i,x,y⟩,mem,eq⟩ := mem_image.mp e
  obtain ⟨mi,ma⟩ := mem_product.mp (mem_filter.mp mem).1
  obtain ⟨mx,my⟩ := mem_product.mp ma
  exact ⟨⟨i,mem_range.mp mi⟩,⟨x,mem_range.mp mx⟩,⟨y,mem_range.mp my⟩,
    Fin.ext (Prod.mk.inj eq).1.symm, Fin.ext (Prod.mk.inj eq).2.symm⟩

theorem actualLayout (b : ℕ) (D : Finset ℕ) : Layout (concreteArray b D) (actualGraph b D) := by
  constructor
  · intro i v hv
    exact ⟨.inl ⟨i,.inl rfl,hv⟩,.inl ⟨i,.inr rfl,hv⟩⟩
  · intro i j r
    exact .inr ⟨rt i r j,by simp [requests,rt]⟩
  · exact rowActual
  · intro i j r
    exact .inr ⟨rt i r j,by simp [requests,rt]⟩
  · exact cellActual
  · intro i j r
    exact .inr ⟨ct i j r,by simp [requests,ct]⟩
  · intro j k mem
    obtain ⟨i,x,y,rfl,rfl⟩ := activePair j k mem
    exact chainIncides (cellX b D) (cellJoint D) (fun t => (cols t).g) (fun t => (cols t).v)
      (fun t => cellTail D t false) (fun t => cellTail D t true) _ _
      (mem_filter.mpr ⟨mem_univ _,mem⟩) (cellG i x) (cellV i y)
  · intro i j mem
    exact chainIncides (rowX b D) (rowJoint D) (fun t => (nodes t).r) (fun t => (nodes t).l)
      (fun t => rowTail D t false) (fun t => rowTail D t true) _ _
      (mem_filter.mpr ⟨mem_univ _,mem⟩) (rowG i) (rowV j)

#print axioms actualLayout
end BitScale.Digits
