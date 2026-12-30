import DigitsRequest
namespace BitScale.Digits
open Finset KleinSwap Fraction
variable {b : ℕ} {D : Finset ℕ} {A : Array b D} {G : V b D → V b D → Prop}
variable {w : Edge (V b D) → ℤ}

def failed (A : Array b D) (G : V b D → V b D → Prop)
    (w : Edge (V b D) → ℤ) (lost : Finset (Tag b)) :=
  ∀ x, x ∉ lost → Optimal G w (source x) (terminal x) (requests A x)

theorem goodRow (h : Layout A G) (i : Idx b) {lost : Finset (Tag b)} (win : failed A G w lost)
    (allocation : copies (K b) owner lost i.val) :
    ∀ r, rowWon A G w i r := by
  intro r
  obtain ⟨j,good⟩ := allocation (rt i r) (fun u v e => (Prod.mk.inj (Prod.mk.inj e).2).1)
    (fun _ => rfl)
  exact peelRow h _ _ _ (win _ good)
theorem goodCell (h : Layout A G) (i j : Idx b) {lost : Finset (Tag b)} (win : failed A G w lost)
    (allocation : completeLabels owner col lost i.val j.val) :
    ∀ r, cellWon A G w i j r :=
  fun r => peelCell h i j r (win (ct i j r) (allocation (ct i j r) rfl rfl))

theorem rowResult (h : Layout A G) (i : Idx b) (a : ∀ r, rowWon A G w i r) :
    rowRequests G w (roots i) (nodes i) ∧
      nearSync G w (roots i) topRoots (nodes i) (ref 0) (ref 1) := by
  apply decodeRow (fun r => hitRow i r (a r))
  intro v hv
  obtain ⟨a,c⟩ := h.direct i v hv
  refine ⟨a,?_,c,?_⟩ <;> rcases hv with rfl|rfl <;> simp [roots,nodes,inner,priv]

theorem crossIn (i j k : Idx b) (e : link D j.val k.val) :
    ((phys i j).val,(phys i k).val) ∈ crossings (2^b) b D :=
  mem_image.mpr ⟨(i.val,j.val,k.val),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr i.isLt,
    mem_product.mpr ⟨mem_range.mpr j.isLt,mem_range.mpr k.isLt⟩⟩,e⟩,rfl⟩

def idAt (b i : ℕ) : Idx b := ⟨i%(K b),Nat.mod_lt _ (kp b)⟩
theorem idx (b i : ℕ) (hi : i < K b) : (idAt b i).val = i := Nat.mod_eq_of_lt hi

def Joins (G : V b D → V b D → Prop) (w : Edge (V b D) → ℤ) :=
  ∀ {g v z : V b D} {r : Roots (V b D)} {L R : Lines (V b D)}, Incides G L R g v →
    Optimal G w r.A L.gEnd ((r.A,g)::L.gLine) →
    Optimal G w r.B L.gEnd ((r.B,z)::(z,g)::L.gLine) →
    Optimal G w r.A R.vEnd ((r.A,v)::R.vLine) →
    Optimal G w r.C R.vEnd ((r.C,v)::R.vLine) → crossRequests G w r g v z

theorem nearReal (pr : Joins G w) (h : Layout A G) (loc : Survive.Local (K b) (link D))
    (lost : Finset (Tag b)) (win : failed A G w lost)
    (budget : 76*48^2*lost.card ≤ Fintype.card (Tag b))
    (bits : ℕ) (fit : Fits G w bits) :
    let t := (K b+1)/2
    t*(t-1) < bits := by
  have takeRow (i : ℕ) (hi : i < K b) (copy : copies (K b) owner lost i) :=
    goodRow h (idAt b i) win (by rw [idx b i hi];exact copy)
  have takeCell (i j : ℕ) (hi : i < K b) (hj : j < K b)
      (ok : completeLabels owner col lost i j) :=
    goodCell h (idAt b i) (idAt b j) win (by rw [idx b i hi,idx b j hj];exact ok)
  refine nearPeak (K b) (kp b) loc loc owner col (fun i => i.1.isLt)
    (tagCount _).le lost budget
    (fun i => roots (D:=D) (idAt b i)) (fun i => nodes (idAt b i))
    (fun i j => cols (phys (idAt b i) (idAt b j))) ?_ ?_ ?_ ?_ bits fit
  · intro i hi copy
    exact (rowResult h _ (takeRow i hi copy)).1
  · intro i hi _ j hj ok
    exact decodeCell (fun r => hitCell _ _ r (takeCell i j hi hj ok r))
  · intro i hi _ j l hj hl y z edge
    have q := takeCell i j hi hj y
    have r := takeCell i l hi hl z
    have link' : link D (idAt b j).val (idAt b l).val := by rw [idx _ _ hj,idx _ _ hl]; exact edge
    have meet := h.innerLines _ _ (crossIn (idAt b i) _ _ link')
    exact pr meet (q (cellChain 0)) (q (cellChain 1)) (r (cellChain 2)) (r (cellChain 3))
  · intro i j hi hj y z edge
    have q := takeRow i hi y
    have r := takeRow j hj z
    have meet := h.outerLines (idAt b i) (idAt b j) (by rw [idx _ _ hi,idx _ _ hj];exact edge)
    refine ⟨topRoots,ref 0,ref 1,(rowResult h _ q).2,(rowResult h _ r).2,?_⟩
    exact pr meet (q (rowChain 0)) (q (rowChain 1)) (r (rowChain 2)) (r (rowChain 3))

#print axioms nearReal
end BitScale.Digits
