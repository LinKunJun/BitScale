import OccSplit
import BlockTriMinor
namespace BitScale.Occ
open Finset Matrix Minor Rotation
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
def liftRow (u : Finset X) (x : X) : Option ↥u → X
| none => x
| some e => e.val

omit [Fintype X] in
theorem rowMem (u : Finset X) (x : X) (j : Option ↥u) : liftRow u x j ∈ u ∪ {x} := by
  cases j with
  | none => simp [liftRow]
  | some e => exact mem_union.mpr (.inl e.property)

omit [Fintype X] in
def rowChoice (u : Finset X) (x : X) (hx : x ∉ u) : Option ↥u ≃ ↥(u ∪ {x}) :=
  Equiv.ofBijective (fun j => ⟨liftRow u x j,rowMem u x j⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro i j h
      have e : liftRow u x i = liftRow u x j := congrArg Subtype.val h
      cases i with
      | none =>
        cases j with
        | none => rfl
        | some a => change x = a.val at e; exact (hx (e.symm ▸ a.property)).elim
      | some a =>
        cases j with
        | none => change a.val = x at e; exact (hx (e ▸ a.property)).elim
        | some b => exact congrArg some (Subtype.ext e)
    · rw [Fintype.card_option,Fintype.card_coe,Fintype.card_coe];simp [hx])

omit [Fintype X] in
def cofactor (W : Matrix X X ℂ) (u t : Finset X) (size : u.card + 1 = t.card) :
    (X → ℂ) →ₗ[ℂ] ℂ :=
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Option ↥u) = t.card by simp [size])
  let col := enum t rfl ∘ e
  let M : Matrix (Option ↥u) (Option ↥u) ℂ :=
    Matrix.of fun i j => Option.elim i 0 fun k => W k.val (col j)
  { toFun := fun f => (M.updateRow none (f ∘ col)).det
    map_add' := by intro f g; exact det_updateRow_add M none (f ∘ col) (g ∘ col)
    map_smul' := by intro c f; exact det_updateRow_smul M none c (f ∘ col) }

theorem detLinear (W Y : Matrix X X ℂ) (u t : Finset X) (size : u.card+1=t.card)
    (fixed : ∀ i ∈ u, Y i = W i) (x : X) (hx : x ∉ u) :
    ‖minor Y (u ∪ {x}) t‖ = ‖cofactor W u t size (Y x)‖ := by
  have sz : (u ∪ {x}).card = t.card := by simp [hx,size]
  let E := Fintype.equivFinOfCardEq (show Fintype.card ↥(u ∪ {x}) = t.card by rw [Fintype.card_coe,sz])
  let e := (rowChoice u x hx).trans E
  let f := Fintype.equivFinOfCardEq (show Fintype.card (Option ↥u) = t.card by simp [size])
  have map : enum (u ∪ {x}) sz ∘ e = liftRow u x := by
    funext j
    exact congrArg Subtype.val (E.symm_apply_apply (rowChoice u x hx j))
  rw [minor,dite_eq_left sz,←norm_reindex e.symm f.symm,Equiv.symm_symm,Equiv.symm_symm,
    submatrix_submatrix,map]
  unfold cofactor
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  congr 2
  ext i j
  cases i with
  | none => simp [liftRow,f]
  | some i => simp [liftRow,f,fixed _ i.property]

omit [Fintype X] in
theorem zeroBlock (W Y : Matrix X X ℂ) (S u t : Finset X)
    (dis : Disjoint u S) (outside : ∀ x ∉ S, W x = Y x) :
    block W S u t 0 = block Y S u t 0 := by
  simp only [block,powersetCard_zero,sum_singleton,union_empty]
  unfold minor
  split
  · rename_i e
    have eq : W.submatrix (enum u e) (enum t rfl) = Y.submatrix (enum u e) (enum t rfl) := by
      ext i j
      have m : enum u e i ∈ u := ((Fintype.equivFinOfCardEq
        (show Fintype.card ↥u = t.card by simp [e])).symm i).property
      simp only [submatrix_apply,outside _ (disjoint_left.mp dis m)]
    rw [eq]
  · rfl

theorem oneBlock (W Y : Matrix X X ℂ) (S u t : Finset X) (size : u.card+1=t.card)
    (dis : Disjoint u S) (outside : ∀ x ∉ S, W x = Y x) :
    block Y S u t 1 = ∑ i ∈ S, ‖cofactor W u t size (Y i)‖^2 := by
  rw [block,powersetCard_one,sum_map]
  refine sum_congr rfl (fun i hi => ?_)
  exact congrArg (fun y : ℝ => y^2) (detLinear W Y u t size
    (fun i m => (outside i (disjoint_left.mp dis m)).symm) i (disjoint_left.mp dis.symm hi))

theorem singlePattern (W : Matrix X X ℂ) (Y : Bits → Matrix X X ℂ)
    (S u t : Finset X) (size : u.card+1=t.card)
    (dis : Disjoint u S) (outside : ∀ v, ∀ x ∉ S, W x = Y v x)
    (n : ℕ) (b : ℝ)
    (rotation : ∀ f : (X → ℂ) →ₗ[ℂ] ℂ,
      Pattern n 1 b (∑ i ∈ S, ‖f (W i)‖^2) (fun v => ∑ i ∈ S, ‖f (Y v i)‖^2)) :
    Pattern n 1 b (block W S u t 1) (fun v => block (Y v) S u t 1) := by
  rw [oneBlock W W S u t size dis (fun _ _ => rfl)]
  simp only [fun v => oneBlock W (Y v) S u t size dis (outside v)]
  exact rotation _
#print axioms singlePattern
end
end BitScale.Occ
