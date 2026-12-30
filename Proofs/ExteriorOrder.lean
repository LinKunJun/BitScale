import ExteriorForm
namespace BitScale.Occ
open Finset Matrix Minor
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S u t : Finset X} {a : ℕ}

theorem blockTuples (W Y : Matrix X X ℂ) (size : u.card+a=t.card) (dis : Disjoint u S)
    (fixed : ∀ i ∈ u, W i = Y i) :
    (∑ x : Fin a → ↥S, ‖(dataM W size (fun i => Y (x i))).det‖^2) =
      (Fintype.card (Equiv.Perm (Fin a)):ℝ) * block Y S u t a := by
  classical
  let T := univ.filter (fun x : Fin a → ↥S => Function.Injective x)
  let f := fun x : Fin a → ↥S => ‖(dataM W size (fun i => Y (x i))).det‖^2
  have nz (x : Fin a → ↥S) (_ : x ∈ univ) (h : f x ≠ 0) : Function.Injective x := by
    by_contra e
    obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp e
    have zero : (dataM W size (fun i => Y (x i))).det = 0 := by
      apply det_zero_of_row_eq (i := .inr i) (j := .inr j) (fun g => ne (Sum.inr.inj g))
      funext y
      change Y (x i) _ = Y (x j) _
      rw [eq]
    exact h (by simp [f,zero])
  have map : ∀ x ∈ T, imageOf x ∈ S.powersetCard a :=
    fun x m => imageSpec x (mem_filter.mp m).2
  change ∑ x, f x = _
  rw [←sum_filter_of_ne nz,←sum_fiberwise_of_maps_to map f,block,mul_sum]
  apply sum_congr rfl
  intro v hv
  have e (x : Fin a → ↥S) (m : x ∈ T.filter (fun x => imageOf x = v)) :
      f x = ‖minor Y (u ∪ v) t‖^2 := by
    obtain ⟨mx,ex⟩ := mem_filter.mp m
    unfold f
    rw [detTuple W Y size dis fixed x (mem_filter.mp mx).2,ex]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  unfold T
  rw [imageCount v hv]

theorem compoundBound (W Y : Matrix X X ℂ) (S u t : Finset X) (a : ℕ) (C : ℝ)
    (pos : 0 ≤ C) (size : u.card+a=t.card) (dis : Disjoint u S)
    (outside : ∀ x, x ∉ S → W x = Y x)
    (bound : ∀ f : (X → ℂ) →ₗ[ℂ] ℂ,
      ∑ i ∈ S, ‖f (W i)‖^2 ≤ C * ∑ i ∈ S, ‖f (Y i)‖^2) :
    block W S u t a ≤ C^a * block Y S u t a := by
  have z := tensor W Y S C pos bound (fun rows => (dataM W size rows).det) (detExteriorLinear W size)
  have fixed : ∀ i ∈ u, W i = Y i :=
    fun i hi => outside i (fun h => disjoint_left.mp dis hi h)
  rw [blockTuples W W size dis (fun _ _ => rfl),blockTuples W Y size dis fixed,Fintype.card_fin,
    mul_left_comm (C^a)] at z
  exact le_of_mul_le_mul_left z (Nat.cast_pos.mpr Fintype.card_pos)
#print axioms compoundBound
end
end BitScale.Occ
