import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import MinorResult
namespace BitScale.Minor
open Real Finset Matrix
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
def feasible (A : I → J → ℝ) (b : I → ℝ) (x : J → ℝ) :=
  ∀ i, b i ≤ A i ⬝ᵥ x
def active (A : I → J → ℝ) (b : I → ℝ) (x : J → ℝ) :=
  {i | b i = A i ⬝ᵥ x}
def vertex (A : I → J → ℝ) (b : I → ℝ) (x : J → ℝ) :=
  feasible A b x ∧ ∀ y z, feasible A b y → feasible A b z → y+z=x+x → y=x
theorem full {A : I → J → ℝ} {b : I → ℝ} {x : J → ℝ} (h : vertex A b x)
    (v : J → ℝ) (van : ∀ i ∈ active A b x, A i ⬝ᵥ v=0) : v=0 := by
  classical
  let S := univ.filter fun i => b i < A i ⬝ᵥ x
  let r := fun i => (A i ⬝ᵥ x - b i)/(|A i ⬝ᵥ v|+1)
  have ex : ∃ t : ℝ, 0<t ∧ ∀ i ∈ S, t ≤ r i := by
    by_cases e : S.Nonempty
    · obtain ⟨i,mem,min⟩ := exists_min_image S r e
      exact ⟨r i,div_pos (sub_pos.mpr (mem_filter.mp mem).2) (by positivity),min⟩
    · exact ⟨1,one_pos,fun i hi => (e ⟨i,hi⟩).elim⟩
  obtain ⟨t,pos,le⟩ := ex
  have abs (i) : |t*(A i ⬝ᵥ v)| ≤ A i ⬝ᵥ x - b i := by
    rcases (h.1 i).eq_or_lt with e|e
    · rw [van i e,e];simp
    · have u := (le_div_iff₀ (by positivity : 0 < |A i ⬝ᵥ v|+1)).mp
        (le i (mem_filter.mpr ⟨mem_univ i,e⟩))
      rw [abs_mul,abs_of_pos pos]
      linarith only [u,pos]
  have h₁ : feasible A b (x+t • v) := by
    intro i
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    linarith only [(abs_le.mp (abs i)).1]
  have h₂ : feasible A b (x-t • v) := by
    intro i
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    linarith only [(abs_le.mp (abs i)).2]
  have g := h.2 _ _ h₁ h₂ (by funext j; simp only [Pi.add_apply,Pi.sub_apply];ring)
  funext j
  have e := congrFun g j
  simp [pos.ne'] at e
  exact e

theorem extendRows {A : I → J → ℝ} {b : I → ℝ} {x : J → ℝ} (h : vertex A b x)
    (S : Set I) (tight : S ⊆ active A b x) (ind : LinearIndepOn ℝ A S) :
    ∃ T : Set I, S ⊆ T ∧ T ⊆ active A b x ∧ LinearIndepOn ℝ A T ∧
      Nat.card T = Fintype.card J := by
  classical
  let T := ind.extend tight
  have li : LinearIndepOn ℝ A T := ind.linearIndepOn_extend tight
  let M : Matrix ↥T J ℝ := of fun i => A i.val
  have inj : Function.Injective M.mulVecLin := by
    intro y z eq
    apply sub_eq_zero.mp
    apply full h
    intro i hi
    have a : A i ∈ Submodule.span ℝ (A '' T) :=
      ind.image_subset_span_image_extend tight ⟨i,hi,rfl⟩
    refine Submodule.span_induction (p:=fun r _ => r ⬝ᵥ (y-z) = 0) ?_ (zero_dotProduct _)
      ?_ ?_ a
    · rintro _ ⟨k,m,rfl⟩
      rw [dotProduct_sub,sub_eq_zero]
      exact congrFun eq ⟨k,m⟩
    · intro a b _ _ ha hb;rw [add_dotProduct,ha,hb,zero_add]
    · intro r a _ ha;rw [smul_dotProduct,ha,smul_zero]
  have upper := li.linearIndependent.fintype_card_le_finrank
  have lower := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi] at upper lower
  refine ⟨T,ind.subset_extend tight,ind.extend_subset tight,li,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact le_antisymm upper lower

theorem minorLI {k : ℕ} (f : Fin k → I) (c : Fin k → J) (A : I → J → ℝ)
    (detNZ : (Matrix.of fun i j => (A (f i) (c j):ℂ)).det ≠ 0) :
    LinearIndepOn ℝ A (Set.range f) := by
  have li := Matrix.linearIndependent_rows_of_det_ne_zero detNZ
  have lin : LinearIndependent ℝ (fun i => A (f i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    have e : (x i : ℂ) = 0 := by
      apply Fintype.linearIndependent_iff.mp li (fun j => (x j:ℂ)) _ i
      funext j
      have g := congrFun hx (c j)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at g
      change (∑ k, ((x k:ℂ) • (fun j => (A (f k) (c j):ℂ)))) j = (0:ℂ)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact_mod_cast g
    exact Complex.ofReal_eq_zero.mp e
  have inj : Function.Injective f := fun i j e => lin.injective (by rw [e])
  let e := Equiv.ofInjective f inj
  have sub := lin.comp e.symm e.symm.injective
  have a : (fun i => A (f i)) ∘ e.symm = fun i : Set.range f => A i.val := by
    funext i
    exact congrArg A (congrArg Subtype.val (e.apply_symm_apply i))
  rw [a] at sub
  exact sub
#print axioms extendRows
#print axioms minorLI
end
end BitScale.Minor
