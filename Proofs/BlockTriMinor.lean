import BlockTriMass

namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {b p k : ℕ}

theorem detLower (A : Matrix (Blocks b k) (Blocks b k) ℂ)
    (low : ∀ u v : Blocks b k, u.2 < v.2 → A u v = 0) :
    A.det = ∏ j : Fin b, (Matrix.of fun r c : Fin k => A (r,j) (c,j)).det := by
  let M := fun j : Fin b => Matrix.of fun r c : Fin k => A (r,j) (c,j)
  change A.det = ∏ j, (M j).det
  rw [←det_blockDiagonal,det_apply',det_apply']
  apply sum_congr rfl
  intro σ _
  congr 1
  by_cases e : ∃ x, (σ x).2 < x.2
  · obtain ⟨x,h⟩ := e
    rw [prod_eq_zero (f:=fun i => A (σ i) i) (mem_univ x) (low _ _ h)]
    symm
    exact prod_eq_zero (mem_univ x) (by rw [blockDiagonal_apply,ite_eq_right h.ne])
  · push Not at e
    have same (x) : (σ x).2 = x.2 := by
      by_contra ne
      have lt := sum_lt_sum (s:=univ) (f:=fun y => y.2.val) (g:=fun y => (σ y).2.val)
        (fun y _ => e y) ⟨x,mem_univ _,lt_of_le_of_ne (e x) (fun h => ne (Fin.ext h.symm))⟩
      exact (ne_of_lt lt) (Equiv.sum_comp σ (fun y => y.2.val)).symm
    apply prod_congr rfl
    intro i _
    rw [blockDiagonal_apply,ite_eq_left (same i)]
    change A (σ i) i = A ((σ i).1,(σ i).2) (i.1,(σ i).2)
    have e' : (i.1,(σ i).2) = i := Prod.ext rfl (same i)
    rw [e']

variable {J I : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
theorem norm_reindex (e f : I ≃ J) (A : Matrix I I ℂ) :
    ‖(A.submatrix e.symm f.symm).det‖ = ‖A.det‖ := by
  rw [←reindex_apply,det_reindex]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (f.trans e.symm)) with h|h <;> simp [h]

def select (s : Fin b → Selection p k) (x : Blocks b k) : Blocks b p :=
  (enum (s x.2).val (s x.2).property x.1,x.2)

theorem sel_mem (s : Fin b → Selection p k) (x : Blocks b k) :
    select s x ∈ assemble s := by
  exact mem_filter.mpr ⟨mem_univ _,((Fintype.equivFinOfCardEq
    (show Fintype.card ↥(s x.2).val = k by simp [(s x.2).property])).symm x.1).property⟩

theorem sel_inj (s : Fin b → Selection p k) : Function.Injective (select s) := by
  rintro ⟨i,j⟩ ⟨x,y⟩ eq
  have t : j = y := (Prod.mk.inj eq).2
  subst y
  exact Prod.ext (enum_injective _ (s j).property (Prod.mk.inj eq).1) rfl

theorem sel_onto (s : Fin b → Selection p k) (u : Blocks b p) (h : u ∈ assemble s) :
    ∃ x, select s x = u := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥(s u.2).val = k by simp [(s u.2).property])
  let v : ↥(s u.2).val := ⟨u.1,(mem_filter.mp h).2⟩
  exact ⟨(e v,u.2),Prod.ext (congrArg Subtype.val (e.symm_apply_apply v)) rfl⟩

theorem assembleSize (s : Fin b → Selection p k) : (assemble s).card = k*b := by
  have eq : univ.image (select s) = assemble s := by
    ext i
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact sel_mem s x
    · intro h
      obtain ⟨x,rfl⟩ := sel_onto s i h
      exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  rw [←eq,card_image_of_injective _ (sel_inj s),card_univ]
  simp [Blocks]

theorem assemble_inj : Function.Injective (assemble (b:=b) (p:=p) (k:=k)) := by
  intro x y h
  funext j
  apply Subtype.ext
  ext i
  simpa only [assemble,mem_filter,mem_univ,true_and] using
    (show (i,j) ∈ assemble x ↔ (i,j) ∈ assemble y by rw [h])

theorem selectMinor (A : Matrix (Blocks b p) (Blocks b p) ℂ)
    (r s : Fin b → Selection p k) :
    ‖minor A (assemble r) (assemble s)‖ = ‖(A.submatrix (select r) (select s)).det‖ := by
  have eq : (assemble r).card = (assemble s).card := (assembleSize r).trans (assembleSize s).symm
  let e (u : Fin b → Selection p k) (h : (assemble u).card = (assemble s).card) :=
    Equiv.ofBijective (fun i : Blocks b k =>
      (Fintype.equivFinOfCardEq (show Fintype.card ↥(assemble u) = (assemble s).card by simp [h]))
        ⟨select u i,sel_mem u i⟩) (by
          apply (Fintype.bijective_iff_injective_and_card _).mpr
          constructor
          · intro x y g
            exact sel_inj u (congrArg Subtype.val
              ((Fintype.equivFinOfCardEq (show Fintype.card ↥(assemble u) = (assemble s).card by simp [h])).injective g))
          · simp [Blocks,assembleSize])
  have aux (u : Fin b → Selection p k) (h : (assemble u).card = (assemble s).card) :
      enum (assemble u) h ∘ e u h = select u := by
    funext x
    let f := Fintype.equivFinOfCardEq (show Fintype.card ↥(assemble u) = (assemble s).card by simp [h])
    exact congrArg Subtype.val (f.symm_apply_apply ⟨select u x,sel_mem u x⟩)
  rw [minor,dite_eq_left eq,←norm_reindex (e r eq).symm (e s rfl).symm,
    Equiv.symm_symm,Equiv.symm_symm,submatrix_submatrix,aux,aux]

#print axioms detLower
#print axioms selectMinor
end
end BitScale.Minor

namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {b p k : ℕ}

theorem childWeight (M : Matrix (Fin p) (Fin p) ℂ)
    (r c : Selection p k) (v : Fin p → ℂ) (l : Fin p → ℝ)
    (sc : ∀ i, ‖v i‖^2 = l i) (pos : ∀ i, 0 < l i) :
    ‖(Matrix.of fun x y : Fin k =>
      v (enum r.val r.property x) * M (enum r.val r.property x) (enum c.val c.property y)).det‖^2 =
      ‖minor M r.val c.val‖^2 * exp (∑ i ∈ r.val, log (l i)) := by
  let R := enum r.val r.property
  let C := enum c.val c.property
  have eq : ‖minor M r.val c.val‖ = ‖(M.submatrix R C).det‖ := by
    obtain ⟨t,e⟩ := c
    subst k
    rw [minor,dite_eq_left r.property]
  have prod : ∏ i, l (R i) = ∏ i ∈ r.val, l i := by
    let f := Fintype.equivFinOfCardEq (show Fintype.card ↥r.val = k by simp [r.property])
    have h := Equiv.prod_comp f.symm (fun x => l x.val)
    exact h.trans (Finset.prod_attach _ l)
  rw [eq]
  change ‖(Matrix.of fun i j : Fin k => (v ∘ R) i * M.submatrix R C i j).det‖^2 = _
  rw [det_mul_column,norm_mul,mul_pow,norm_prod,← Finset.prod_pow,Real.exp_sum]
  simp only [Function.comp_apply,sc,fun i => Real.exp_log (pos i)]
  rw [prod,mul_comm]

theorem selectedWeight (W : Matrix (Blocks b p) (Blocks b p) ℂ)
    (M : Family b p) (l : Blocks b p → ℝ) (a : Blocks b p → ℂ)
    (low : ∀ u v : Blocks b p, u.2 < v.2 → W u v = 0)
    (diag : ∀ i j y, W (i,j) (y,j) = a (i,j) * M j i y)
    (sc : ∀ i, ‖a i‖^2 = l i) (pos : ∀ i, 0 < l i)
    (t : Table b p k) :
    ‖minor W (rows t) (cols t)‖^2 = selectionMass M t * exp (gain l t) := by
  unfold rows cols
  rw [selectMinor,detLower (W.submatrix (select (fun j => (t j).1)) (select (fun j => (t j).2))) (fun u v h => low _ _ h),norm_prod,← Finset.prod_pow]
  rw [selectionMass,gain,Real.exp_sum,←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  simp only [submatrix_apply,select,diag]
  exact childWeight (M j) (t j).1 (t j).2 (fun i => a (i,j)) (fun i => l (i,j))
    (fun i => sc _) (fun i => pos _)

theorem recoverSelection :
    Function.Injective (fun t : Table b p k => (rows t,cols t)) := by
  intro t t' e
  have h := Prod.mk.inj e
  have x := assemble_inj h.1
  have y := assemble_inj h.2
  funext j
  exact Prod.ext (congrFun x j) (congrFun y j)

theorem occupied_lower {I : Type} [DecidableEq I]
    (W : Matrix (Blocks b p) (Blocks b p) ℂ)
    (M : Family b p) (l : Blocks b p → ℝ) (a : Blocks b p → ℂ)
    (low : ∀ u v : Blocks b p, u.2 < v.2 → W u v = 0)
    (diag : ∀ i j y, W (i,j) (y,j) = a (i,j) * M j i y)
    (sc : ∀ i, ‖a i‖^2 = l i) (pos : ∀ i, 0 < l i)
    (occ : Finset (Blocks b p) → I) (k : ℕ) (x : I) :
    (∑ t : Table b p k with occ (rows t) = x,
      selectionMass M t * Real.exp (gain l t)) ≤ occupied W occ (k*b) x := by
  let T := univ.filter (fun t : Table b p k => occ (rows t) = x)
  let f := fun t : Table b p k => (rows t,cols t)
  let m := fun s : Finset (Blocks b p) × Finset (Blocks b p) =>
    if occ s.1 = x ∧ s.2.card = k*b then ‖minor W s.1 s.2‖^2 else 0
  have eq : (∑ t ∈ T, selectionMass M t * Real.exp (gain l t)) = ∑ s ∈ T.image f, m s := by
    rw [sum_image recoverSelection.injOn]
    apply sum_congr rfl
    intro t ht
    have sz : (cols t).card = k*b := assembleSize _
    have oc := (mem_filter.mp ht).2
    simp only [m,oc,sz,↓reduceIte,and_self]
    exact (selectedWeight W M l a low diag sc pos t).symm
  rw [eq]
  have le := sum_le_sum_of_subset_of_nonneg (f:=m) (subset_univ (T.image f))
    (fun i _ _ => by unfold m; split <;> positivity)
  exact le.trans_eq (Fintype.sum_prod_type m)

#print axioms selectedWeight
#print axioms occupied_lower
end
end BitScale.Minor
