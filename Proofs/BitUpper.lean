import Review
import AnalysisBounds

namespace BitScale
open KleinSwap
variable {n p : ℕ}

theorem compressedTable (d : Fin p → Fin n → ℝ) :
    ∃ D : Fin p → Fin n → ℤ, (∀ i x, |D i x| ≤ 5^(p*n)) ∧
      ∀ i j u v a b, (d i v - d i u ≤ d j b - d j a ↔ D i v - D i u ≤ D j b - D j a) := by
  let e : Fin p × Fin n ≃ Fin (p*n) := finProdFinEquiv
  let x : Point (p*n) := fun k => d (e.symm k).1 (e.symm k).2
  obtain ⟨z,hz,cmp⟩ := orderCompression x
  refine ⟨fun i v => z (e (i,v)),fun i v => hz _,?_⟩
  intro i j u v a b
  simpa only [x,Equiv.symm_apply_apply] using
    cmp (e (i,v)) (e (i,u)) (e (j,b)) (e (j,a))

theorem arcPrice (d : Fin p → Fin n → ℝ) (D : Fin p → Fin n → ℤ)
    (size : ∀ i x, |D i x| ≤ 5^(p*n))
    (cmp : ∀ i j u v a b, (d i v - d i u ≤ d j b - d j a ↔ D i v - D i u ≤ D j b - D j a))
    (u v : Fin n) (w : ℝ) (pos : 0 < w) (adm : ∀ i, d i v ≤ d i u + w) :
    ∃ W : ℤ, 1 ≤ W ∧ W ≤ 2*5^(p*n)+1 ∧
      ∀ i, D i v ≤ D i u + W ∧ (d i v = d i u + w ↔ D i v = D i u + W) := by
  by_cases used : ∃ i, d i v = d i u + w
  · obtain ⟨k,hk⟩ := used
    have up : 0 < D k v - D k u := by
      have h := (cmp k k u v u u).not.mp (by linarith)
      omega
    have lo := (abs_le.mp (size k u)).1
    have hi := (abs_le.mp (size k v)).2
    refine ⟨D k v - D k u,by omega,by omega,fun i => ?_⟩
    have le := (cmp i k u v u v).mp (by linarith [adm i])
    refine ⟨by omega,?_⟩
    constructor
    · intro h
      have ge := (cmp k i u v u v).mp (by linarith)
      omega
    · intro h
      have ge := (cmp k i u v u v).mpr (by omega)
      linarith [adm i]
  · refine ⟨2*5^(p*n)+1,by have h : 0 ≤ (5:ℤ)^(p*n) := by positivity
                           omega,le_rfl,fun i => ?_⟩
    have lo := (abs_le.mp (size i u)).1
    have hi := (abs_le.mp (size i v)).2
    exact ⟨by omega,iff_of_false (fun h => used ⟨i,h⟩) (by omega)⟩

theorem width (k : ℕ) : 2*(5:ℤ)^k+1 < 2^(3*k+2) := by
  have h : (5:ℤ)^k ≤ (2^3)^k := pow_le_pow_left₀ (by decide) (by decide) _
  have t : (1:ℤ) ≤ (2^3)^k := one_le_pow₀ (by decide)
  rw [pow_add,pow_mul]
  linarith

/-- An arbitrary list of p roots, repetitions allowed. The construction preserves
all shortest walks, including ties, and consequently all weak or strict requests. -/
theorem generalRootUpper (G : Fin n → Fin n → Prop) (w : Edge (Fin n) → ℝ)
    (root : Fin p → Fin n) (pos : ∀ u v, G u v → 0 < w (u,v)) :
    ∃ W, Fits G W (3*(p*n)+2) ∧
      ∀ i strict t path,
        Meets strict G w (root i) t path ↔ Meets strict G W (root i) t path := by
  classical
  have potentials := fun i => distancePotential (List.finRange n) List.mem_finRange pos (root i)
  choose d ad attain using potentials
  obtain ⟨D,size,cmp⟩ := compressedTable d
  have edge (u v : Fin n) :
      ∃ W : ℤ, G u v → 1 ≤ W ∧ W ≤ 2*5^(p*n)+1 ∧
        ∀ i, D i v ≤ D i u + W ∧ (d i v = d i u + w (u,v) ↔ D i v = D i u + W) := by
    by_cases e : G u v
    · obtain ⟨z,h⟩ := arcPrice d D size cmp u v _ (pos u v e) (fun i => ad i u v e)
      exact ⟨z,fun _ => h⟩
    · exact ⟨1,fun h => (e h).elim⟩
  choose price ok using edge
  let W : Edge (Fin n) → ℤ := fun e => price e.1 e.2
  refine ⟨W,?_,?_⟩
  · intro u v e
    exact ⟨(ok u v e).1,lt_of_le_of_lt (ok u v e).2.1 (width _)⟩
  · intro i strict t path
    have keep (q : Route (Fin n)) : Optimal G w (root i) t q ↔ Optimal G W (root i) t q := by
      by_cases h : Walk G (root i) t q
      · exact profile (ad i) (d' := D i) (fun u v e => ((ok u v e).2.2 i).1)
          (attain i t q h) (fun u v e => ((ok u v e).2.2 i).2)
      · simp [Optimal,h]
    cases strict <;> simp only [Meets,Bool.false_eq_true,↓reduceIte,uniqueByOpt,keep]

theorem allPairsUpper (G : Fin n → Fin n → Prop) (w : Edge (Fin n) → ℝ)
    (pos : ∀ u v, G u v → 0 < w (u,v)) :
    ∃ W, Fits G W (3*(n*n)+2) ∧
      ∀ s t q, Optimal G w s t q ↔ Optimal G W s t q := by
  obtain ⟨W,hw,h⟩ := generalRootUpper G w id pos
  exact ⟨W,hw,fun s t q => h s false t q⟩
#print axioms generalRootUpper
#print axioms allPairsUpper
end BitScale
