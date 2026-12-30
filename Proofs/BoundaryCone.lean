import Boundary
namespace Boundary
open KleinSwap BitScale Finset
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def Binary (a : Edge V → ℤ) := ∀ e, a e = 0 ∨ a e = 1

def Pres (G : V → V → Prop) (src : ℕ → V) (n : ℕ) (w : Edge V → R)
    (a : Edge V → ℤ) := ∀ k ≤ n, ∀ t p, Optimal G w (src k) t p → Optimal G a (src k) t p

def Generated (G : V → V → Prop) (src : ℕ → V) (n : ℕ) (w : Edge V → R) :=
  ∃ (I : Type) (_ : Fintype I) (a : I → Edge V → ℤ) (φ : V → R) (c : I → R),
    (∀ i, Binary (a i)) ∧ (∀ i, Pres G src n w (a i)) ∧ (∀ i, 0 ≤ c i) ∧
    ∀ u v, G u v → w (u,v) = φ v - φ u + ∑ i, c i * (a i (u,v) : R)

variable {G : V → V → Prop} {src : ℕ → V} {n : ℕ} {w : Edge V → R} {d : ℕ → V → R}

structure Profile (G : V → V → Prop) (src : ℕ → V) (n : ℕ) (w : Edge V → R)
    (d : ℕ → V → R) : Prop where
  adm : ∀ i ≤ n, Admissible G w (d i)
  tight : ∀ i ≤ n, ∀ v p, Optimal G w (src i) v p → Tight w (d i) p
  shape : ∀ u v, G u v → Valley (fun i => slack w d i (u,v)) n

theorem nnSlack (h : Profile G src n w d) {u v} (e : G u v) (i) (hi : i ≤ n) :
    0 ≤ slack w d i (u,v) := by
  simp only [slack,gradient]; linarith only [h.adm i hi u v e]

theorem keepByPotential (h : Profile G src n w d) (a : Edge V → ℤ)
    (keep : ∀ k ≤ n, ∃ g, Admissible G a g ∧ ∀ u v, G u v →
       slack w d k (u,v) = 0 → a (u,v) = g v - g u) :
    Pres G src n w a := by
  intro k hk v p win
  obtain ⟨g,valid,same⟩ := keep k hk
  have use : Tight a g p := by
    rintro ⟨x,y⟩ m
    have edge : G x y := by
      have aux {s t q} (walk : Walk G s t q) (mem : (x,y) ∈ q) : G x y := by
        induction walk with
        | nil => contradiction
        | step e _ ih =>
          rcases List.mem_cons.mp mem with h|h
          · cases h; exact e
          · exact ih h
      exact aux win.1 m
    have ok := h.tight k hk _ _ win (x,y) m
    have f := same x y edge (by simp only [slack,gradient]; dsimp only at ok; linarith)
    dsimp only
    omega
  exact (optimal_iff valid ⟨p,win.1,use⟩).mpr ⟨win.1,use⟩

theorem cutPres (h : Profile G src n w d) (i : Fin n) (t : R) :
    Pres G src n w (cut (step d i.val) t) := by
  apply keepByPotential h
  intro k hk
  refine ⟨if i.val < k then bit (step d i.val) t else fun _ => 0,?_,?_⟩
  · intro x y _
    simp only [cut,down,gradient]
    split <;> first | omega | (dsimp only; omega)
  · intro x y e eq
    exact cutTight (h.shape x y e) (nnSlack h e) i.isLt hk eq t

variable [Fintype V]
theorem residualPart (h : Profile G src n w d) :
    ∃ r : Edge V → R, (∀ e, 0 ≤ r e) ∧
      (∀ u v, G u v → ∀ k ≤ n, slack w d k (u,v) = 0 → r (u,v) = 0) ∧
      ∀ u v, G u v → slack w d 0 (u,v) = r (u,v) +
          ∑ i : Fin n, down (step d i.val) (u,v) := by
  classical
  have ex (e : Edge V) : ∃ k ≤ n, ∀ i ≤ n, slack w d k e ≤ slack w d i e := by
    obtain ⟨k,m,b⟩ := exists_min_image (range (n+1)) (fun i => slack w d i e)
      ⟨0,by simp⟩
    exact ⟨k,by simpa using m,fun i hi => b i (by simpa)⟩
  choose k bound best using ex
  let r := fun e => if G e.1 e.2 then slack w d (k e) e else 0
  have pos (e) : 0 ≤ r e := by
    unfold r
    split
    · rename_i v; exact nnSlack h v _ (bound e)
    · exact le_rfl
  refine ⟨r,pos,?_,?_⟩
  · intro u v e i hi eq
    apply le_antisymm _ (pos _)
    simpa [r,e] using (best (u,v) i hi).trans_eq eq
  · intro u v e
    have l := valleySum (h.shape u v e) (bound (u,v)) (best (u,v))
    rw [sum_range] at l
    simp only [r,e,↓reduceIte,down,gradientChange w]
    exact l

noncomputable def atom (r : Edge V → R) (e x : Edge V) : ℤ := by
  classical
  exact if x = e ∧ r e ≠ 0 then 1 else 0

theorem generate (h : Profile G src n w d) : Generated G src n w := by
  classical
  obtain ⟨r,pos,zero,rep⟩ := residualPart h
  let U := fun i : Fin n => univ.image (step d i.val)
  choose c nn eq using fun i : Fin n => layerDecompose (step d i.val)
  let J := Σ i : Fin n, ↥(U i)
  let A : J → Edge V → ℤ := fun j => cut (step d j.1.val) j.2.val
  let C : J → R := fun j => c j.1 j.2.val
  refine ⟨Edge V ⊕ J,inferInstance,Sum.elim (atom r) A,d 0,Sum.elim r C,?_,?_,?_,?_⟩
  · rintro (e|j) x
    · simp only [Sum.elim_inl,atom]; split <;> simp
    · exact cutBinary _ _ _
  · rintro (e|j)
    · apply keepByPotential h
      intro k hk
      refine ⟨fun _ => 0,?_,?_⟩
      · intro x y _
        simp only [Sum.elim_inl,atom]
        split <;> omega
      · intro x y he z
        have rz := zero x y he k hk z
        simp only [Sum.elim_inl,atom]
        split
        · rename_i u; exact (u.2 (u.1 ▸ rz)).elim
        · simp
    · exact cutPres h j.1 j.2.val
  · rintro (e|j)
    · exact pos _
    · exact nn _ _ j.2.property
  · intro x y edge
    have atoms : (∑ e, r e * (atom r e (x,y) : R)) = r (x,y) := by
      rw [sum_eq_single_of_mem (x,y) (mem_univ _)]
      · by_cases z : r (x,y) = 0 <;> simp [atom,z]
      · intro e _ ne; simp [atom,Ne.symm ne]
    have layers' : (∑ j : J, C j * (A j (x,y):R)) =
        ∑ i : Fin n, down (step d i.val) (x,y) := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro i _
      rw [eq i]
      exact Finset.sum_attach (U i) (fun a => c i a * (cut (step d i.val) a (x,y):R))
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,atoms,layers']
    have e := rep x y edge
    simp only [slack,gradient] at e
    linarith only [e]

#print axioms generate
end Boundary
