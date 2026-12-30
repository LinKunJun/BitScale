import StripTwin

namespace BitScale.Strip
open KleinSwap Minor BitScale Finset
variable {q : ℕ}

theorem twinPeak (π : Equiv.Perm (Fin q)) {x y : Twin q} (e : twinG q x y) :
    1 ≤ twinW π (x,y) ∧ twinW π (x,y) ≤ (q:ℤ)+1 := by
  change 1 ≤ price π (raw (base x),raw (base y)) ∧ price π (raw (base x),raw (base y)) ≤ _
  have r := stepOrd e.1
  have h := base_le y
  simp only [price,raw]
  by_cases ne : (base y).2.val = (base x).2.val
  · simp [ne]
  · simp only [ne,↓reduceIte]
    have a : (base x).1.val/2 < q := by omega
    unfold charge
    rw [dite_eq_left a]
    have := (π ⟨(base x).1.val/2,a⟩).isLt
    omega

theorem twinMarkValid (p : Grid q) : twinG q (internalEdge p).1 (internalEdge p).2 := by
  have h := markValid p
  have a := basePaint true (mark p).1 (by simp [mark];omega)
  have b := basePaint true (mark p).2 (by simp [mark];omega)
  exact ⟨by simp only [internalEdge,paintEdge,a,b];exact h,true,
     by simp only [mono,internalEdge,paintEdge,a],by simp only [mono,internalEdge,paintEdge,b]⟩

def tightMinor (π : Equiv.Perm (Fin q)) (k : ℕ) (E : ℝ) :=
  ∃ (n : ℕ) (src : Fin n → Twin q) (endArc col : Fin n → Edge (Twin q))
    (a b : Fin n → Route (Twin q)),
    k ≤ n ∧ Function.Injective (fun j => (src j,endArc j)) ∧
    Function.Injective col ∧ (∀ j, twinG q (col j).1 (col j).2) ∧
    (∀ i, twinG q (endArc i).1 (endArc i).2 ∧
      Unique (twinG q) (twinW π) (src i) (endArc i).1 (a i) ∧
      Optimal (twinG q) (twinW π) (src i) (endArc i).2 (b i) ∧
      cost (twinW π) (a i) + twinW π (endArc i) = cost (twinW π) (b i) ∧
      ∀ l, Optimal (twinG q) (twinW π) (src i) (endArc i).2 l →
        b i ≠ l → cost secondEntry (b i) < cost secondEntry l) ∧
    E ≤ ‖(Matrix.of (fun i j => ((a i).count (col j):ℂ) +
      (if endArc i = col j then 1 else 0) - ((b i).count (col j):ℂ))).det‖

theorem twinTransfer (π : Equiv.Perm (Fin q)) {k : ℕ} {E : ℝ}
    (existsMinor : ∃ s : Finset (Grid q), ∃ t : Finset (Square q),
      s.card=t.card ∧ k ≤ s.card ∧ E ≤ ‖minor (Minor.A π) s t‖) :
    tightMinor π k E := by
  obtain ⟨s,t,eq,large,bd⟩ := existsMinor
  unfold minor at bd
  rw [dite_eq_left eq] at bd
  let m := enum s eq
  let c : Fin t.card → Square q := enum t rfl
  let A := (Minor.A π).submatrix m c
  have good : E ≤ ‖A.det‖ := bd
  refine ⟨t.card,fun i => twinRoot (c i),fun i => last (c i),fun j => internalEdge (m j),
    fun i => prefixPath π (c i),fun i => firstPath π (c i),
    large.trans_eq eq,twinIndices.comp (enum_injective t rfl),markTwinInj.comp (enum_injective s eq),
    fun _ => twinMarkValid _,fun i => ⟨twinMarkValid _,prefixUnique π _,firstOptimal π _,
      tight π _,(selectFirst π _).2⟩,?_⟩
  let B := Matrix.of (fun i j => ((prefixPath π (c i)).count (internalEdge (m j)):ℂ) +
    (if last (c i) = internalEdge (m j) then 1 else 0) -
    ((firstPath π (c i)).count (internalEdge (m j)):ℂ))
  have h : B = A.transpose := by
    ext i j
    exact twinRecovery π _ _
  change E ≤ ‖B.det‖
  rw [h,Matrix.det_transpose]
  exact good
#print axioms twinTransfer
#print axioms twinPeak
end BitScale.Strip
