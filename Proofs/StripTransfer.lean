import StripGeometry
import MinorCore
namespace BitScale.Strip
open KleinSwap Finset Minor
noncomputable section
variable {q : ℕ}

def rowMinor (π : Equiv.Perm (Fin q)) (k : ℕ) (E : ℝ) :=
  ∃ (n : ℕ) (src : Fin n → Vertex q) (endArc col : Fin n → Edge (Vertex q))
    (a b : Fin n → Route (Vertex q)),
    k ≤ n ∧ Function.Injective (fun j => (src j,endArc j)) ∧
    Function.Injective col ∧ (∀ j, graph q (col j).1 (col j).2) ∧
    (∀ i, graph q (endArc i).1 (endArc i).2 ∧
      Unique (graph q) (weight π) (src i) (endArc i).1 (a i) ∧
      Unique (graph q) (weight π) (src i) (endArc i).2 (b i)) ∧
    E ≤ ‖(Matrix.of (fun i j => ((a i).count (col j):ℂ) +
      (if endArc i = col j then 1 else 0) - ((b i).count (col j):ℂ))).det‖

theorem markValid (p : Grid q) : graph q (mark p).1 (mark p).2 := by
  unfold graph G; dsimp only [mark,raw]
  exact ⟨by omega,rfl,p.2.isLt,p.2.isLt,.inl rfl⟩

theorem rowFormula (π : Equiv.Perm (Fin q)) (c : Square q)
    (d : 0 < c.1.val) (p : Grid q) :
    recovery p (path π (pred c) (2*q+1)) (diag c)
      (path π c (2*q+2)) = Minor.R π p c := by
  have a : ((path π (pred c) (2*q+1)).count (mark p):ℂ) = Minor.A π p (pred c) :=
    pathEntry π (pred c) p false
  have b : ((path π c (2*q+2)).count (mark p):ℂ) = Minor.A π p c := pathEntry π c p true
  unfold recovery
  rw [a,b,ite_eq_right (diagOther c p),add_zero]
  simp [Minor.R,pred,d]

theorem transferMinor (π : Equiv.Perm (Fin q)) {k : ℕ} {E : ℝ}
    (ep : 0 < E)
    (existsMinor : ∃ s : Finset (Grid q), ∃ t : Finset (Square q),
      s.card=t.card ∧ k ≤ s.card ∧ E ≤ ‖minor (Minor.R π) s t‖) :
    rowMinor π k E := by
  obtain ⟨s,t,eq,large,bd⟩ := existsMinor
  unfold minor at bd
  rw [dite_eq_left eq] at bd
  let m := enum s eq
  let c : Fin t.card → Square q := enum t rfl
  let A := (Minor.R π).submatrix m c
  have good : E ≤ ‖A.det‖ := bd
  have pos (i : Fin t.card) : 0 < (c i).1.val := by
    by_contra zero
    have h : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero i (by
      intro j
      change Minor.R π (m j) (c i) = 0
      simp [Minor.R,zero])
    rw [h,norm_zero] at good
    linarith
  refine ⟨t.card,fun i => start (c i),fun i => diag (c i),fun j => mark (m j),
    fun i => path π (pred (c i)) (2*q+1),fun i => path π (c i) (2*q+2),
    large.trans_eq eq, rowInjective.comp (enum_injective t rfl),
    markInjective.comp (enum_injective s eq),fun j => markValid _,fun i =>
      ⟨diagValid _ (pos i),pathUnique π (pred (c i)) false,pathUnique π (c i) true⟩,?_⟩
  let B := Matrix.of (fun i j => recovery (m j) (path π (pred (c i)) (2*q+1)) (diag (c i))
    (path π (c i) (2*q+2)))
  have h : B = A.transpose := by
    ext i j
    exact rowFormula π _ (pos i) _
  change E ≤ ‖B.det‖
  rw [h,Matrix.det_transpose];exact good

#print axioms transferMinor
end
end BitScale.Strip
