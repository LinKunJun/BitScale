import OuterEquality
import ProjectedBundle
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale.Projected.Prices Base Channel Sampling Fraction
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)
theorem allRowsWin (top : ∀ a j, 1 < T.finalRank a j false) (W : Wires T) (i : I) :
    passed T W (extPrice T) i := by
  rintro (b|⟨u,v⟩|⟨a,⟨j,u,v⟩|⟨b,u⟩⟩)
  · cases b
    · refine ⟨.step (.old (.old _ _ (.personal i A .o (by simp))))
        (.step (.old (.old _ _ (.forward i))) (.nil _)),?_⟩
      intro p w
      have z := rowLower T (false,A) w ⟨rfl,fun _ _ h => by cases h⟩
      change k T + 1 - 0 ≤ 0 + cost (extPrice T) p at z
      change k T - 0 + (1 + 0) ≤ cost (extPrice T) p
      omega
    · refine ⟨.step (.old (.old _ _ (.personal i C .l (by simp))))
        (.step (.old (.old _ _ (.back i))) (.nil _)),?_⟩
      intro p w
      have z := rowLower T (false,C) w ⟨rfl,fun _ _ h => by cases h⟩
      change k T - 0 ≤ 0 + cost (extPrice T) p at z
      change k T + 1 - l T i + (l T i - 1 + 0) ≤ cost (extPrice T) p
      omega
  · exact eqWins T (.local0 i) u v
  · exact eqWins T (.link a i j) u v
  · exact chainWins T top W a i b u

theorem outPrefix (s : Global I D G H) (l : List (Global I D G H)) (y t) (q)
    (w : Walk (ext T) s t (chainEdges s l y ++ q)) :
    Walk (ext T) s y (chainEdges s l y) := by
  induction l generalizing s with
  | nil => cases w with | step a _ => exact .step a (.nil _)
  | cons x l ih => cases w with | step a h => exact .step a (ih x h)

theorem outSplit (top : ∀ a j, 1 < T.finalRank a j false) (W : Wires T) (a : D) (j : I)
    (b : Bool) (v : Global I D G H) (h : v ∈ (W.stages a j b).map (outWire a j b)) :
    ∃ p q, outPath a j b (W.stages a j b) = p ++ q ∧ Walk (ext T) (outSource j b) v p := by
  obtain ⟨s,t,e⟩ := chainMem (s:=outSource j b) (t:=finish a j b) h
  have w := (outTight T top a j b _ (W.ok a j b) (W.sorted a j b)).1
  unfold outPath at w
  rw [e] at w
  exact ⟨_,_,e,outPrefix T _ _ _ _ _ w⟩

theorem outerComplete (top : ∀ a j, 1 < T.finalRank a j false) (W : Wires T)
    {w : Edge (Global I D G H) → ℤ} {i j : I} (h : passed T W w i) (g : passed T W w j)
    (a : D) (same' : same T a i j) (up' : up T i j) :
    outerRequests (ext T) w (inRoots i) (inRoots j) (rowNodes i) (rowNodes j) := by
  have eq : pr T a i = pr T a j := same'
  refine ⟨_,_,_,rowsSync T h a,?_,?_⟩
  · unfold outRoots;rw [eq];exact rowsSync T g a
  obtain ⟨s,t⟩ := W.full a i j same' up'
  obtain ⟨p,r,pr',pw⟩ := outSplit T top W a i true (meet a i j) (List.mem_map.mpr ⟨j,s,rfl⟩)
  obtain ⟨q,l,qs,qw⟩ := outSplit T top W a j false (meet a i j) (List.mem_map.mpr ⟨i,t,rfl⟩)
  have hit (x : I) (b c : Bool) (win : passed T W w x) :
      Optimal (ext T) w (extRoot a (pr T a x) (pick b c)) (finish a x b)
        (outFeed T a x b (pick b c) ++ outPath a x b (W.stages a x b)) :=
    win (.inr (.inr (a,.inr (b,c))))
  have ax := hit i true false h
  have bx := hit i true true h
  have ay := hit j false false g
  have cy := hit j false true g
  rw [pr',←List.append_assoc] at ax bx
  rw [qs,←List.append_assoc] at ay cy
  simp only [outFeed,pick,↓reduceIte,Bool.false_eq_true,←eq] at ay cy
  let e : Edge (Global I D G H) := (ref a (pr T a i) true,pv i .r)
  exact ⟨meet a i j,p,q,e::p,⟨pw,_,r,_,ax⟩,⟨pw,_,r,_,bx⟩,
    ⟨qw,_,l,_,ay⟩,⟨qw,_,l,_,cy⟩,⟨.step (.new (.detour _ _)) pw,[(extRoot a (pr T a i) B,e.1)],r,_,bx⟩⟩
#print axioms allRowsWin
#print axioms outerComplete
end BitScale.Projected.Array
