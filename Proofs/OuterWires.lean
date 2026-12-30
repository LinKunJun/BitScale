import OuterSound
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale BitScale.Projected.Prices Base Channel
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)

theorem outFollowing (a : D) (j : I) (b : Bool) (u : I) (l : List I)
    (ok : ∀ m ∈ u::l, onLine T a j b m) (order : (u::l).Pairwise (up T)) :
    let p := chainEdges (outWire a j b u) (l.map (outWire a j b)) (finish a j b)
    Walk (ext T) (outWire a j b u) (finish a j b) p ∧
    cost (extPrice T) p = T.finalRank a j b - ticks T j b u := by
  induction l generalizing u with
  | nil =>
    obtain ⟨_,g,h⟩ := ok u (by simp)
    cases b
    · exact ⟨.step (.new (.doneV a u j h)) (.nil _),by simp [chainEdges,outWire,cost,extPrice,meet,finish,ticks]⟩
    · exact ⟨.step (.new (.doneG a j u g h)) (.nil _),by simp [chainEdges,outWire,cost,extPrice,meet,finish,ticks]⟩
  | cons v l ih =>
    obtain ⟨h,o⟩ := List.pairwise_cons.mp order
    obtain ⟨walk,price⟩ := ih v (fun x hx => ok _ (List.mem_cons_of_mem _ hx)) o
    have rel : ext T (outWire a j b u) (outWire a j b v) := by
      have e := (ok v (by simp)).1
      cases b
      · exact .new <| .nextV a u j v (Eq.symm e) (h v (by simp))
      · exact .new <| .nextG a j u v e (h v (by simp))
    refine ⟨.step rel walk,?_⟩
    have val : extPrice T (outWire a j b u,outWire a j b v) =
        ticks T j b v - ticks T j b u := by cases b <;> rfl
    change extPrice T (outWire a j b u,outWire a j b v) +
      cost (extPrice T) (chainEdges (outWire a j b v) (l.map (outWire a j b)) (finish a j b)) = _
    rw [val,price]
    ring

theorem outTight (top : ∀ a j, 1 < T.finalRank a j false) (a : D) (j : I) (b : Bool) (l : List I)
    (ok : ∀ m ∈ l, onLine T a j b m) (order : l.Pairwise (up T)) :
    Walk (ext T) (outSource j b) (finish a j b) (outPath a j b l) ∧
    cost (extPrice T) (outPath a j b l) = T.finalRank a j b - (if b then 0 else 1) := by
  cases l with
  | nil =>
    cases b
    · exact ⟨.step (.new (.emptyV _ _ (top _ _))) (.nil _),by simp [outPath,outSource,chainEdges,cost,extPrice,finish,pv]⟩
    · exact ⟨.step (.new (.emptyG _ _)) (.nil _),by simp [outPath,outSource,chainEdges,cost,extPrice,finish,pv]⟩
  | cons v l =>
    obtain ⟨walk,price⟩ := outFollowing T a j b v l ok order
    have rel : ext T (outSource j b) (outWire a j b v) := by
      obtain ⟨e,h,_⟩ := ok v (by simp)
      cases b
      · exact .new <| .firstV a v j (Eq.symm e) h
      · exact .new <| .firstG a j v e h
    refine ⟨.step rel walk,?_⟩
    have val : extPrice T (outSource j b,outWire a j b v) = ticks T j b v - (if b then 0 else 1) := by cases b <;> rfl
    change extPrice T (outSource j b,outWire a j b v) +
      cost (extPrice T) (chainEdges (outWire a j b v) (l.map (outWire a j b)) (finish a j b)) = _
    rw [val,price];ring

theorem chainWins (top : ∀ a j, 1 < T.finalRank a j false) (W : Wires T)
    (a : D) (i : I) (b u : Bool) :
    Sampling.Wins (ext T) (extPrice T) (rowRequest T W (.inr (.inr (a,.inr (b,u)))) i) := by
  have f : Walk (ext T) (extRoot a (pr T a i) (pick b u)) (outSource i b)
      (outFeed T a i b (pick b u)) := by
    cases b <;> cases u
    · exact .step (.new (.start _ _ _ _ (by decide))) (.nil _)
    · exact .step (.new (.start _ _ _ _ (by decide))) (.nil _)
    · exact .step (.new (.start _ _ _ _ (by decide))) (.nil _)
    · exact .step (.new (.enter _ _ _ _ (by simp [pick]))) (.step (.new (.detour _ _)) (.nil _))
  obtain ⟨w,c⟩ := outTight T top a i b _ (W.ok a i b) (W.sorted a i b)
  refine ⟨f.join w,?_⟩
  intro p a1
  have z := rowLower T (true,pick b u) a1 ⟨rfl,fun _ _ eq => by cases eq⟩
  simp only [rowRequest] at z ⊢
  rw [cost_join,c]
  have h := sizeFacts T i
  cases b <;> cases u <;>
    simp [fullP,extRoot,epot,pick,finish,lookup,cost,outFeed,outSource,extPrice,
      portal,privatePrice,row,BitScale.entry,ref,pv] at z ⊢ <;> omega
#print axioms chainWins
end BitScale.Projected.Array
