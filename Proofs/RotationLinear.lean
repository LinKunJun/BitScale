import RotationPhase

namespace BitScale.Rotation
open Complex BitScale.Minor
noncomputable section
variable {q : ℕ} {I J : Type}

def phaseBody (π : Equiv.Perm (Fin q)) (ord : I → Fin q) (col : J → Fin q) (z : ℂ)
    (i : I) (j : J) := phase π z (ord i) (col j)

theorem atLabel (π : Equiv.Perm (Fin q)) (ord : I → Fin q) (rank : I → ℕ)
    (rankEq : ∀ i, (π (ord i)).val = rank i)
    (z : ℂ) (i : I) (u l t : List ℕ)
    (e : ranks π = (u++l) ++ rank i::t) (d : Fin q) :
    phase π z (ord i) d = evalAt z d.val (rank i) (z^(count d.val u)) l := by
  obtain ⟨j,_,h,g⟩ := phasePrefix π z u l t (rank i) e
  have eq : ord i = j := π.injective (Fin.ext ((rankEq i).trans h.symm))
  rw [eq];exact g d

theorem firstRows (π : Equiv.Perm (Fin q)) (ord : I → Fin q) (rank : I → ℕ)
    (rankEq : ∀ i, (π (ord i)).val = rank i)
    (z : ℂ) (u : List ℕ) (l : List I) (t : List ℕ)
    (e : ranks π = u ++ l.map rank ++ t) (d : Fin q) :
    l.map (fun i => phase π z (ord i) d) =
    initials z d.val (z^(count d.val u)) (l.map rank) := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih =>
    have h : ranks π = (u++[]) ++ rank a::(l.map rank ++ t) := by
      simpa [List.append_assoc] using e
    have y := atLabel π ord rank rankEq z a u [] _ h d
    have val0 : evalAt z d.val (rank a) (z^count d.val u) [] =
        val z d.val (rank a) (z^count d.val u) := by simp [evalAt,count]
    have e' : ranks π = (u++[rank a]) ++ l.map rank ++ t := by
      simpa [List.append_assoc] using e
    have h' : z^count d.val (u++[rank a]) = step z d.val (rank a) (z^count d.val u) := by
      by_cases le : rank a < d.val <;> simp [count,step,List.countP_append,le,pow_succ,mul_comm]
    rw [List.map_cons,List.map_cons,initials,y,val0,ih _ e',h']

def runVector (α : ℂ) : List (J → ℂ) → Bits → (J → ℂ) → (J → ℂ)
  | [],_,z => z
  | a::l,v,z => if v 0 then a + α • (runVector α l (shift v) z-a) else runVector α l (shift v) z

theorem runLinear (α : ℂ) (l : List (J → ℂ)) (v : Bits) (z : J → ℂ)
    (f : (J → ℂ) →ₗ[ℂ] ℂ) :
    f (runVector α l v z) = run α (l.map f) v (f z) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,runVector,run]
    split <;> simp [map_add,map_sub,map_smul,ih]

theorem runEval (α : ℂ) (l : List (J → ℂ)) (v : Bits) (z : J → ℂ) (j : J) :
    runVector α l v z j = run α (l.map (fun a => a j)) v (z j) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,runVector,run]
    split <;> simp [ih]

theorem stableLinear (π π' : Equiv.Perm (Fin q)) (ord ord' : I → Fin q)
    (col : J → Fin q) (rank : I → ℕ)
    (old : ∀ i, (π (ord i)).val = rank i) (new : ∀ i, (π' (ord' i)).val = rank i)
    (z α : ℂ) (unit : α*z=1)
    (i : I) (l t : List I) (v : Bits) (u u' w w' : List ℕ)
    (h : ranks π = u ++ (l++i::t).map rank ++ w)
    (h' : ranks π' = u' ++ stable ((l++i::t).map rank) v ++ w')
    (earlier : ∀ d, count d u = count d u')
    (sorted : ((l++i::t).map rank).Pairwise (· < ·))
    (f : (J → ℂ) →ₗ[ℂ] ℂ) :
    let B := phaseBody π ord col z
    let Y := phaseBody π' ord' col z
    f (Y i) = if v l.length then f (B i)
      else run α (l.map (fun a => f (B a))) v (f (B i)) := by
  let B := phaseBody π ord col z
  let Y := phaseBody π' ord' col z
  have pre : ranks π = (u++l.map rank) ++ rank i::(t.map rank ++ w) := by
    simpa [List.append_assoc] using h
  have first : ranks π = u ++ l.map rank ++ (rank i::(t.map rank ++ w)) := pre
  obtain ⟨after,post⟩ := stablePrefix (l.map rank) (t.map rank) v (rank i)
  have pre' : ranks π' = (u' ++ beforeMoved (l.map rank) (t.map rank) v) ++ rank i::(after++w') := by
    rw [h',List.map_append,List.map_cons,post]
    simp [List.append_assoc]
  have eq : Y i = if v l.length then B i else runVector α (l.map B) v (B i) := by
    funext j
    have oldEq := atLabel π ord rank old z i _ _ _ pre (col j)
    have newEq := atLabel π' ord' rank new z i _ _ _ pre' (col j)
    rw [←earlier] at newEq
    rw [List.map_append,List.map_cons] at sorted
    rw [stableEval z α unit _ _ _ _ _ _ sorted,List.length_map] at newEq
    have p := firstRows π ord rank old z _ _ _ first (col j)
    cases hv : v l.length
    · rw [hv] at newEq
      rw [ite_eq_right (by decide : ¬false=true),runEval,List.map_map]
      unfold Y B phaseBody
      rw [oldEq]
      simpa only [p,Function.comp_def,Bool.false_eq_true,↓reduceIte] using newEq
    · rw [hv] at newEq
      simp only [↓reduceIte] at newEq ⊢
      exact newEq.trans oldEq.symm
  change f (Y i) = if v l.length then f (B i) else run α (l.map (fun a => f (B a))) v (f (B i))
  rw [eq]
  split
  · rfl
  · rw [runLinear,List.map_map];rfl
#print axioms stableLinear
end
end BitScale.Rotation
