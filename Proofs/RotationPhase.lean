import RotationStable

namespace BitScale.Rotation
open Complex Finset BitScale.Minor
noncomputable section
variable {q : ℕ}

def ranks (π : Equiv.Perm (Fin q)) := List.ofFn fun i => (π i).val

theorem succCount (π : Equiv.Perm (Fin q)) (t : Fin q) (d : ℕ) :
    F π (t.val+1) d = F π t.val d + if (π t).val < d then 1 else 0 := by
  let P := fun j : Fin q => j.val < t.val ∧ (π j).val < d
  let Q := fun j : Fin q => j.val < t.val+1 ∧ (π j).val < d
  change (univ.filter Q).card = (univ.filter P).card + _
  by_cases h : (π t).val < d
  · have e : univ.filter Q = insert t (univ.filter P) := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_insert,Q,P]
      by_cases eq : j=t
      · simp [eq,h]
      · have ne : j.val ≠ t.val := fun a => eq (Fin.ext a)
        omega
    rw [e,card_insert_of_notMem (by simp [P]),ite_eq_left h]
  · have e : univ.filter Q = univ.filter P := by
      ext j
      simp only [mem_filter,mem_univ,true_and,Q,P]
      by_cases eq : j=t
      · simp [eq,h]
      · have ne : j.val ≠ t.val := fun a => eq (Fin.ext a)
        omega
    rw [e,ite_eq_right h,Nat.add_zero]

theorem prefixCount (π : Equiv.Perm (Fin q)) (d t : ℕ) (ht : t ≤ q) :
    count d ((ranks π).take t) = F π t d := by
  induction t with
  | zero => simp [F,count]
  | succ t ih =>
    rw [List.take_succ_eq_append_getElem (show t < (ranks π).length by simpa [ranks] using ht)]
    have e (a : List ℕ) (k : ℕ) : count d (a++[k]) = count d a + if k<d then 1 else 0 := by
      simp [count,List.countP_append,List.countP_cons]
    rw [e,ih (by omega),succCount π ⟨t,ht⟩ d]
    simp [ranks]

theorem atRank (π : Equiv.Perm (Fin q)) (z : ℂ) (d : Fin q)
    (l t : List ℕ) (r : ℕ) (e : ranks π = l ++ r::t) :
    ∃ j : Fin q, j.val = l.length ∧ (π j).val = r ∧
      phase π z j d = evalAt z d.val r 1 l := by
  have le : l.length < q := by
    have h := congrArg List.length e
    simp [ranks] at h
    omega
  let j : Fin q := ⟨l.length,le⟩
  have m : (ranks π)[l.length]? = some r := by rw [e];simp
  have valEq : (π j).val = r := by
    rw [List.getElem?_eq_getElem (by simpa [ranks] using le)] at m
    exact Option.some.inj (by simpa [ranks,j] using m : some (π j).val = some r)
  have prf : count d.val l = F π j.val d.val := by
    have g := prefixCount π d.val l.length le.le
    rw [e,List.take_left] at g
    exact g
  refine ⟨j,rfl,valEq,?_⟩
  rw [phase,Matrix.of_apply,succCount,valEq,evalAt,prf,mul_one,val,step]
  split <;> simp [pow_succ,mul_comm]

-- The preceding operations after the stable rearrangement; independent of d.
def beforeMoved (l t : List ℕ) (v : Bits) :=
  if v l.length then (pick false l v ++ pick false t (fun i => v (l.length+1+i))) ++ pick true l v
  else pick false l v

theorem stablePrefix (l t : List ℕ) (v : Bits) (r : ℕ) :
    ∃ post, stable (l++r::t) v = beforeMoved l t v ++ r::post := by
  let w : Bits := fun i => v (l.length+1+i)
  have e : shift (fun i => v (l.length+i)) = w := by
    funext i; unfold shift w; exact congrArg v (by omega)
  unfold stable beforeMoved
  rw [pickAppend,pickAppend];simp only [pick,e,Nat.add_zero]
  cases ev : v l.length
  · exact ⟨pick false t w ++ pick true l v ++ pick true t w,by simp [List.append_assoc]⟩
  · exact ⟨pick true t w,by simp [List.append_assoc,w]⟩

theorem stableEval (z α : ℂ) (unit : α*z=1)
    (d r : ℕ) (x : ℂ) (l t : List ℕ) (v : Bits)
    (sorted : (l++r::t).Pairwise (· < ·)) :
    evalAt z d r x (beforeMoved l t v) =
      if v l.length then evalAt z d r x l
      else run α (initials z d x l) v (evalAt z d r x l) := by
  obtain ⟨sl,st,h⟩ := List.pairwise_append.mp sorted
  have g : (l++[r]).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨sl,by simp,by
      intro a ha b hb; simp at hb; subst b; exact h a ha r (by simp)⟩
  unfold beforeMoved
  cases ev : v l.length
  · exact (moveUnselected z α unit d r x l v g).symm
  · by_cases hr : r < d
    · simp [evalAt,val,step,hr]
    · let w : Bits := fun i => v (l.length+1+i)
      have n : count d (pick false t w) = 0 := by
        apply List.countP_eq_zero.mpr
        intro i hi
        have big := (List.pairwise_cons.mp st).1 i (pickSubset _ _ _ hi)
        simp;omega
      have countEq : count d ((pick false l v ++ pick false t w) ++ pick true l v) = count d l := by
        unfold count at *
        rw [List.countP_append,List.countP_append,n,Nat.add_zero]
        exact pickCount _ _ _
      change evalAt z d r x ((pick false l v ++ pick false t w) ++ pick true l v) = evalAt z d r x l
      rw [evalAt,countEq];rfl

theorem phasePrefix (π : Equiv.Perm (Fin q)) (z : ℂ)
    (u l t : List ℕ) (r : ℕ) (e : ranks π = (u ++ l) ++ r::t) :
    ∃ j : Fin q, j.val = u.length + l.length ∧ (π j).val = r ∧
      ∀ d : Fin q, phase π z j d = evalAt z d.val r (z^(count d.val u)) l := by
  have le : (u ++ l).length < q := by
    have h := congrArg List.length e
    simp [ranks] at h
    rw [List.length_append];omega
  let j : Fin q := ⟨(u++l).length,le⟩
  obtain ⟨i,hi,valEq,_⟩ := atRank π z j (u++l) t r e
  refine ⟨i,by simpa using hi,valEq,fun d => ?_⟩
  obtain ⟨k,hk,_,g⟩ := atRank π z d (u++l) t r e
  have eq : i = k := Fin.ext (hi.trans hk.symm)
  rw [eq,g]
  simp [evalAt,count,List.countP_append,pow_add,mul_comm]

#print axioms phasePrefix
#print axioms stableEval
end
end BitScale.Rotation
