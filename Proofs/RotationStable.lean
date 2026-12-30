import RotationLemma
import MinorStrip

namespace BitScale.Rotation
open Complex
noncomputable section

def count (d : ℕ) (l : List ℕ) : ℕ := l.countP (fun i => decide (i < d))
def step (z : ℂ) (d r : ℕ) (x : ℂ) : ℂ := if r < d then z*x else x
def val (z : ℂ) (d r : ℕ) (x : ℂ) : ℂ := step z d r x - z*x

def evalAt (z : ℂ) (d r : ℕ) (x : ℂ) (l : List ℕ) :=
  val z d r (z^(count d l)*x)

def initials (z : ℂ) (d : ℕ) (x : ℂ) : List ℕ → List ℂ
  | [] => []
  | a::l => val z d a x :: initials z d (step z d a x) l

def pick (b : Bool) : List ℕ → Bits → List ℕ
  | [],_ => []
  | a::l,v => if v 0 = b then a :: pick b l (shift v) else pick b l (shift v)

def stable (l : List ℕ) (v : Bits) := pick false l v ++ pick true l v

theorem pickAppend (b : Bool) (l t : List ℕ) (v : Bits) :
    pick b (l++t) v = pick b l v ++ pick b t (fun i => v (l.length+i)) := by
  induction l generalizing v with
  | nil => simp [pick]
  | cons a l ih =>
    have e : (fun i => shift v (l.length+i)) = (fun i => v ((a::l).length+i)) := by
      funext i; unfold shift; simp only [List.length_cons]; exact congrArg v (by omega)
    simp only [List.cons_append,pick,ih,e]
    split <;> rfl

theorem pickSubset (b : Bool) (l : List ℕ) (v : Bits) : pick b l v ⊆ l := by
  induction l generalizing v with
  | nil => exact List.Subset.refl _
  | cons a l ih =>
    rw [pick]
    split
    · exact List.cons_subset_cons _ (ih _)
    · exact List.Subset.trans (ih _) (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem pickCount (d : ℕ) (l : List ℕ) (v : Bits) :
    count d (pick false l v) + count d (pick true l v) = count d l := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    specialize ih (shift v)
    unfold count at *
    cases e : v 0 <;> simp [pick,e,List.countP_cons] <;> omega

theorem evalCons (z : ℂ) (d r : ℕ) (x : ℂ) (a : ℕ) (l : List ℕ) :
    evalAt z d r x (a::l) = evalAt z d r (step z d a x) l := by
  by_cases e : a < d
  · simp [evalAt,count,List.countP_cons,e,step,pow_succ,mul_assoc]
  · simp [evalAt,count,List.countP_cons,e,step]

theorem allHigh (z : ℂ) (d r : ℕ) (x : ℂ) (l : List ℕ) (h : ∀ a ∈ l, d ≤ a) :
    evalAt z d r x l = val z d r x := by
  have e : count d l = 0 := List.countP_eq_zero.mpr (by
    intro a ha;simpa using h a ha)
  simp [evalAt,e]

theorem moveUnselected (z α : ℂ) (unit : α*z=1)
    (d r : ℕ) (x : ℂ) (l : List ℕ) (v : Bits) (sorted : (l++[r]).Pairwise (· < ·)) :
    run α (initials z d x l) v (evalAt z d r x l) =
      evalAt z d r x (pick false l v) := by
  induction l generalizing x v with
  | nil => simp [initials,run,pick]
  | cons a l ih =>
    obtain ⟨ha,sl⟩ := List.pairwise_cons.mp sorted
    rw [initials,run,pick,evalCons,ih _ _ sl]
    cases e : v 0
    · simpa using (evalCons z d r x a (pick false l (shift v))).symm
    · simp only [↓reduceIte,Bool.true_eq_false]
      by_cases low : a < d
      · simp only [val,step,if_pos low,sub_self,zero_add,sub_zero,evalAt]
        split <;> first | ring | skip
        linear_combination -z * z ^ count d (pick false l (shift v)) * x * unit +
          z ^ count d (pick false l (shift v)) * x * unit
      · have ar : d ≤ r := le_trans (le_of_not_gt low) (ha r (by simp)).le
        have higher (b) (m : b ∈ pick false l (shift v)) : d ≤ b :=
          le_trans (le_of_not_gt low) (ha b (List.mem_append.mpr (.inl (pickSubset _ _ _ m)))).le
        rw [allHigh _ _ _ _ _ higher,allHigh _ _ _ _ _ higher]
        simp [val,step,low,not_lt.mpr ar]

theorem moved (z α : ℂ) (unit : α*z=1)
    (d r : ℕ) (x : ℂ) (l t : List ℕ) (v : Bits)
    (sorted : (l++r::t).Pairwise (· < ·)) :
    ∃ pre post, stable (l++r::t) v = pre ++ r::post ∧
      evalAt z d r x pre =
        if v l.length then evalAt z d r x l
        else run α (initials z d x l) v (evalAt z d r x l) := by
  let w : Bits := fun i => v (l.length+1+i)
  have e : shift (fun i => v (l.length+i)) = w := by
    funext i; unfold shift w; exact congrArg v (by omega)
  unfold stable
  rw [pickAppend,pickAppend];simp only [pick,e,Nat.add_zero]
  obtain ⟨sl,st,h⟩ := List.pairwise_append.mp sorted
  have g : (l++[r]).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨sl,by simp,by
      intro a ha b hb; simp at hb; subst b; exact h a ha r (by simp)⟩
  cases ev : v l.length
  · exact ⟨pick false l v,pick false t w ++ pick true l v ++ pick true t w,
      by simp [ev,List.append_assoc],(moveUnselected z α unit d r x l v g).symm⟩
  · refine ⟨(pick false l v ++ pick false t w) ++ pick true l v,pick true t w,
      by simp [ev,List.append_assoc],?_⟩
    by_cases hr : r < d
    · simp [evalAt,val,step,hr]
    · have n : count d (pick false t w) = 0 := by
        apply List.countP_eq_zero.mpr
        intro i hi
        have big := (List.pairwise_cons.mp st).1 i (pickSubset _ _ _ hi)
        simp;omega
      have countEq : count d ((pick false l v ++ pick false t w) ++ pick true l v) = count d l := by
        unfold count at *
        rw [List.countP_append,List.countP_append,n,Nat.add_zero]
        exact pickCount _ _ _
      simp only [evalAt,countEq,↓reduceIte]
#print axioms moved
end
end BitScale.Rotation
