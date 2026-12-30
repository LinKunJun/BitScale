import Review
import AnalysisBounds

namespace BitScale.Strip
open KleinSwap Finset

abbrev V := ℕ × ℕ
variable {q : ℕ}
def G (q : ℕ) (x y : V) :=
  x.1 < 2*q+2 ∧ y.1 = x.1+1 ∧ x.2 < 2*q ∧ y.2 < 2*q ∧
    (y.2=x.2 ∨ (x.1%2=1 ∧ y.2=x.2+1))

def charge (π : Equiv.Perm (Fin q)) (t : ℕ) : ℕ :=
  if ht : t/2 < q then (π ⟨t/2,ht⟩).val+1 else q+1

def price (π : Equiv.Perm (Fin q)) (e : Edge V) : ℤ :=
  if e.2.2=e.1.2 then 1 else 1 + (charge π e.1.1 : ℤ)

theorem levels (x y : V) (h : G q x y) : x.1 < y.1 := by
  unfold G at h; omega

theorem peak (π : Equiv.Perm (Fin q)) (e : Edge V) :
    1 ≤ price π e ∧ price π e ≤ (q:ℤ)+2 := by
  unfold price charge
  split
  · omega
  · split
    · rename_i h
      have := (π ⟨e.1.1/2,h⟩).isLt
      omega
    · omega

def countF (π : Equiv.Perm (Fin q)) (t d : ℕ) :=
  ((univ : Finset (Fin q)).filter fun i => i.val < t ∧ (π i).val < d).card

theorem full (π : Equiv.Perm (Fin q)) (t d : ℕ) (ht : q ≤ t) (hd : d ≤ q) :
    countF π t d = d := by
  apply Eq.trans _ (card_range d)
  unfold countF
  refine card_bij (fun i _ => (π i).val) ?_ ?_ ?_
  · exact fun i h => mem_range.mpr (mem_filter.mp h).2.2
  · intro i _ j _ eq
    exact π.injective (Fin.ext eq)
  · intro n hn
    have h := mem_range.mp hn
    let a : Fin q := ⟨n,by omega⟩
    refine ⟨π.symm a, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (π.symm a).isLt ht,by rw [π.apply_symm_apply]; exact h⟩
    · rw [π.apply_symm_apply]

theorem countBound (π : Equiv.Perm (Fin q)) (t d : ℕ) (hd : d ≤ q) :
    countF π t d ≤ d := by
  have e := full π (max t q) d (le_max_right _ _) hd
  apply le_trans _ e.le
  apply card_le_card
  intro i hi
  obtain ⟨mem,a,b⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,lt_of_lt_of_le a (le_max_left _ _),b⟩

theorem countNext (π : Equiv.Perm (Fin q)) (t d : ℕ) (hd : d ≤ q) :
    countF π (t+1) d = countF π t d +
      if charge π (2*t+1) ≤ d then 1 else 0 := by
  have e : (2*t+1)/2 = t := by omega
  unfold charge
  rw [e]
  by_cases h : t < q
  · rw [dite_eq_left h]
    let k : Fin q := ⟨t,h⟩
    let S := (univ : Finset (Fin q)).filter fun i => i.val < t ∧ (π i).val < d
    let T := (univ : Finset (Fin q)).filter fun i => i.val < t+1 ∧ (π i).val < d
    change T.card = S.card + if (π k).val+1 ≤ d then 1 else 0
    by_cases b : (π k).val+1 ≤ d
    · have eq : T = insert k S := by
        ext i
        simp only [T,S,mem_insert,mem_filter,mem_univ,true_and]
        by_cases f : i = k
        · subst i; simp [show k.val=t by rfl,show (π k).val < d from b]
        · have ne : i.val ≠ t := fun he => f (Fin.ext he)
          rw [or_iff_right f]; omega
      have no : k ∉ S := by simp [S,k]
      rw [ite_eq_left b,eq,card_insert_of_notMem no]
    · have eq : T = S := by
        ext i
        simp only [T,S,mem_filter,mem_univ,true_and]
        by_cases f : i = k
        · subst i; omega
        · have ne : i.val ≠ t := fun he => f (Fin.ext he)
          omega
      rw [eq,ite_eq_right b,add_zero]
  · rw [dite_eq_right h,full _ _ _ (by omega) hd,full _ _ _ (by omega) hd,
        ite_eq_right (by omega : ¬q+1 ≤ d),add_zero]

def Y (π : Equiv.Perm (Fin q)) (x d t : ℕ) := x + countF π (t/2) d

theorem stepY (π : Equiv.Perm (Fin q)) (x d t : ℕ) (hd : d ≤ q) :
    Y π x d (t+1) = Y π x d t + if t%2 = 1 ∧ charge π t ≤ d then 1 else 0 := by
  unfold Y
  by_cases a : t%2 = 1
  · rw [show (t+1)/2 = t/2+1 by omega,countNext _ _ _ hd,
      show charge π (2*(t/2)+1) = charge π t by rw [show 2*(t/2)+1 = t by omega]]
    simp [a,add_assoc]
  · rw [show (t+1)/2 = t/2 by omega];simp [a]

def route (π : Equiv.Perm (Fin q)) (x d : ℕ) : ℕ → Route V
  | 0 => []
  | t+1 => route π x d t ++ [((t,Y π x d t),(t+1,Y π x d (t+1)))]

theorem walk (π : Equiv.Perm (Fin q)) (x d : ℕ) (hx : x+d < 2*q) (hd : d ≤ q)
    (t : ℕ) (ht : t ≤ 2*q+2) :
    Walk (G q) (0,x) (t,Y π x d t) (route π x d t) := by
  have bd (s) : Y π x d s < 2*q := by
    unfold Y
    have := countBound π (s/2) d hd
    omega
  induction t with
  | zero =>
    have eq : Y π x d 0 = x := by simp [Y,countF]
    rw [eq]; exact .nil _
  | succ t ih =>
    apply (ih (by omega)).join
    refine .step ⟨ht,rfl,bd t,bd _,?_⟩ (.nil _)
    dsimp only
    rw [stepY _ _ _ _ hd]
    split
    · rename_i g; exact .inr ⟨g.1,rfl⟩
    · exact .inl rfl
end BitScale.Strip
namespace BitScale.Strip
open KleinSwap Finset
variable {q : ℕ}
def penalty (π : Equiv.Perm (Fin q)) (d : ℕ) (e : Edge V) : ℤ :=
  2 * price π e - (2*(d:ℤ)+1) * ((e.2.2:ℤ)-e.1.2)
def adjusted (π : Equiv.Perm (Fin q)) (d : ℕ) (t : ℕ) :=
  min 2 (if t%2 = 1 then (3:ℤ) + 2 * charge π t - (2*(d:ℤ)+2) else 2)

theorem localStep (π : Equiv.Perm (Fin q)) (d : ℕ) (a b : V) (e : G q a b) :
    adjusted π d a.1 ≤ penalty π d (a,b) ∧
    (adjusted π d a.1 = penalty π d (a,b) ↔
      b.2 = a.2 + if a.1%2 = 1 ∧ charge π a.1 ≤ d then 1 else 0) := by
  rcases a with ⟨t,y⟩
  rcases b with ⟨s,z⟩
  obtain ⟨_,_,_,_,h⟩ := e
  simp only [penalty,price,adjusted]
  dsimp only at h
  rcases h with rfl|⟨h,rfl⟩
  · simp only [sub_self,mul_zero,sub_zero,↓reduceIte]
    split <;> split <;> omega
  · simp only [h,true_and,↓reduceIte, Nat.cast_add, Nat.cast_one,
      show ¬y+1=y by omega]
    split <;> omega

theorem chosenStep (π : Equiv.Perm (Fin q)) (x d t : ℕ)
    (hx : x+d < 2*q) (hd : d ≤ q) (ht : t < 2*q+2) :
    penalty π d ((t,Y π x d t),(t+1,Y π x d (t+1))) = adjusted π d t := by
  have bd (s) : Y π x d s < 2*q := by
    unfold Y; have := countBound π (s/2) d hd; omega
  have e : G q (t,Y π x d t) (t+1,Y π x d (t+1)) := by
    refine ⟨ht,rfl,bd t,bd _,?_⟩
    dsimp only; rw [stepY _ _ _ _ hd]
    split
    · rename_i g; exact .inr ⟨g.1,rfl⟩
    · exact .inl rfl
  exact ((localStep π d _ _ e).2.mpr (stepY _ _ _ _ hd)).symm

theorem penaltyOpt (π : Equiv.Perm (Fin q)) (x d : ℕ)
    (hx : x+d < 2*q) (hd : d ≤ q) (v : V) (p : Route V) (hp : Walk (G q) (0,x) v p) :
    cost (penalty π d) (route π x d v.1) ≤ cost (penalty π d) p ∧
    (cost (penalty π d) (route π x d v.1) = cost (penalty π d) p →
      p = route π x d v.1 ∧ v.2 = Y π x d v.1) := by
  induction p using List.reverseRecOn generalizing v with
  | nil =>
    cases hp; simp [route,Y,countF]
  | append_singleton p e ih =>
    obtain ⟨u,hpre,last⟩ := hp.split
    cases last with
    | step edge tail =>
      cases tail
      obtain ⟨le,eq⟩ := ih _ hpre
      obtain ⟨ls,sel⟩ := localStep π d _ _ edge
      have g := chosenStep π x d u.1 hx hd edge.1
      rw [edge.2.1,route,cost_join,cost_join]
      simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at *
      refine ⟨by linarith,fun h => ?_⟩
      obtain ⟨ep,ey⟩ := eq (by linarith)
      have s := sel.mp (by linarith)
      rw [ep,stepY _ _ _ _ hd,←ey]
      exact ⟨by congr 2; exact Prod.ext rfl (Prod.ext edge.2.1 s),s⟩

theorem converted (π : Equiv.Perm (Fin q)) (d : ℕ) {a b : V} {p : Route V}
    (h : Walk (G q) a b p) :
    cost (penalty π d) p = 2*cost (price π) p - (2*(d:ℤ)+1)*((b.2:ℤ)-a.2) := by
  induction h with
  | nil => simp [cost]
  | step e _ ih =>
    simp only [cost,List.map_cons,List.sum_cons,penalty] at *
    linarith

theorem unique (π : Equiv.Perm (Fin q)) (x d : ℕ) (hx : x+d < 2*q) (hd : d ≤ q)
    (t : ℕ) (ht : t ≤ 2*q+2) :
    Unique (G q) (price π) (0,x) (t,Y π x d t) (route π x d t) := by
  have hw := walk π x d hx hd t ht
  refine ⟨hw,fun p h ne => ?_⟩
  obtain ⟨le,eq⟩ := penaltyOpt π x d hx hd _ _ h
  have lt := lt_of_le_of_ne le (fun e => ne (eq e).1.symm)
  dsimp only at lt
  rw [converted π d hw,converted π d h] at lt
  linarith
#print axioms unique
end BitScale.Strip

namespace BitScale.Strip
open KleinSwap Finset
variable {q : ℕ}

def marker (t y : ℕ) : Edge V := ((2*t,y),(2*t+1,y))

theorem countMarker (π : Equiv.Perm (Fin q)) (x d t y m : ℕ) :
    (route π x d m).count (marker t y) =
      if 2*t < m ∧ y = x + countF π t d then 1 else 0 := by
  induction m with
  | zero => simp [route]
  | succ m ih =>
    rw [route,List.count_append,ih,List.count_singleton];simp only [beq_iff_eq]
    by_cases eq : m = 2*t
    · subst m
      have f : Y π x d (2*t+1) = Y π x d (2*t) := by
        unfold Y; rw [show (2*t+1)/2=t by omega, show (2*t)/2=t by omega]
      have g : Y π x d (2*t) = x + countF π t d := by unfold Y; rw [show (2*t)/2=t by omega]
      rw [f,g]
      simp [marker,eq_comm]
    · have no : ((m,Y π x d m),(m+1,Y π x d (m+1))) ≠ marker t y := fun h =>
        eq (congrArg (fun z : Edge V => z.1.1) h)
      simp only [no,↓reduceIte,add_zero,show (2*t < m+1) ↔ (2*t < m) by omega]

theorem reachLast (π : Equiv.Perm (Fin q)) (x d t : ℕ)
    (hx : x+d < 2*q) (hd : d ≤ q) (lo : 2*q ≤ t) (hi : t ≤ 2*q+2) :
    Unique (G q) (price π) (0,x) (t,x+d) (route π x d t) := by
  have hw := unique π x d hx hd t hi
  rwa [Y,full _ _ _ (by omega) hd] at hw
#print axioms reachLast
#print axioms countMarker
end BitScale.Strip
