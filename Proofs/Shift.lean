import AnalysisBounds

namespace BitScale.Shift
open Finset Real
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
def avg (f : I → ℝ) : ℝ := (Fintype.card I:ℝ)⁻¹ * ∑ i, f i
theorem plus (f g : I → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by simp [avg,sum_add_distrib,mul_add]
theorem sub (f g : I → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by simp [avg,sum_sub_distrib,mul_sub]
theorem scale (f : I → ℝ) (c : ℝ) :
    avg (fun i => c * f i) = c * avg f := by
  unfold avg; rw [←mul_sum]; ring
theorem scaleR (f : I → ℝ) (c : ℝ) :
    avg (fun i => f i * c) = avg f * c := by
  unfold avg; rw [←sum_mul]; ring
theorem const [Nonempty I] (c : ℝ) : avg (fun _ : I => c) = c := by
  have pos : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  simp [avg,←mul_assoc,pos.ne']
theorem mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h i)) (by positivity)
theorem commute (f : I → J → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg,← mul_sum]
  rw [sum_comm]; ring
omit [Fintype J] in
theorem avgSum (S : Finset J) (f : I → J → ℝ) :
    avg (fun i => ∑ j ∈ S, f i j) = ∑ j ∈ S, avg (fun i => f i j) := by
  unfold avg
  rw [sum_comm, mul_sum]

variable {b p : ℕ}
abbrev Shifts (b p : ℕ) := Fin b → Fin (p+1)
def swap (i : Fin b) (a : Shifts b p × Fin (p+1)) :=
  (Function.update a.1 i a.2, a.1 i)
theorem invol (i : Fin b) : Function.Involutive (swap (p:=p) i) := by
  rintro ⟨d,t⟩;simp [swap]
theorem resample (i : Fin b) (f : Shifts b p → ℝ) :
    avg (fun u => avg (fun d => f (Function.update d i u))) = avg f := by
  let e : Equiv.Perm (Shifts b p × Fin (p+1)) :=
    ⟨swap i,swap i,invol i,invol i⟩
  have eq := Equiv.sum_comp e (fun a => f a.1)
  simp only [Fintype.sum_prod_type] at eq
  change (∑ x : Shifts b p, ∑ y : Fin (p+1), f (Function.update x i y)) = ∑ x : Shifts b p, ∑ _y : Fin (p+1), f x at eq
  have h : avg (fun d => avg (fun u => f (Function.update d i u))) = avg f := by
    have a : avg (fun d => avg (fun u => f (Function.update d i u))) =
        avg (fun d => avg (fun _ : Fin (p+1) => f d)) := by
      simp only [avg,←mul_sum,eq]
    simpa only [const] using a
  rw [commute (fun d u => f (Function.update d i u))] at h
  exact h

def live (g : ℕ) (u : Fin (p+1)) : ℝ :=
  if u.val ≤ g ∧ g < u.val + p then 1 else 0
def prob (p g : ℕ) := avg (live (p:=p) g)
theorem liveRange (g : ℕ) (u : Fin (p+1)) : 0 ≤ live g u ∧ live g u ≤ 1 := by
  unfold live;split <;> norm_num
theorem probRange (p g : ℕ) : 0 ≤ prob p g ∧ prob p g ≤ 1 := by
  have a := mono fun u : Fin (p+1) => (liveRange g u).1
  have d := mono fun u : Fin (p+1) => (liveRange g u).2
  rw [const] at a d
  exact ⟨a,d⟩

theorem reflection (f : Fin (p+1) → ℝ) (h : ∀ t, 1 ≤ f t + f t.rev) :
    1/2 ≤ avg f := by
  let e : Equiv.Perm (Fin (p+1)) :=
    ⟨Fin.rev,Fin.rev,Fin.rev_involutive,Fin.rev_involutive⟩
  have a := mono h
  rw [const,plus] at a
  have b : avg (fun t : Fin (p+1) => f t.rev) = avg f :=
    congrArg ((Fintype.card (Fin (p+1)):ℝ)⁻¹ * ·) (Equiv.sum_comp e f)
  linarith
def central (p g : ℕ) : ℝ := if p ≤ 2*g ∧ 2*g < 3*p then 1 else 0
theorem centralProb (t : Fin p) :
    1/2 ≤ avg (fun u : Fin (p+1) => central p (t.val+u.val)) := by
  apply reflection
  intro u
  simp only [central,Fin.val_rev]
  split <;> split <;> first | norm_num1;done | omega

theorem innerProb {g : ℕ} (low : p ≤ 2*g) (high : 2*g < 3*p) :
    1/2 ≤ prob p g := by
  apply reflection
  intro u
  simp only [live,Fin.val_rev]
  split <;> split <;> first | norm_num1;done | omega
#print axioms resample
#print axioms centralProb
end
end BitScale.Shift
namespace BitScale.Shift
open Finset Real
noncomputable section
variable {b p : ℕ}
def hits (g : ℕ) (s : Finset (Fin b)) (d : Shifts b p) :=
  (s.filter fun l => (d l).val ≤ g ∧ g < (d l).val + p).card
def center (g : ℕ) (l : Fin b) (d : Shifts b p) := live g (d l) - prob p g

theorem centered (g : ℕ) (s : Finset (Fin b)) (d : Shifts b p) :
    (hits g s d:ℝ) - s.card*prob p g = ∑ l ∈ s, center g l d := by
  simp only [center,sum_sub_distrib,sum_const,nsmul_eq_mul,live,sum_boole,hits]

theorem independent (g : ℕ) {i j : Fin b} (ne : i ≠ j) :
    avg (fun d : Shifts b p => center g i d * center g j d) = 0 := by
  rw [← resample i,←commute (fun d u => center g i (Function.update d i u)*center g j (Function.update d i u))]
  have inner (d : Shifts b p) : avg (fun u => center g i (Function.update d i u)*
      center g j (Function.update d i u)) = 0 := by
    simp only [center,Function.update_self,Function.update_of_ne (Ne.symm ne)]
    rw [scaleR,sub,const]
    simp [prob]
  simp only [inner,const]

theorem variance (g : ℕ) (s : Finset (Fin b)) :
    avg (fun d : Shifts b p => ((hits g s d:ℝ) - s.card*prob p g)^2) ≤ b := by
  have diag (i : Fin b) : avg (fun d : Shifts b p => center g i d * center g i d) ≤ 1 := by
    have le (d : Shifts b p) : center g i d * center g i d ≤ 1 := by
      have h := liveRange g (d i)
      have k := probRange p g
      have r : -1 ≤ center g i d ∧ center g i d ≤ 1 := by unfold center; constructor <;> linarith
      nlinarith [r.1,r.2]
    exact (mono le).trans_eq (const _)
  simp only [centered,sq,sum_mul_sum,avgSum]
  have le : ∀ i ∈ s, ∑ j ∈ s, avg (fun d : Shifts b p => center g i d*center g j d) ≤ 1 := by
    intro i h
    rw [sum_eq_single_of_mem i h (fun j _ e => independent g (Ne.symm e))]
    exact diag i
  apply (sum_le_sum le).trans
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show s.card ≤ b by simpa using card_le_univ s)
#print axioms variance
end
end BitScale.Shift
namespace BitScale.Shift
open Finset Real
noncomputable section
variable {b p : ℕ}

def logWeight (b s y : ℕ) : ℝ :=
  if 4*s < b then -log 4 else
  if s/4000000 ≤ y then log b / 4000 else -3*log b

theorem coarse (s y : ℕ) (big : 10000000 ≤ log (b:ℝ)) :
    -3 * log b ≤ logWeight b s y := by
  have four := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  unfold logWeight; split
  · linarith
  · split <;> linarith

theorem bulkPoint (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b)
    (k x y : ℕ) (many : (b:ℝ) ≤ 1000000*k)
    (u r : ℝ) (pu : 0 ≤ u) (uu : u ≤ 1) (pr : r = 0 ∨ r = 1)
    (middle : r = 1 → 1/2 ≤ u)
    (normal : |(x:ℝ)-((b:ℝ)-1)*u| < b/100000000)
    (later : |(y:ℝ)-k*u| < b/100000000) :
    (r / 4000 - 1/1000000) * log b ≤ logWeight b (x+1) y := by
  obtain ⟨l,h⟩ := abs_lt.mp normal
  obtain ⟨l',h'⟩ := abs_lt.mp later
  have four := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  have r1 : r ≤ 1 := by rcases pr with rfl|rfl <;> norm_num
  have b0 : 0 ≤ (b:ℝ) := by positivity
  unfold logWeight
  split
  · rename_i small
    have sm : 4*((x:ℝ)+1) < b := by exact_mod_cast small
    rcases pr with rfl|rfl
    · linarith
    · have a := mul_le_mul_of_nonneg_left (middle rfl) b0
      linarith
  · rename_i large
    have sm : (b:ℝ) ≤ 4*((x:ℝ)+1) := by exact_mod_cast (le_of_not_gt large)
    have yp : (x:ℝ)+1 ≤ 4000000*y := by
      linarith only [sm,bb,h,l',pu,mul_le_mul_of_nonneg_right many pu]
    have yes : (x+1)/4000000 ≤ y := by
      have t : x+1 ≤ 4000000*y := by exact_mod_cast yp
      omega
    rw [ite_eq_left yes]
    linarith only [big,mul_le_mul_of_nonneg_right r1 (show 0 ≤ log (b:ℝ) by linarith)]

theorem everyPoint (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b)
    (k x y : ℕ) (many : (b:ℝ) ≤ 1000000*k)
    (u r : ℝ) (pu : 0 ≤ u) (uu : u ≤ 1) (pr : r = 0 ∨ r = 1)
    (middle : r = 1 → 1/2 ≤ u) :
    (r / 4000 - 1/1000000) * log b * (b:ℝ)^2 ≤ logWeight b (x+1) y * (b:ℝ)^2 +
      10^17 * log b * (((x:ℝ)-((b:ℝ)-1)*u)^2 + ((y:ℝ)-k*u)^2) := by
  have lg : 0 ≤ log (b:ℝ) := by linarith
  have bound (d e : ℝ) (le : (b:ℝ)/100000000 ≤ |d|) :
      (r / 4000 - 1/1000000) * log b * (b:ℝ)^2 ≤ logWeight b (x+1) y * (b:ℝ)^2 +
      10^17 * log b * (d^2 + e^2) := by
    have square := pow_le_pow_left₀ (by positivity) le 2
    rw [sq_abs] at square
    have r1 : r ≤ 1 := by rcases pr with rfl|rfl <;> norm_num
    linarith only [mul_le_mul_of_nonneg_left (coarse (x+1) y big) (sq_nonneg (b:ℝ)),
      mul_le_mul_of_nonneg_right square lg,mul_le_mul_of_nonneg_right r1
       (show 0 ≤ log b * (b:ℝ)^2 by positivity),mul_nonneg lg (sq_nonneg e),
       mul_nonneg lg (sq_nonneg (b:ℝ))]
  by_cases a : |(x:ℝ)-((b:ℝ)-1)*u| < b/100000000
  · by_cases d : |(y:ℝ)-k*u| < b/100000000
    · exact (mul_le_mul_of_nonneg_right
        (bulkPoint big bb k x y many u r pu uu pr middle a d) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [add_comm (((x:ℝ)-((b:ℝ)-1)*u)^2)]
      exact bound _ _ (le_of_not_gt d)
  · exact bound _ _ (le_of_not_gt a)
#print axioms everyPoint
end
end BitScale.Shift
namespace BitScale.Shift
open Finset Real
noncomputable section
variable {b p : ℕ}
def others (j : Fin b) := (univ : Finset (Fin b)).erase j
def pay (j : Fin b) (t : Fin p) (d : Shifts b p) :=
  let g := t.val + (d j).val
  logWeight b (hits g (others j) d + 1) (hits g (Ioi j) d)

theorem hitUpdate (j : Fin b) (s : Finset (Fin b)) (out : j ∉ s) (d : Shifts b p)
    (a : Fin (p+1)) (g : ℕ) : hits g s (Function.update d j a) = hits g s d := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  have ne : i ≠ j := by rintro rfl;contradiction
  rw [Function.update_of_ne ne]

theorem conditioned (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b)
    (j : Fin b) (t : Fin p) (many : (b:ℝ) ≤ 1000000*(Ioi j).card)
    (a : Fin (p+1)) :
    central p (t.val+a.val) * (log b / 4000) - log b / 100000 ≤
    avg (fun d : Shifts b p => pay j t (Function.update d j a)) := by
  let g := t.val+a.val
  let u := prob p g
  let r := central p g
  let X := others j
  let Y := Ioi j
  have xp : ((X.card:ℝ)) = (b:ℝ)-1 := by
    unfold X others
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (show 1 ≤ b from Nat.zero_lt_of_lt j.isLt)]
    simp
  have pr : r = 0 ∨ r = 1 := by unfold r central; split <;> simp
  have mid : r = 1 → 1/2 ≤ u := by
    unfold r central
    split
    · rename_i h; exact fun _ => innerProb h.1 h.2
    · simp
  let fee := fun d : Shifts b p => pay j t (Function.update d j a)
  let E (S : Finset (Fin b)) := fun d : Shifts b p => ((hits g S d:ℝ) - S.card*u)^2
  have point (d : Shifts b p) :
      (r / 4000 - 1/1000000) * log b * (b:ℝ)^2 ≤ fee d * (b:ℝ)^2 +
      10^17 * log b * (E X d + E Y d) := by
    have fx : fee d = logWeight b (hits g X d + 1) (hits g Y d) := by
      simp only [fee,pay,Function.update_self,hitUpdate j (others j) (by simp [others]),
        hitUpdate j (Ioi j) (by simp),g,X,Y]
    rw [fx]
    unfold E
    rw [xp]
    exact everyPoint big bb _ _ _ many _ _ (probRange p g).1 (probRange p g).2 pr mid
  have h := mono point
  rw [const,plus,scaleR,scale,plus] at h
  have vx : avg (E X) ≤ b := variance _ _
  have vy : avg (E Y) ≤ b := variance _ _
  have lg : 0 ≤ log (b:ℝ) := by linarith
  have bp : 0 < (b:ℝ) := by linarith
  have discard : 10^17 * log b * (avg (E X)+avg (E Y)) ≤ log b * (b:ℝ)^2/1000000 := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add vx vy) lg,
      mul_le_mul_of_nonneg_right bb (mul_nonneg lg bp.le),mul_nonneg lg bp.le]
  apply le_of_mul_le_mul_right _ (pow_pos bp 2)
  change (r*(log b/4000)-log b/100000)*(b:ℝ)^2 ≤ avg fee * (b:ℝ)^2
  linarith only [h,discard,mul_nonneg lg (sq_nonneg (b:ℝ))]

theorem rowGain (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b)
    (j : Fin b) (t : Fin p) (many : (b:ℝ) ≤ 1000000*(Ioi j).card) :
    log b / 12000 ≤ avg (pay j t) := by
  have h := mono (conditioned big bb j t many)
  rw [resample,sub,scaleR,const] at h
  linarith only [big,h,mul_le_mul_of_nonneg_right (centralProb t)
    (show 0 ≤ log (b:ℝ) by linarith)]
#print axioms rowGain
end
end BitScale.Shift
namespace BitScale.Shift
open Finset Real
noncomputable section
variable {b p k : ℕ}
def conflict (T : Fin b → Finset (Fin p)) (j : Fin b) (t : Fin p) (d : Shifts b p) :=
  if ∃ l ∈ others j, ∃ u ∈ T l, t.val+(d j).val = u.val+(d l).val then (1:ℝ) else 0
def collision (T : Fin b → Finset (Fin p)) (d : Shifts b p) :=
  ∑ j, ∑ t ∈ T j, conflict T j t d

theorem conflictBound (T : Fin b → Finset (Fin p)) (size : ∀ j, (T j).card = k)
    (j : Fin b) (t : Fin p) :
    avg (conflict T j t) ≤ ((b:ℝ)-1)*k/(p+1) := by
  have each (d : Shifts b p) : avg (fun a => conflict T j t (Function.update d j a)) ≤
      ((b:ℝ)-1)*k/(p+1) := by
    let f := fun e : Sigma fun _ : Fin b => Fin p => e.2.val + (d e.1).val
    let pairs := (others j).sigma T
    let U := univ.filter fun a : Fin (p+1) =>
      ∃ l ∈ others j, ∃ u ∈ T l,
        t.val+(Function.update d j a j).val = u.val+(Function.update d j a l).val
    have sub : U.image (fun a => t.val + a.val) ⊆ pairs.image f := by
      intro x hx
      obtain ⟨a,m,rfl⟩ := mem_image.mp hx
      obtain ⟨l,hl,u,hu,z⟩ := (mem_filter.mp m).2
      have ne := (mem_erase.mp hl).1
      rw [Function.update_self, Function.update_of_ne ne] at z
      exact mem_image.mpr ⟨⟨l,u⟩,mem_sigma.mpr ⟨hl,hu⟩,z.symm⟩
    have card := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective U (by intro i l e; exact Fin.ext (Nat.add_left_cancel e))] at card
    unfold pairs at card
    simp only [card_sigma,size,sum_const,smul_eq_mul,others,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at card
    unfold avg conflict
    rw [sum_boole,Fintype.card_fin,Nat.cast_add,Nat.cast_one,inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : (U.card:ℝ) ≤ ((b:ℝ)-1)*k := by
      rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (Nat.zero_lt_of_lt j.isLt)]
      exact_mod_cast card
    exact h
  rw [←resample j,←commute (fun d a => conflict T j t (Function.update d j a))]
  exact (mono each).trans_eq (const _)

theorem collisionBound (T : Fin b → Finset (Fin p)) (size : ∀ j, (T j).card = k) :
    avg (collision T) ≤ b*k*(((b:ℝ)-1)*k/(p+1)) := by
  unfold collision
  rw [avgSum]
  calc
    _ ≤ ∑ j : Fin b, ∑ _t ∈ T j, (((b:ℝ)-1)*k/(p+1)) := by
      apply sum_le_sum
      intro j _
      rw [avgSum]
      exact sum_le_sum fun t _ => conflictBound T size j t
    _ = _ := by simp only [sum_const,nsmul_eq_mul,size,card_univ,Fintype.card_fin];ring
#print axioms collisionBound
end
end BitScale.Shift
namespace BitScale.Shift
open Finset Real
noncomputable section
variable {b p k P : ℕ}
open scoped Classical

theorem tailCard (bb : (10:ℝ)^24 ≤ b) :
    let bad := univ.filter (fun j : Fin b => (1000000:ℝ)*(Ioi j).card < b)
    500000*(bad.card:ℝ) ≤ b := by
  let bad := univ.filter (fun j : Fin b => (1000000:ℝ)*(Ioi j).card < b)
  have less : bad.image Fin.rev ⊆ univ.filter (fun j : Fin b => j.val < b/1000000+1) := by
    intro i hi
    obtain ⟨j,h,rfl⟩ := mem_image.mp hi
    have lt := (mem_filter.mp h).2
    rw [Fin.card_Ioi] at lt
    have l : 1000000*(b-1-j.val) < b := by exact_mod_cast lt
    exact mem_filter.mpr ⟨mem_univ _, by rw [Fin.val_rev]; omega⟩
  have le : bad.card ≤ b/1000000+1 := by
    have ne := card_le_card less
    rw [card_image_of_injective _ Fin.rev_involutive.injective] at ne
    apply ne.trans
    apply le_trans _ (card_range (b/1000000+1)).le
    exact card_le_card_of_injOn Fin.val
      (fun j h => mem_range.mpr (mem_filter.mp h).2) (fun _ _ _ _ e => Fin.ext e)
  have l : 10^24 ≤ b := by exact_mod_cast bb
  have m : 500000*bad.card ≤ b := by omega
  change 500000*(bad.card:ℝ) ≤ b
  exact_mod_cast m

theorem payoff (T : Fin b → Finset (Fin p)) (size : ∀ j, (T j).card=k)
    (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b) :
    (b:ℝ)*k*log b/16000 ≤ avg (fun d : Shifts b p => ∑ j, ∑ t ∈ T j, pay j t d) := by
  let bad := univ.filter (fun j : Fin b => (1000000:ℝ)*(Ioi j).card < b)
  have lg : 0 ≤ log (b:ℝ) := by linarith
  have count : 500000*(bad.card:ℝ) ≤ b := tailCard bb
  let lower := fun j : Fin b => log (b:ℝ)/12000 - if j ∈ bad then 4*log b else 0
  have row (j : Fin b) (t : Fin p) : lower j ≤ avg (pay j t) := by
    by_cases e : j ∈ bad
    · have h (d : Shifts b p) : -3*log (b:ℝ) ≤ pay j t d := coarse _ _ big
      have he := mono h
      rw [const] at he
      simp only [lower,ite_eq_left e]
      linarith
    · have good : (b:ℝ) ≤ 1000000*(Ioi j).card :=
        le_of_not_gt fun h => e (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp only [lower,ite_eq_right e,sub_zero]
      exact rowGain big bb j t good
  rw [avgSum]
  apply le_trans (b:=∑ j, ∑ _t ∈ T j, lower j)
  · simp only [sum_const,nsmul_eq_mul,size,←mul_sum]
    unfold lower
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
        ←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right count
      (show 0 ≤ k*log (b:ℝ) by positivity),show 0 ≤ (b:ℝ)*k*log b by positivity]
  · apply sum_le_sum
    intro j _
    rw [avgSum]
    exact sum_le_sum fun t _ => row j t

theorem shiftGain (T : Fin b → Finset (Fin p)) (size : ∀ j, (T j).card=k)
    (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b)
    (pc : 256000*b ≤ P) (eq : p=P*k) :
    (b:ℝ)*k*log b / 32000 ≤ avg (fun d : Shifts b p =>
      (∑ j, ∑ t ∈ T j, pay j t d) - 4*collision T d*log b) := by
  have lg : 0 ≤ log (b:ℝ) := by linarith
  have ub : ((b:ℝ)-1)*k/(p+1) ≤ 1/256000 := by
    apply (div_le_iff₀ (by positivity : 0 < (p:ℝ)+1)).mpr
    have e : (256000:ℝ)*b*k ≤ p := by exact_mod_cast (Nat.mul_le_mul_right k pc).trans_eq eq.symm
    linarith only [e,show 0 ≤ (k:ℝ) by positivity]
  have c := (collisionBound T size).trans (mul_le_mul_of_nonneg_left ub (by positivity))
  rw [sub,scaleR,scale]
  linarith only [payoff T size big bb,mul_le_mul_of_nonneg_right c lg,
    show 0 ≤ (b:ℝ)*k*log b by positivity]
#print axioms payoff
#print axioms shiftGain
end
end BitScale.Shift
