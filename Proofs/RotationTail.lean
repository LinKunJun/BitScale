import RotationFair

namespace BitScale.Rotation
open Complex

def miss : List Bool → Bits → Prop
 | [],_ => True
 | a::l,v => (a = true → v 0 = false) ∧ miss l (shift v)
def missed : List Bool → Bits → ℝ
 | [],_ => 1
 | a::l,v => if a && v 0 then 0 else missed l (shift v)

theorem missOne (l : List Bool) (v : Bits) (m : miss l v) : missed l v = 1 := by
  induction l generalizing v with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨h,g⟩ := m
    cases b
    · simpa [missed] using ih (shift v) g
    · simp [missed,h rfl,ih _ g]

theorem missNonneg (l : List Bool) (v : Bits) : 0 ≤ missed l v := by
  induction l generalizing v with
  | nil => simp [missed]
  | cons b l ih => rw [missed]; split; exact le_rfl; exact ih _

theorem missProb (l : List Bool) (n : ℕ) :
    avg (l.length+n) (missed l) = ((1:ℝ)/2)^l.count true := by
  induction l with
  | nil => simp [missed, avgConst]
  | cons b l ih =>
    cases b <;>
      simp only [List.length_cons,Nat.succ_add,avg,List.count_cons,missed,
        front0,shiftFront,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,
        ih,avgConst] <;> simp <;> ring

theorem avgMore (l : List ℂ) (n : ℕ) (α z : ℂ) (f : ℂ → ℝ) :
    avg (l.length+n) (fun v => f (run α l v z)) = avg l.length (fun v => f (run α l v z)) := by
  induction l generalizing f with
  | nil => simp [run,avgConst]
  | cons b l ih =>
    simp only [List.length_cons,Nat.succ_add,avg,run,front0,shiftFront,Bool.false_eq_true,↓reduceIte]
    rw [ih f,ih (fun u => f (b+α*(u-b)))]

noncomputable def τ : ℝ := 1/10000000000000000000000
noncomputable def σ : ℝ := 1/100000000000
noncomputable def large (a : ℂ) : Bool := decide (τ < normSq a)
noncomputable def squash (a : ℂ) := if large a then 0 else a

theorem selectedPos (l : List ℂ) (v : Bits) : 0 ≤ chosen (l.map normSq) v := by
  induction l generalizing v with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.map_cons,chosen]
    exact add_nonneg (by split; exact normSq_nonneg _;exact le_rfl) (ih _)

theorem squashEq (l : List ℂ) (v : Bits) (h : chosen (l.map normSq) v < τ) :
    miss (l.map large) v ∧
    ∀ α z, run α l v z = run α (l.map squash) v z := by
  induction l generalizing v with
  | nil => exact ⟨trivial,fun _ _ => rfl⟩
  | cons a l ih =>
    simp only [List.map_cons,chosen] at h
    have nn : 0 ≤ if v 0 then normSq a else 0 := by split; exact normSq_nonneg a;exact le_rfl
    obtain ⟨m,r⟩ := ih (shift v) (by linarith)
    have e (ha : large a = true) : v 0 = false := by
      have g := of_decide_eq_true ha
      cases b : v 0
      · rfl
      · simp only [b,↓reduceIte] at h
        change τ < normSq a at g
        linarith [selectedPos l (shift v)]
    refine ⟨⟨e,m⟩,?_⟩
    intro α z
    by_cases lrg : large a = true
    · simp [run,e lrg,r]
    · simp [run,squash,lrg,r]

theorem selectedPart (l : List ℂ) (v : Bits) :
    chosen ((l.map squash).map normSq) v ≤ chosen (l.map normSq) v := by
  induction l generalizing v with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons,chosen]
    apply add_le_add _ (ih (shift v))
    unfold squash
    cases hv : v 0 <;> cases hl : large a <;> simp [normSq_nonneg]

theorem runDiff (α : ℂ) (unit : normSq α = 1) (l : List ℂ) (v : Bits) (x : ℂ) :
    normSq (run α l v x - run α l v 0) = normSq x := by
  induction l generalizing v with
  | nil => simp [run]
  | cons a l ih =>
    cases b : v 0
    · simp [run,b,ih]
    · simp only [run,b,↓reduceIte]
      rw [show a+α*(run α l (shift v) x - a) - (a+α*(run α l (shift v) 0-a)) =
        α*(run α l (shift v) x - run α l (shift v) 0) by ring,normSq_mul,unit,one_mul,ih]

theorem boundedEnergy (l : List ℂ) (h : ∀ a ∈ l, normSq a < 1/64) :
    energy l ≤ energy (l.map squash) + ((l.map large).count true:ℝ)/64 := by
  induction l with
  | nil => simp [energy]
  | cons a l ih =>
    have p := h a (by simp)
    have b := ih (by intro x m;exact h x (by simp [m]))
    cases e : large a <;> simp [energy,squash,e] <;> linarith

theorem splitEnergy (l k : List ℂ) : energy (l++k) = energy l + energy k := by
  induction l with
  | nil => simp [energy]
  | cons a l ih => simp [energy,ih,add_assoc]

theorem prefixChosen (l k : List ℂ) (v : Bits) :
    chosen (l.map normSq) v ≤ chosen ((l++k).map normSq) v := by
  induction l generalizing v with
  | nil => exact selectedPos k v
  | cons a l ih =>
    simp only [List.cons_append,List.map_cons,chosen]
    exact add_le_add le_rfl (ih (shift v))

theorem energySum (l : List ℂ) : (l.map normSq).sum = energy l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [energy,ih]

theorem lowerTail (α : ℂ) (unit : normSq α = 1) (small : normSq ((1+α)/2) ≤ 1/4)
    (l : List ℂ) (norm : energy l = 1) (S : Bits → ℝ)
    (chosenBound : ∀ v, chosen (l.map normSq) v ≤ S v)
    (unselected : ∀ j k a, l = j ++ a::k → ∀ v, v j.length = false →
       normSq (run α j v a) ≤ S v) :
    avg l.length (fun v => if S v < τ then 1 else 0) ≤ 1/1000000 := by
  by_cases lots : 32 ≤ (l.map large).count true
  · have h : avg l.length (fun v => if S v < τ then 1 else 0) ≤ avg l.length (missed (l.map large)) := by
      apply avgLe
      intro v
      split
      · rename_i low
        exact (missOne _ _ (squashEq l v ((chosenBound v).trans_lt low)).1).symm.le
      · exact missNonneg _ _
    have p := missProb (l.map large) 0
    rw [Nat.add_zero,List.length_map] at p
    rw [p] at h
    exact h.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) lots).trans (by norm_num))
  let a := energy (l.map squash)
  by_cases light : σ ≤ a
  · let sel := chosen ((l.map squash).map normSq)
    have sm (x : ℝ) (hx : x ∈ (l.map squash).map normSq) : 0 ≤ x ∧ x ≤ τ := by
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
      obtain ⟨z,m',rfl⟩ := List.mem_map.mp m
      unfold squash
      by_cases gt : τ < normSq z
      · rw [show large z = true from decide_eq_true gt]; simp [τ]
      · simpa [large,gt] using And.intro (normSq_nonneg z) (le_of_not_gt gt)
    have h := chosenVariance _ τ sm
    rw [List.length_map,List.length_map,energySum] at h
    have bound := avgLe l.length (f:=fun v => (a/4)^2 * (if S v < τ then 1 else 0))
        (g:=fun v => (sel v - a/2)^2) (by
          intro v
          split
          · rename_i low
            have t : sel v < τ := (selectedPart l v).trans_lt ((chosenBound v).trans_lt low)
            rw [mul_one,← neg_sq (sel v-a/2)]
            apply pow_le_pow_left₀ <;> unfold σ at light <;> unfold τ at t <;> linarith
          · rw [mul_zero];exact sq_nonneg _)
    rw [avgMul] at bound
    have ax : (a/4)^2 * avg l.length (fun v => if S v < τ then 1 else 0) ≤ τ*a/4 := bound.trans h
    unfold σ at light
    unfold τ at ax ⊢
    apply le_of_mul_le_mul_left _ (pow_pos (by linarith : 0 < a/4) 2)
    linarith only [ax,light,mul_le_mul_of_nonneg_left light (show 0 ≤ a by linarith)]
  · have big : ∃ b ∈ l, 1/64 ≤ normSq b := by
      by_contra! smalls
      have e := boundedEnergy l smalls
      have n : (((l.map large).count true):ℝ) < 32 := by exact_mod_cast lt_of_not_ge lots
      unfold σ a at light
      linarith
    obtain ⟨b,mem,p⟩ := big
    obtain ⟨j,k,eq⟩ := List.append_of_mem mem
    have hb := remainder α unit small (j.map squash)
    have hm := avgMore (j.map squash) (k.length+1) α 0 normSq
    rw [hm.symm] at hb
    rw [List.length_map,show j.length+(k.length+1) = l.length by simp [eq]] at hb
    have h := avgLe l.length (f:=fun v => if S v < τ then (1:ℝ) else 0)
      (g:=fun v => 256*normSq (run α (j.map squash) v 0)) (by
        intro v
        split
        · rename_i low
          have select := (chosenBound v).trans_lt low
          rw [eq] at select
          have u : v j.length = false := by
            have pr := (squashEq (j++b::k) v select).1
            have aux : ∀ (a : List ℂ) (w : Bits), miss ((a++b::k).map large) w → w a.length = false := by
              intro a
              induction a with
              | nil =>
                intro w hw
                exact hw.1 (decide_eq_true (show τ < normSq b by unfold τ;linarith))
              | cons x a ih => intro w hw; exact ih (shift w) hw.2
            exact aux j v pr
          have zz := unselected j k b eq v u
          have cmp := (squashEq j v ((prefixChosen j (b::k) v).trans_lt select)).2 α 0
          rw [←cmp]
          have d := runDiff α unit j v b
          have q := normSq_nonneg (run α j v b + run α j v 0)
          rw [normSq_add] at q
          rw [normSq_sub] at d
          unfold τ at low
          linarith only [p,q,d,zz,low]
        · exact mul_nonneg (by norm_num) (normSq_nonneg _))
    rw [avgMul] at h
    have bound : energy (j.map squash) ≤ a := by
      unfold a
      rw [eq,List.map_append,splitEnergy]
      exact le_add_of_nonneg_right (nonneg _ 0).1
    unfold σ at light
    linarith only [h,hb,bound,lt_of_not_ge light]
#print axioms lowerTail
end BitScale.Rotation
