import RotationPositive
namespace BitScale.Rotation
open Complex

noncomputable def work (α : ℂ) (v : Bits) : List ℂ → List ℂ → ℝ
  | _,[] => 0
  | h,b::l => (if v h.length then normSq b else normSq (run α h v b)) + work α v (h++[b]) l

noncomputable def S (α : ℂ) (l t : List ℂ) (v : Bits) :=
  work α v [] l + gains l α v t

theorem workChosen (α : ℂ) (v : Bits) (l h : List ℂ) :
    chosen (l.map normSq) (fun i => v (h.length+i)) ≤ work α v h l := by
  induction l generalizing h with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [work,List.map_cons,chosen]
    apply add_le_add
    · simp only [Nat.add_zero];split;exact le_rfl;exact normSq_nonneg _
    · have f : shift (fun i => v (h.length+i)) = fun i => v ((h++[b]).length+i) := by
        funext i; change v (h.length + (i + 1)) = v ((h++[b]).length+i); rw [List.length_append,List.length_singleton]; exact congrArg v (by omega)
      rw [f];exact ih _

theorem workPos (α : ℂ) (v : Bits) (l h : List ℂ) : 0 ≤ work α v h l :=
  (selectedPos _ _).trans (workChosen _ _ _ _)

theorem workOne (α : ℂ) (v : Bits) (a : ℂ) (l h j : List ℂ) :
    (if v (h++j).length then normSq a else normSq (run α (h++j) v a)) ≤
      work α v h (j++a::l) := by
  induction j generalizing h with
  | nil => simp only [List.nil_append,List.append_nil,work];exact le_add_of_nonneg_right (workPos _ _ _ _)
  | cons b j ih =>
    rw [List.cons_append,work]
    apply le_add_of_nonneg_of_le (by split <;> exact normSq_nonneg _)
    simpa using ih (h++[b])

theorem SgeGain (α : ℂ) (l t : List ℂ) (v : Bits) : gains l α v t ≤ S α l t v :=
  le_add_of_nonneg_left (workPos _ _ _ _)

theorem SgeWork (α : ℂ) (l t : List ℂ) (v : Bits) : work α v [] l ≤ S α l t v := by
  apply le_add_of_nonneg_right
  induction t with
  | nil => exact le_rfl
  | cons b t ih => exact add_nonneg (normSq_nonneg b |> fun _ => normSq_nonneg _) ih

theorem SgeChosen (α : ℂ) (l t : List ℂ) (v : Bits) :
    chosen (l.map normSq) v ≤ S α l t v := by
  apply le_trans _ (SgeWork _ _ _ _)
  simpa using workChosen α v l []

theorem SgeEntry (α : ℂ) (l t j k : List ℂ) (a : ℂ) (e : l = j ++ a::k)
    (v : Bits) (hv : v j.length = false) : normSq (run α j v a) ≤ S α l t v := by
  subst l
  apply le_trans _ (SgeWork _ _ _ _)
  simpa [hv] using workOne α v a k [] j

theorem SgeSuffix (α : ℂ) (l t : List ℂ) (v : Bits) (x : ℂ) (h : x ∈ t) :
    normSq (run α l v x) ≤ S α l t v := by
  apply le_trans _ (SgeGain _ _ _ _)
  induction t with
  | nil => contradiction
  | cons b t ih =>
    rw [gains]
    rcases List.mem_cons.mp h with rfl|m
    · apply le_add_of_nonneg_right
      clear ih h
      induction t with
      | nil => exact le_rfl
      | cons c u ic => rw [gains];exact add_nonneg (normSq_nonneg _) ic
    · exact le_add_of_nonneg_of_le (normSq_nonneg _) (ih m)

theorem absoluteSum (l : List ℂ) (v : Bits) :
    (chosen (l.map (fun x => ‖x‖)) v)^2 ≤ (l.length:ℝ)*chosen (l.map normSq) v := by
  induction l generalizing v with
  | nil => simp [chosen]
  | cons b l ih =>
    simp only [List.map_cons,chosen,List.length_cons,Nat.cast_add,Nat.cast_one]
    have z := ih (shift v)
    have q := selectedPos l (shift v)
    cases hv : v 0
    · simp only [Bool.false_eq_true,↓reduceIte,zero_add];linarith
    · simp only [↓reduceIte]
      rw [normSq_eq_norm_sq]
      by_cases e : l = []
      · subst l; simp [chosen]
      have nn : 0 < (l.length:ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil e)
      apply le_of_mul_le_mul_left _ nn
      linarith only [sq_nonneg ((l.length:ℝ)*‖b‖-chosen (l.map (fun x => ‖x‖)) (shift v)),
        z,mul_le_mul_of_nonneg_left z nn.le]

theorem runBound (α : ℂ) (unit : normSq α = 1) (l : List ℂ) (v : Bits) :
    normSq (run α l v 0) ≤ 4*l.length*chosen (l.map normSq) v := by
  have u : ‖α‖ = 1 := by rw [normSq_eq_norm_sq] at unit; nlinarith [norm_nonneg α]
  have aux : ‖run α l v 0‖ ≤ 2*chosen (l.map (fun x => ‖x‖)) v := by
    induction l generalizing v with
    | nil => simp [chosen,run]
    | cons x l ih =>
      rw [run,List.map_cons,chosen]
      cases hv : v 0
      · simpa using ih (shift v)
      · simp only [↓reduceIte]
        apply (norm_add_le _ _).trans
        rw [norm_mul,u,one_mul]
        linarith only [norm_sub_le (run α l (shift v) 0) x,ih (shift v)]
  rw [normSq_eq_norm_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) aux 2,absoluteSum l v]

theorem inverse (α : ℂ) (unit : normSq α = 1) (l t : List ℂ) (v : Bits)
    (b : ℝ) (p : 1 ≤ b) (size : ((l++t).length:ℝ) ≤ b) :
    energy (l++t) ≤ 10*b^2*S α l t v := by
  have pos := (selectedPos _ _).trans (SgeChosen α l t v)
  have ux (x : ℂ) (hx : x ∈ l++t) : normSq x ≤ 10*b*S α l t v := by
    have basic (j : List ℂ) (vj : j.length ≤ l.length)
        (sj : chosen (j.map normSq) v ≤ S α l t v)
        (wx : normSq (run α j v x) ≤ S α l t v) :
        normSq x ≤ 10*b*S α l t v := by
      have len : (j.length:ℝ) ≤ b := (show (j.length:ℝ) ≤ (l++t).length by
        exact_mod_cast (show j.length ≤ (l++t).length by simp;omega)).trans size
      have ub := (runBound α unit j v).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left len (by norm_num)) sj
          (selectedPos _ _) (by linarith))
      have z := normSq_nonneg (run α j v x + run α j v 0)
      have g := runDiff α unit j v x
      rw [normSq_sub] at g
      rw [normSq_add] at z
      linarith only [g,z,ub,wx,mul_le_mul_of_nonneg_right p pos]
    rcases List.mem_append.mp hx with m|m
    · obtain ⟨j,k,e⟩ := List.append_of_mem m
      cases hv : v j.length
      · refine basic j (by rw [e];simp) ?_ (SgeEntry α l t j k x e v hv)
        exact (prefixChosen j (x::k) v).trans (by rw [← e];exact SgeChosen _ _ _ _)
      · have g := workOne α v x k [] j
        simp only [List.nil_append,hv,↓reduceIte,←e] at g
        have h := g.trans (SgeWork α l t v)
        linarith only [h,pos,mul_le_mul_of_nonneg_right p pos]
    · exact basic l le_rfl (SgeChosen _ _ _ _) (SgeSuffix _ _ _ _ _ m)
  have a := List.sum_le_length_nsmul ((l++t).map normSq) (10*b*S α l t v) (by
    intro x h;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h;exact ux x hx)
  rw [List.length_map,nsmul_eq_mul,energySum] at a
  linarith only [a,mul_le_mul_of_nonneg_right size
    (show 0 ≤ 10*b*S α l t v by exact mul_nonneg (by linarith) pos)]

#print axioms inverse
end BitScale.Rotation
