import RotationLinear
import OccStep
import BlockTriParent

namespace BitScale.Rotation
open Complex BitScale.Minor Finset
noncomputable section
variable {X : Type}

def cutoff (n : ℕ) (v : Bits) : Bits := fun i => if i < n then v i else false

theorem runSame (α : ℂ) (l : List ℂ) (v w : Bits) (h : ∀ i < l.length, v i = w i) (z : ℂ) :
    run α l v z = run α l w z := by
  induction l generalizing v w with
  | nil => rfl
  | cons a l ih =>
    rw [run,run,h 0 (by simp)]
    rw [ih (shift v) (shift w) (fun i hi => h (i+1) (by simp;omega))]

theorem runZero (α : ℂ) (l : List ℂ) (v : Bits) (h : ∀ i, v i = false) (z : ℂ) :
    run α l v z = z := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => simp [run,h,ih (shift v) (fun i => h _)]

theorem runApp (α : ℂ) (l t : List ℂ) (v : Bits) (z : ℂ) :
    run α (l++t) v z = run α l v (run α t (fun i => v (l.length+i)) z) := by
  induction l generalizing v with
  | nil => simp [run]
  | cons a l ih =>
    have e : (fun i => shift v (l.length+i)) = (fun i => v ((a::l).length+i)) := by
      funext i;unfold shift;exact congrArg v (by simp only [List.length_cons];omega)
    simp only [List.cons_append,run,ih,e]

def Rotates (α : ℂ) (n : ℕ) (L : List X) (B : X → ℂ) (Y : Bits → X → ℂ) : Prop :=
  ∀ (a : X) (l t : List X), L = l++a::t → ∀ v,
     Y v a = if cutoff n v l.length then B a else run α (l.map B) (cutoff n v) (B a)

theorem rowEnergy (α : ℂ) (l t : List X) (B : X → ℂ) (Y : Bits → X → ℂ)
    (e : Rotates α l.length (l++t) B Y) (v : Bits) :
    (((l++t).map fun i => ‖Y v i‖^2)).sum = S α (l.map B) (t.map B) v := by
  have pre (r p : List X) (eq : l = p++r) :
      (r.map (fun i => ‖Y v i‖^2)).sum = work α v (p.map B) (r.map B) := by
    induction r generalizing p with
    | nil => rfl
    | cons a r ih =>
      have ne : p.length < l.length := by rw [eq];simp
      have step := e a p (r++t) (by simp [eq,List.append_assoc]) v
      rw [runSame α _ (cutoff l.length v) v (by
        intro i hi
        rw [List.length_map] at hi
        simp [cutoff,hi.trans ne]),show cutoff l.length v p.length = v p.length by simp [cutoff,ne]] at step
      have sub := ih (p++[a]) (by simp [eq,List.append_assoc])
      rw [List.map_cons,List.sum_cons,List.map_cons,work,List.length_map,sub,List.map_append,step]
      simp only [List.map_cons,List.map_nil]
      split <;> simp [Complex.sq_norm]
  have tail (r p : List X) (eq : t = p++r) :
      (r.map (fun i => ‖Y v i‖^2)).sum = gains (l.map B) α v (r.map B) := by
    induction r generalizing p with
    | nil => rfl
    | cons a r ih =>
      have step := e a (l++p) r (by simp [eq,List.append_assoc]) v
      have sub := ih (p++[a]) (by simp [eq,List.append_assoc])
      rw [show cutoff l.length v (l++p).length = false by simp [cutoff],
        List.map_append,runApp,runZero α (p.map B) (fun i => cutoff l.length v ((l.map B).length+i)) (by intro i; simp [cutoff]),runSame α (l.map B) (cutoff l.length v) v (by
          intro i hi; simp at hi; simp [cutoff,hi])] at step
      rw [List.map_cons,List.sum_cons,List.map_cons,gains,sub,step]
      simp [Complex.sq_norm]
  rw [List.map_append,List.sum_append,pre _ [] (by simp),tail _ [] (by simp)]
  rfl

def Differs (L : List X) (B : X → ℂ) (W : X → ℂ) (wt : X → ℝ) : Prop :=
  ∀ (a : X) (l t : List X), L = l++a::t →
     ‖W a‖^2 = wt a * normSq (B a - ((l.map B).getLast?.getD 0))

theorem diffEnergy (L r h t : List X) (B W : X → ℂ) (wt : X → ℝ)
    (eq : L=h++r++t) (e : Differs L B W wt)
    (c : ℝ) (weight : ∀ i ∈ r, wt i=c) :
    (r.map fun i => ‖W i‖^2).sum = c*gap ((h.map B).getLast?.getD 0) (r.map B) := by
  induction r generalizing h with
  | nil => simp [gap]
  | cons a r ih =>
    have one := e a h (r++t) (by simp [eq,List.append_assoc])
    have rest := ih (h++[a]) (by simp [eq,List.append_assoc])
      (by intro i hi;exact weight i (by simp [hi]))
    rw [List.map_cons,List.sum_cons,one,weight a (by simp),List.map_cons,gap,mul_add,rest]
    simp

theorem weightEnergy (l t : List X) (B W : X → ℂ) (wt : X → ℝ)
    (e : Differs (l++t) B W wt) (b : ℝ)
    (p : ∀ i ∈ l, wt i = Real.exp (Real.log b/4000))
    (q : ∀ i ∈ t, wt i = (b^3)⁻¹) :
    ((l++t).map fun i => ‖W i‖^2).sum = Occ.rotatedTarget (l.map B) (t.map B) b := by
  rw [List.map_append,List.sum_append,diffEnergy _ l [] t _ _ _ (by simp) e _ p,
    diffEnergy _ t l [] _ _ _ (by simp) e _ q]
  simp [Occ.rotatedTarget,div_eq_mul_inv,mul_comm]

#print axioms rowEnergy
#print axioms weightEnergy
end
end BitScale.Rotation
