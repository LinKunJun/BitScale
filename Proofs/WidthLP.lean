import WidthDet
import Review
namespace BitScale.Width
open Matrix
variable {n : ℕ} {ι : Type} [Fintype ι]
def Admitted (a : ι → Row n) (r : Row n) := (∃ j, r = a j) ∨ (∃ i, r = unitRow i)

theorem selectedBasis (a : ι → Row n) (b : ι → ℤ)
    (bits : ∀ i, b i = 0 ∨ b i = 1)
    (ex : ∃ x, feasible a b x) (k : ℕ) (hk : k ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (x : Point n),
      feasible a b x ∧ A.det ≠ 0 ∧
      (∀ i, Admitted a (A i) ∧ (d i = 0 ∨ d i = 1)) ∧
      (∀ i : Fin n, i.val < k → eval x (A i) = d i) := by
  induction k with
  | zero =>
    obtain ⟨x,h⟩ := ex
    refine ⟨1,fun _ => 0,x,h,by simp,?_,by simp⟩
    exact fun i => ⟨.inr ⟨i,by funext j; exact Matrix.one_apply (i:=i) (j:=j)⟩,.inl rfl⟩
  | succ k ih =>
    obtain ⟨A,d,x,h,nz,size,fixed⟩ := ih (by omega)
    let i : Fin n := ⟨k,hk⟩
    obtain ⟨v,dir⟩ := direction A i
    have active : eval v (A i) ≠ 0 := by rw [dir,updateRow_eq_self]; exact_mod_cast nz
    obtain ⟨t,u,c,ok,nu,eq,kind⟩ := move a b x v (A i) h active
    refine ⟨A.updateRow i u, Function.update d i c,fun j => x j+t*v j,ok,?_,?_,?_⟩
    · rw [dir] at nu
      exact_mod_cast nu
    · intro j
      by_cases e : j = i
      · subst j
        rw [updateRow_self,Function.update_self]
        rcases kind with ⟨rfl,rfl⟩|⟨z,rfl,rfl⟩
        · exact ⟨(size i).1,.inl rfl⟩
        · exact ⟨.inl ⟨z,rfl⟩,bits z⟩
      · simp only [updateRow_ne e,Function.update_of_ne e]
        exact size j
    · intro j hj
      by_cases e : j = i
      · subst j; rw [updateRow_self,Function.update_self]; exact eq
      · have z : eval v (A j) = 0 := by
          rw [dir,det_updateRow_eq_zero e]; simp
        rw [updateRow_ne e,Function.update_of_ne e,line,z,mul_zero,add_zero]
        exact fixed j (by have ne : j.val ≠ k := fun he => e (Fin.ext he); omega)

def MinorBound (a : ι → Row n) (B : ℤ) :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
    (∀ i, Admitted a (A i) ∧ (d i = 0 ∨ d i = 1)) →
    ∀ j, |(A.updateCol j d).det| ≤ B

theorem realize {a : ι → Row n} {B : ℤ} (b : ι → ℤ)
    (bits : ∀ i, b i = 0 ∨ b i = 1)
    (ex : ∃ x, feasible a b x) (bound : MinorBound a B) :
    ∃ z : Row n, (∀ j, |z j| ≤ B) ∧ ∀ i, b i ≤ ∑ j, z j * a i j := by
  obtain ⟨A,d,x,h,nz,size,fixed⟩ := selectedBasis a b bits ex n le_rfl
  have m := bound A d size
  have id (j : Fin n) : ((A.updateCol j d).det : ℝ) = x j * (A.det : ℝ) := by
    rw [castDet,castDet]
    let M := A.map (fun v => (v:ℝ))
    have e : (A.updateCol j d).map (fun a => (a:ℝ)) =
        M.updateCol j (fun i => ∑ l, x l • M i l) := by
      ext i l
      simp only [M,map_apply,updateCol_apply,smul_eq_mul]
      split
      · exact (fixed i i.isLt).symm
      · rfl
    rw [e]
    exact det_updateCol_sum M j x
  have claim : ∃ (z : Fin n → ℤ) (k : ℤ), 1 ≤ k ∧
      ∀ j, |z j| ≤ B ∧ (z j : ℝ) = (k:ℝ) * x j := by
    by_cases pos : 0 < A.det
    · exact ⟨fun j => (A.updateCol j d).det,A.det,by omega,
        fun j => ⟨m j,(id j).trans (mul_comm _ _)⟩⟩
    · refine ⟨fun j => -(A.updateCol j d).det,-A.det,by omega,fun j => ⟨?_,?_⟩⟩
      · rw [abs_neg]; exact m j
      · simp only [Int.cast_neg,id,mul_neg,mul_comm]
  obtain ⟨z,k,hk,eq⟩ := claim
  refine ⟨z,fun j => (eq j).1,fun i => ?_⟩
  have e : ((∑ j, z j * a i j : ℤ):ℝ) = (k:ℝ) * eval x (a i) := by
    rw [Int.cast_sum,eval,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [Int.cast_mul,(eq j).2,mul_assoc])
  have p : (1:ℝ) ≤ k := by exact_mod_cast hk
  have q : (0:ℝ) ≤ b i := by rcases bits i with t|t <;> simp [t]
  have r := mul_le_mul_of_nonneg_right p (q.trans (h i))
  have win : (b i:ℝ) ≤ ((∑ j, z j * a i j : ℤ):ℝ) := by rw [e]; linarith [h i]
  exact_mod_cast win

theorem signRecovery (r : ι → Row n) (x : Point n) {B : ℤ}
    (bound : MinorBound (fun i : ι × Bool => if i.2 then r i.1 else -r i.1) B) :
    ∃ z : Row n, (∀ j, |z j| ≤ B) ∧
      ∀ i, (0 ≤ eval x (r i) ↔ 0 ≤ ∑ j, z j*r i j) ∧
        (eval x (r i) = 0 ↔ (∑ j, z j*r i j) = 0) := by
  let R := fun i : ι × Bool => if i.2 then r i.1 else -r i.1
  let S := {i : ι × Bool // 0 ≤ eval x (R i)}
  let A := fun i : S => R i.val
  let b := fun i : S => if 0 < eval x (A i) then (1:ℤ) else 0
  have bd : MinorBound A B := by
    intro M d h
    apply bound M d
    intro i
    refine ⟨?_,(h i).2⟩
    rcases (h i).1 with ⟨k,e⟩|e
    · exact .inl ⟨k.val,e⟩
    · exact .inr e
  obtain ⟨z,size,h⟩ := realize b (by intro i; unfold b; split <;> simp)
    (normalize A x (fun i => i.property)) bd
  have step (i : ι × Bool) (ok : 0 ≤ eval x (R i)) :
      (if 0 < eval x (R i) then (1:ℤ) else 0) ≤ ∑ j, z j * R i j := h ⟨i,ok⟩
  refine ⟨z,size,fun i => ?_⟩
  have p := step (i,true)
  have q := step (i,false)
  have neg : eval x (-r i) = -eval x (r i) := by simp [eval,Finset.sum_neg_distrib]
  simp only [R,Bool.false_eq_true,↓reduceIte,neg,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib] at p q
  rcases lt_trichotomy (eval x (r i)) 0 with e|e|e
  · have g := q (neg_nonneg.mpr e.le)
    rw [ite_eq_left (neg_pos.mpr e)] at g
    simp [not_le.mpr e,e.ne,show ¬ 0 ≤ (∑ j,z j*r i j) by omega,
      show (∑ j,z j*r i j) ≠ 0 by omega]
  · simp [e] at p q
    simp [e,le_antisymm q p]
  · have g := p e.le
    rw [ite_eq_left e] at g
    simp [e.le,e.ne',show 0 ≤ (∑ j,z j*r i j) by omega,
      show (∑ j,z j*r i j) ≠ 0 by omega]
#print axioms signRecovery
end BitScale.Width
