import MinorCore
import MinorStrip

namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {q : ℕ}

def prev (j : Square q) (h : 0 < j.1.val) : Square q :=
  (⟨j.1.val-1,by omega⟩,j.2)
def follow (j : Square q) (h : j.1.val+1 < q) : Square q :=
  (⟨j.1.val+1,h⟩,j.2)
def T (q : ℕ) : Matrix (Square q) (Square q) ℂ :=
  Matrix.of fun i j => if i.2 = j.2 ∧ i.1.val ≤ j.1.val then 1 else 0
def U (q : ℕ) : Matrix (Square q) (Square q) ℂ :=
  Matrix.of fun i j => (if i = j then 1 else 0) -
    (if h : 0 < j.1.val then (if i = prev j h then 1 else 0) else 0)

theorem rightDiff {I : Type} (A : Matrix I (Square q) ℂ) (i : I) (j : Square q) :
    (A * U q) i j = A i j - if h : 0 < j.1.val then A i (prev j h) else 0 := by
  by_cases g : 0 < j.1.val <;> simp [Matrix.mul_apply,U,g,_root_.mul_sub,mul_ite,sum_sub_distrib]

theorem TU (q : ℕ) : T q * U q = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [rightDiff]
  by_cases hx : x = y
  · subst y
    by_cases eq : i = j
    · subst j
      by_cases h : 0 < i.val
      · have g : ¬ i.val ≤ i.val-1 := by omega
        simp [T,prev,h]; exact Nat.sub_lt h (by decide)
      · simp [T,h]
    · by_cases h : 0 < j.val
      · by_cases lt : i.val ≤ j.val
        · have g : i.val ≤ j.val-1 := by omega
          simp [T,h,prev,eq]; rw [ite_eq_left (show i ≤ j from lt),ite_eq_left (show i ≤ ⟨j.val-1,by omega⟩ from g),sub_self]
        · have g : ¬ i.val ≤ j.val-1 := by omega
          simp [T,h,prev,eq]; rw [ite_eq_right (show ¬i ≤ j from lt),ite_eq_right (show ¬i ≤ ⟨j.val-1,by omega⟩ from g),sub_self]
      · have g : ¬ i.val ≤ j.val := by omega
        simp [T,h,g,eq,Matrix.one_apply] <;> omega
  · by_cases h : 0 < j.val <;> simp [T,h,hx,prev,Matrix.one_apply]

theorem UT (q : ℕ) : U q * T q = 1 := by
  exact mul_eq_one_comm.mp (TU q)

theorem colSparse (q : ℕ) (j : Square q) : ∑ i, ‖U q i j‖^2 ≤ 2 := by
  by_cases h : 0 < j.1.val
  · have f (i) : ‖U q i j‖^2 ≤
        (if i = j then (1:ℝ) else 0) + (if i = prev j h then 1 else 0) := by
      unfold U
      simp only [of_apply,dite_eq_left h]
      split <;> split <;> norm_num
    have z := sum_le_sum (s:=univ) (fun i _ => f i)
    simp [sum_add_distrib] at z; linarith
  · have f (i) : ‖U q i j‖^2 = (if i = j then (1:ℝ) else 0) := by
      by_cases eq : i = j <;> simp [U,h,eq]
    simp [f]

theorem volPrefix (q : ℕ) : vol (T q) ≤ vol (U q) := by
  have p := TU q
  let Z : Matrix (Square q) (Square q) ℤ :=
    Matrix.of fun i j => (if i = j then 1 else 0) -
      (if h : 0 < j.1.val then (if i = prev j h then 1 else 0) else 0)
  have cast : (Z.det : ℂ) = (U q).det := by
    have eq : (Int.castRingHom ℂ).mapMatrix Z = U q := by
      ext i j
      by_cases g : 0 < j.1.val <;> simp [Z,U,g,apply_ite Int.cast]
    exact ((Int.castRingHom ℂ).map_det Z).trans (congrArg det eq)
  have nz : Z.det ≠ 0 := by
    intro e
    have a := congrArg det p
    rw [det_mul,det_one,←cast,e,Int.cast_zero,mul_zero] at a
    exact zero_ne_one a
  have lower : 1 ≤ ‖(U q).det‖ := by
    rw [←cast,Complex.norm_intCast]; exact_mod_cast Int.one_le_abs nz
  have id : (U q)ᴴ * (1 + (T q)ᴴ * T q) * U q = 1 + (U q)ᴴ * U q := by
    rw [mul_add,mul_one,add_mul,←Matrix.mul_assoc (U q)ᴴ,Matrix.mul_assoc _ (T q) _,p,
      Matrix.mul_one,←conjTranspose_mul,p,conjTranspose_one,add_comm]
  unfold vol
  rw [←id,det_mul,det_mul,det_conjTranspose,norm_mul,norm_mul,norm_star]
  have t := mul_le_mul_of_nonneg_left lower (show 0 ≤ ‖(1 + (T q)ᴴ * T q).det‖ by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ lower (n:=2)) (norm_nonneg (1 + (T q)ᴴ * T q).det)]
end
end BitScale.Minor

namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {q : ℕ}

def D (π : Equiv.Perm (Fin q)) : Matrix (Grid q) (Square q) ℂ :=
  Matrix.of fun p c => if c.1.val = 0 then A π p c else 0

theorem normA (π : Equiv.Perm (Fin q)) (p : Grid q) (c : Square q) :
    ‖A π p c‖ ≤ 1 := by unfold A; rw [of_apply]; split <;> simp

theorem normR (π : Equiv.Perm (Fin q)) (p : Grid q) (c : Square q) :
    ‖R π p c‖ ≤ 1 := by
  unfold R; rw [of_apply]
  split
  · unfold A; simp only [of_apply]; split <;> split <;> simp
  · simp

theorem diffIdentity (π : Equiv.Perm (Fin q)) : A π * U q = D π + -R π := by
  ext p c
  rw [rightDiff]
  by_cases z : 0 < c.1.val
  · simp [D,R,prev,z,Nat.ne_of_gt z]
  · simp [D,R,z, Nat.eq_zero_of_not_pos z]

theorem firstCols (π : Equiv.Perm (Fin q)) :
    logvol (D π) ≤ q * log (1 + (Grid q |> Fintype.card : ℝ)) := by
  have h (c : Square q) : ∑ i, ‖D π i c‖^2 ≤
      if c.1.val = 0 then (Fintype.card (Grid q) : ℝ) else 0 := by
    by_cases e : c.1.val = 0
    · have bound := sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀
        (norm_nonneg _) (normA π i c) 2)
      simpa [D,e] using bound
    · simp [D,e]
  apply (logColumn _ _ h).trans
  cases q with
  | zero => simp
  | succ n =>
    have eq (d : Fin (n+1)) :
        log (1 + if d.val = 0 then (Fintype.card (Grid (n+1)) : ℝ) else 0) =
        if d = 0 then log (1 + (Fintype.card (Grid (n+1)) : ℝ)) else 0 := by
      by_cases e : d = 0
      · simp [e]
      · have z : d.val ≠ 0 := fun z => e (Fin.ext z)
        simp [z,e]
    rw [Fintype.sum_prod_type]
    simp only [eq]
    simp [mul_ite]

theorem recoverVolume (π : Equiv.Perm (Fin q)) :
    logvol (A π) ≤ logvol (R π) + (q:ℝ)^2 * log 3 +
      q * log (1 + (Fintype.card (Grid q) : ℝ)) := by
  have tu : logvol (T q) ≤ (q:ℝ)^2 * log 3 := by
    have b := logUniform (U q) 2 (colSparse q)
    have c : logvol (T q) ≤ logvol (U q) :=
      log_le_log (zero_lt_one.trans_le (atLeastOne _)) (volPrefix q)
    apply c.trans
    simpa [Square,pow_two,show (1:ℝ)+2 = 3 by norm_num] using b
  have d := logMul (A π*U q) (T q)
  rw [Matrix.mul_assoc,UT,Matrix.mul_one,diffIdentity] at d
  have s := logSplit (D π) (-R π) (by
    intro j
    by_cases p : 0 < j.1.val
    · left; intro i; simp [D,Nat.ne_of_gt p]
    · right; intro i; simp [R,p])
  have same : logvol (-R π) = logvol (R π) := by
    simp [logvol,vol]
  linarith only [d,s,same,firstCols π,tu]
#print axioms recoverVolume
end
end BitScale.Minor
