import MinorTransfer
namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {q : ℕ}
def L (q : ℕ) : Matrix (Square q) (Grid q) ℂ :=
  Matrix.of fun i p =>
    (if i.1.val+1 = p.1.val ∧ i.2.val = p.2.val%q then 1 else 0) -
    (if i.1.val = p.1.val ∧ i.2.val = (p.2.val+1)%q then 1 else 0)

theorem foldBound (q : ℕ) : logvol (L q) ≤ (Fintype.card (Grid q):ℝ)*log 3 := by
  rw [show (3:ℝ) = 1+2 by norm_num];apply logUniform _ 2
  intro p
  let X := fun i : Square q => i.1.val+1 = p.1.val ∧ i.2.val = p.2.val%q
  let Y := fun i : Square q => i.1.val = p.1.val ∧ i.2.val = (p.2.val+1)%q
  have b (i : Square q) : ‖L q i p‖^2 ≤ (if X i then (1:ℝ) else 0) + (if Y i then 1 else 0) := by
    unfold L X Y
    simp only [Matrix.of_apply]
    split <;> split <;> norm_num
  have x : (univ.filter X).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,v⟩ := (mem_filter.mp hi).2
    obtain ⟨u',v'⟩ := (mem_filter.mp hj).2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (v.trans v'.symm))
  have y : (univ.filter Y).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,v⟩ := (mem_filter.mp hi).2
    obtain ⟨u',v'⟩ := (mem_filter.mp hj).2
    exact Prod.ext (Fin.ext (u.trans u'.symm)) (Fin.ext (v.trans v'.symm))
  apply (sum_le_sum (s:=univ) (fun i _ => b i)).trans
  rw [sum_add_distrib,sum_boole,sum_boole]
  exact_mod_cast (show (univ.filter X).card + (univ.filter Y).card ≤ 2 by omega)

def Fourier (z : Fin q → ℂ) : Matrix (Square q) (Square q) ℂ :=
  Matrix.of fun i j => if i.1=j.1 then (z i.2)^j.2.val else 0

theorem F_bound (π : Equiv.Perm (Fin q)) (t d : ℕ) : F π t d ≤ q := by
  simpa [F] using card_le_univ ((univ : Finset (Fin q)).filter fun j => j.val < t ∧ (π j).val < d)

def spot (π : Equiv.Perm (Fin q)) (c : Square q) (t : Fin (q+1)) : Fin (2*q) :=
  ⟨c.2.val + F π t.val c.1.val,by have := F_bound π t.val c.1.val; omega⟩

theorem sumFold (π : Equiv.Perm (Fin q)) (i c : Square q) :
    (L q * A π) i c =
    (if i.2.val = (c.2.val + F π (i.1.val+1) c.1.val)%q then 1 else 0) -
    (if i.2.val = (c.2.val + F π i.1.val c.1.val + 1)%q then 1 else 0) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have collapse (t : Fin (q+1)) :
      (∑ y, L q i (t,y)*A π (t,y) c) = L q i (t,spot π c t) := by
    rw [sum_eq_single (spot π c t)]
    · simp [A,spot]
    · intro y _ ne
      have h : y.val ≠ c.2.val + F π t.val c.1.val := fun e => ne (Fin.ext e)
      simp [A,h]
    · simp
  simp_rw [collapse]
  simp only [L,spot,Matrix.of_apply,Fin.val_inj,sum_sub_distrib]
  have first (t : Fin (q+1)) : i.1.val+1=t.val ↔ t=i.1.succ := by
    rw [← Fin.val_inj];simp [eq_comm]
  have second (t : Fin (q+1)) : i.1.val=t.val ↔ t=i.1.castSucc := by
    rw [← Fin.val_inj];simp [eq_comm]
  simp only [first,second,ite_and,Finset.sum_ite_eq',mem_univ,↓reduceIte,Fin.val_succ,Fin.coe_castSucc]

theorem cyclicPow {z : ℂ} (hz : z^q=1) (n : ℕ) : z^(n%q) = z^n := by
  conv_rhs => rw [←Nat.mod_add_div n q,pow_add,pow_mul,hz,one_pow,mul_one]

theorem leftAct (π : Equiv.Perm (Fin q)) (z : Fin q → ℂ) (hz : ∀ i, z i ^ q = 1)
    (r c : Square q) :
    (Fourier z * (L q * A π)) r c = phase π (z r.2) r.1 c.1 * z r.2 ^ c.2.val := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single r.1]
  · simp only [Fourier,Matrix.of_apply,↓reduceIte,sumFold,_root_.mul_sub,mul_ite,mul_one,mul_zero,
      sum_sub_distrib]
    have shift (n : ℕ) :
        (∑ i : Fin q, if i.val = n%q then z r.2 ^ i.val else 0) = z r.2 ^ n := by
      let j : Fin q := ⟨n%q,Nat.mod_lt _ (Nat.zero_lt_of_lt r.1.isLt)⟩
      rw [sum_eq_single j]
      · simp [j,cyclicPow (hz _)]
      · intro i _ e
        exact ite_eq_right fun h => e (Fin.ext h)
      · simp
    rw [shift,shift]
    simp only [phase,Matrix.of_apply,pow_add,pow_one]
    ring
  · intro t _ ne; simp [Fourier,Ne.symm ne]
  · simp

theorem diagonalize (π : Equiv.Perm (Fin q)) (z : Fin q → ℂ) (hz : ∀ i, z i ^ q = 1) :
    Fourier z * (L q * A π) = blockDiagonal (fun j => phase π (z j)) * Fourier z := by
  ext r c
  rw [leftAct π z hz,Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single c.1]
  · simp [Fourier,Matrix.blockDiagonal_apply,ite_mul]
  · intro t _ ne; simp [Fourier,ne]
  · simp
end
end BitScale.Minor
