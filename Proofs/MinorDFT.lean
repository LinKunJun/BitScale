import MinorFold
namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {q : ℕ}

theorem orthogonal (z : Fin q → ℂ) (hz : ∀ i, z i ^ q = 1)
    (hu : ∀ i, ‖z i‖ = 1) (inj : Function.Injective z) (i j : Fin q) :
    (∑ t : Fin q, z i ^ t.val * star (z j ^ t.val)) = if i=j then (q:ℂ) else 0 := by
  have un (i : Fin q) : z i * star (z i) = 1 := by
    rw [show star (z i) = (starRingEnd ℂ) (z i) from rfl,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,hu]; simp
  have h (t : Fin q) : z i ^ t.val * star (z j ^ t.val) = (z i * star (z j)) ^ t.val := by
    rw [star_pow,mul_pow]
  simp only [h]
  by_cases eq : i=j
  · subst j; simp only [un];simp
  · have ne : z i * star (z j) ≠ 1 := by
      intro e
      apply eq
      apply inj
      have k := un j
      calc
        _ = z i * (z j * star (z j)) := by rw [k,mul_one]
        _ = z j * (z i * star (z j)) := by ring
        _ = _ := by rw [e,mul_one]
    have sp : star (z j) ^ q = 1 := by rw [←star_pow,hz,star_one]
    rw [ite_eq_right eq,Fin.sum_univ_eq_sum_range (fun n => (z i * star (z j)) ^ n),geom_sum_eq ne,
      mul_pow,hz,sp];simp

theorem unit (z : Fin q → ℂ) (hz : ∀ i, z i ^ q = 1)
    (hu : ∀ i, ‖z i‖ = 1) (inj : Function.Injective z) :
    Fourier z * (Fourier z)ᴴ = (q:ℂ) • (1 : Matrix (Square q) (Square q) ℂ) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single a]
  · by_cases h : a = b
    · subst b
      simp only [Fourier,Matrix.of_apply,Matrix.conjTranspose_apply,↓reduceIte]
      rw [orthogonal z hz hu inj i j]
      by_cases eq : i=j <;> simp [Matrix.one_apply,eq]
    · simp [Fourier,Matrix.one_apply,h,Ne.symm h]
  · intro t _ ne; simp [Fourier,Ne.symm ne]
  · simp

theorem productGram {I : Type} [Fintype I] [DecidableEq I]
    (D Q Y : Matrix I I ℂ) (q : ℂ) (hq : q ≠ 0)
    (un : D * Dᴴ = q • (1 : Matrix I I ℂ))
    (diag : D * Q = Y * D) : vol Q = vol Y := by
  have inv : D * (q⁻¹ • Dᴴ) = 1 := by rw [Matrix.mul_smul,un,inv_smul_smul₀ hq]
  have ne : D.det ≠ 0 := by
    intro e
    have t := congrArg det inv
    rw [det_mul,e,zero_mul,det_one] at t
    exact zero_ne_one t
  have un' : Dᴴ * D = q • (1 : Matrix I I ℂ) := by
    have t := mul_eq_one_comm.mp inv
    rw [Matrix.smul_mul] at t
    rw [←t,smul_inv_smul₀ hq]
  have mv : D * Qᴴ = Yᴴ * D := by
    have t := congrArg Matrix.conjTranspose diag
    rw [conjTranspose_mul,conjTranspose_mul] at t
    have r := congrArg (fun K => D*K*D) t
    rw [←Matrix.mul_assoc D Qᴴ Dᴴ,Matrix.mul_assoc (D*Qᴴ) Dᴴ D,
       ←Matrix.mul_assoc D Dᴴ Yᴴ,un,un',Matrix.mul_smul,Matrix.mul_one,
       Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul] at r
    exact smul_right_injective _ hq r
  have c : D * (1 + Qᴴ * Q) = (1 + Yᴴ * Y) * D := by
    rw [Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc,mv,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_assoc,diag,Matrix.mul_assoc]
  have h := congrArg det c
  rw [det_mul,det_mul,mul_comm _ D.det] at h
  unfold vol
  rw [mul_left_cancel₀ ne h]

theorem gramBlocks (q : ℕ) (M : Fin q → Matrix (Fin q) (Fin q) ℂ) :
    logvol (blockDiagonal M) = ∑ k, logvol (M k) := by
  let N := fun i => (1 + (M i)ᴴ * M i)
  have eq : 1 + (blockDiagonal M)ᴴ * blockDiagonal M = blockDiagonal N := by
    rw [blockDiagonal_conjTranspose,←blockDiagonal_mul]
    change _ = blockDiagonal ((1 : Fin q → Matrix (Fin q) (Fin q) ℂ) +
      (fun i => (M i)ᴴ * M i))
    rw [blockDiagonal_add,blockDiagonal_one]
  unfold logvol vol
  rw [eq,det_blockDiagonal,norm_prod,log_prod]
  · intro i _
    exact (lt_of_lt_of_le zero_lt_one (atLeastOne (M i))).ne'

theorem frequency (π : Equiv.Perm (Fin q)) (z : Fin q → ℂ) (hq : 0 < q)
    (hz : ∀ i, z i ^ q = 1) (hu : ∀ i, ‖z i‖ = 1) (inj : Function.Injective z) :
    logvol (L q * A π) = ∑ k, logvol (phase π (z k)) := by
  rw [←gramBlocks q (fun k => phase π (z k))]
  exact congrArg Real.log (productGram _ _ _ (q:ℂ) (by exact_mod_cast hq.ne')
    (unit z hz hu inj) (diagonalize π z hz))
#print axioms frequency
end
end BitScale.Minor
