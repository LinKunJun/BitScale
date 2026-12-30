import InterpolationRate
import SamplingChoice

namespace BitScale.Interpolation
open Real
noncomputable section
def overhead (δ : ℝ) := 1000-log δ
def inverse (d : ℕ) (A : ℝ) := ((4:ℝ)*32^d)^2*A

theorem layerBound {A δ : ℝ} {d R : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ A)
    (ca : A ≤ 78*d) (hp : 0 < δ) (hu : δ < 1)
    (layers : R = ⌊4/((1/inverse d A)^2*δ)⌋₊+1) :
    1 ≤ R ∧ log R ≤ overhead δ*d ∧
      log (8/((1/inverse d A)^2*δ)) ≤ overhead δ*d := by
  let M := inverse d A
  have mp : 1 ≤ M := by
    apply one_le_mul_of_one_le_of_one_le _ ha
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
  have pm := zero_lt_one.trans_le mp
  have pd : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ap := zero_lt_one.trans_le ha
  have l : log M ≤ 150*d := by
    unfold M inverse
    rw [log_mul (by positivity) ap.ne',log_pow,log_mul (by positivity) (by positivity),log_pow]
    norm_num
    linarith only [ca,pd,log_le_sub_one_of_pos ap,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)) (Nat.cast_nonneg d)]
  let a := (1/M)^2*δ
  have pa : 0 < a := by unfold a; positivity
  have sm : a ≤ 1 := by
    have g : 1/M ≤ 1 := (div_le_one pm).mpr mp
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1/M) g 2
    exact (mul_le_mul_of_nonneg_right h hp.le).trans (by simpa using hu.le)
  have rp : 1 ≤ R := by rw [layers];omega
  have r : (R:ℝ) ≤ 8/a := by
    rw [layers,Nat.cast_add,Nat.cast_one]
    have t := Nat.floor_le (by positivity : 0 ≤ 4/a)
    change (↑⌊4/a⌋₊:ℝ) + 1 ≤ 8/a
    apply (le_div_iff₀ pa).mpr
    linarith only [(le_div_iff₀ pa).mp t,sm,pa]
  have b : log (8/a) ≤ overhead δ*d := by
    unfold a overhead
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) hp.ne',
      log_pow,log_div one_ne_zero pm.ne',log_one]
    norm_num
    have h := log_neg hp hu
    linarith only [l,pd,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),
      mul_le_mul_of_nonpos_left pd h.le]
  exact ⟨rp,(log_le_log (by exact_mod_cast rp : (0:ℝ)<R) r).trans b,b⟩

theorem budget {A δ M W τ : ℝ} {d R P S N : ℕ} (hd : 1 ≤ d)
    (hu : δ < 1) (hp : 0 < δ) (ha : 1 ≤ A) (ca : A ≤ 78*d)
    (layers : R = ⌊4/((1/inverse d A)^2*δ)⌋₊+1)
    (tau : τ = (1/inverse d A)^2*δ/8)
    (pp : 1 ≤ P) (pm : 1 ≤ M) (pw : τ ≤ W)
    (labels : M ≤ A*(P:ℝ)^(2*d)) (load : W ≤ A*(P:ℝ)^2)
    (slopes : let B := 16*(W/τ)^2
              let C := 8*(R:ℝ)^3*M
              S = ⌈4*B*log (4*B*C)⌉₊)
    (size : N ≤ 2*R^2*S*(256*d*P^(d+1))) (pn : 0 < N) :
    log N ≤ ((d:ℝ)+6)*log P + (20*overhead δ)*d := by
  obtain ⟨rp,rbd,inv⟩ := layerBound hd ha ca hp hu layers
  have ap := zero_lt_one.trans_le ha
  have dm : (1:ℝ) ≤ d := by exact_mod_cast hd
  have mp := zero_lt_one.trans_le pm
  have pp' : (1:ℝ) ≤ P := by exact_mod_cast pp
  have D : 1000 ≤ overhead δ := by unfold overhead;linarith [log_neg hp hu]
  have hD : 1000*d ≤ overhead δ*d := mul_le_mul_of_nonneg_right D (by positivity)
  have m0 : 0 < inverse d A := by unfold inverse;positivity
  have tp : 0 < τ := by rw [tau];positivity
  have wp := tp.trans_le pw
  have τb : -log τ ≤ overhead δ*d := by
    rw [←log_inv,tau,inv_div];exact inv
  have a := (log_le_sub_one_of_pos ap).trans (by linarith : A-1 ≤ 78*d)
  have L : log W ≤ 78*d + 2*log P := by
    have e := log_le_log wp load
    rw [log_mul ap.ne' (by positivity),log_pow] at e
    norm_num at e; linarith
  have m : log M ≤ 78*d + 2*d*log P := by
    have e := log_le_log mp labels
    rw [log_mul ap.ne' (by positivity),log_pow,Nat.cast_mul] at e
    norm_num at e; linarith
  let B := 16*(W/τ)^2
  let C := 8*(R:ℝ)^3*M
  have bp : 0 < B := by unfold B;positivity
  have cp : 0 < C := by unfold C;positivity
  have lb : log B ≤ 3*overhead δ*d + 4*log P := by
    unfold B
    rw [log_mul (by norm_num) (by positivity),log_pow,log_div wp.ne' tp.ne']
    norm_num
    linarith only [dm,hD,L,τb,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have lc : log C ≤ 4*overhead δ*d + 2*d*log P := by
    unfold C
    rw [log_mul (by positivity) mp.ne',log_mul (by norm_num) (by positivity),log_pow]
    norm_num
    linarith only [dm,hD,m,rbd,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  obtain ⟨sp,_,su⟩ := Sampling.chooseSlopes R M W τ (by exact_mod_cast rp) pm tp pw
  change S = ⌈4*B*log (4*B*C)⌉₊ at slopes
  have sp' : 0 < (S:ℝ) := Nat.cast_pos.mpr (by rw [slopes];exact sp)
  have sbd : (S:ℝ) ≤ 8*B*log (4*B*C) := by rw [slopes]; exact su
  have lp : 0 < log (4*B*C) := pos_of_mul_pos_right (sp'.trans_le sbd) (by positivity)
  have ll : log (log (4*B*C)) ≤ log P + 8*overhead δ*d := by
    have p' := zero_lt_one.trans_le pp'
    have h := log_le_sub_one_of_pos (div_pos lp p')
    rw [log_div lp.ne' p'.ne'] at h
    have l4 : log (4*B*C) ≤ (8*overhead δ*d)*P := by
      rw [log_mul (by positivity) cp.ne',log_mul (by norm_num) bp.ne']
      have h1 := log_le_sub_one_of_pos p'
      have lpos := log_nonneg pp'
      have bd : 7*overhead δ*d ≤ 7*overhead δ*d*P := by
        have t : 0 ≤ 7*overhead δ*d := by linarith
        exact (le_mul_of_one_le_right t pp')
      linarith only [lb,lc,bd,mul_le_mul_of_nonneg_right hD p'.le,
        log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),h1,dm,
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d),mul_le_mul_of_nonneg_right dm p'.le]
    linarith only [h,(div_le_iff₀ p').mpr l4]
  have ls := log_le_log sp' sbd
  rw [log_mul (by positivity) lp.ne',log_mul (by norm_num) bp.ne'] at ls
  have f := log_le_log (Nat.cast_pos.mpr pn : (0:ℝ) < N) (show (N:ℝ) ≤ ↑(2*R^2*S*(256*d*P^(d+1)) : ℕ) by exact_mod_cast size)
  push_cast at f
  simp only [log_mul (by positivity : (2:ℝ)*R^2*S ≠ 0) (by positivity : (256:ℝ)*d*P^(d+1) ≠ 0)] at f
  rw [log_mul (by positivity) sp'.ne',log_mul (by positivity) (by positivity), log_pow,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at f
  push_cast at f
  linarith only [dm,hD,ls,ll,lb,f,rbd,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<256),
     log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
     log_le_sub_one_of_pos (zero_lt_one.trans_le dm)]
#print axioms budget
end
end BitScale.Interpolation
