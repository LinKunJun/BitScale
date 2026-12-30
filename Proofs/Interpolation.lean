import AnalysisBounds
namespace BitScale.Interpolation
open Real
noncomputable section

-- All displayed logarithms in this module are natural. A fixed change of
-- base changes only constants in the exp(-O(...)) bounds.
def level (b : ℕ) : ℝ := (⌊√(log b / log 2)⌋₊:ℝ)
def scale (b : ℕ) : ℝ := (b:ℝ)^2 * log b
def envelope (C : ℝ) (b : ℕ) := (level b + C)*scale b

theorem logTwo : (1:ℝ)/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [log_inv] at b
  constructor <;> linarith

theorem levels (b : ℕ) (h : 4 ≤ b) :
    1 ≤ level b ∧ 1 ≤ log b ∧
    level b ≤ b ∧ level b ≤ 2*log b ∧ log b ≤ 4*level b^2 ∧
    level (b+1) ≤ level b+3 := by
  have hb : (4:ℝ) ≤ b := by exact_mod_cast h
  have bp : (0:ℝ) < b := by linarith
  have l := log_le_log (by norm_num : (0:ℝ)<2*2) (by linarith : (2:ℝ)*2 ≤ b)
  rw [log_mul (by norm_num) (by norm_num)] at l
  obtain ⟨lo,hi⟩ := logTwo
  have pos : 0 < log 2 := by linarith
  have e : 1 ≤ log b := by linarith
  have p := div_pos (show 0 < log b by linarith) pos
  have a : level b ≤ √(log b / log 2) := Nat.floor_le (sqrt_nonneg _)
  have c : √(log b / log 2) < level b+1 := Nat.lt_floor_add_one _
  have one : 1 ≤ level b := by
    unfold level
    exact_mod_cast ((Nat.le_floor (a:=√(log b / log 2)) (n:=1))
      (by rw [Nat.cast_one];apply le_of_sq_le_sq _ (sqrt_nonneg _);rw [sq_sqrt p.le];exact (le_div_iff₀ pos).mpr (by linarith)))
  have low := pow_le_pow_left₀ (zero_le_one.trans one) a 2
  have up := pow_le_pow_left₀ (sqrt_nonneg _) c.le 2
  rw [sq_sqrt p.le] at low up
  have sq : level b^2 ≤ 2*log b := by
    linarith only [(le_div_iff₀ pos).mp low, mul_le_mul_of_nonneg_right lo (sq_nonneg (level b))]
  have e1 : log b ≤ 4*level b^2 := by
    nlinarith only [(div_le_iff₀ pos).mp up,mul_le_mul_of_nonneg_right hi (sq_nonneg (level b+1)),one]
  have eb : level b ≤ b := by nlinarith [log_le_sub_one_of_pos bp,sq_nonneg ((b:ℝ)-1)]
  have next : log ((b:ℝ)+1) ≤ log b + log 2 := by
    rw [← log_mul bp.ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  refine ⟨one,e,eb,by nlinarith,e1,?_⟩
  have nextfloor : level (b+1) ≤ √(log ((b:ℝ)+1) / log 2) := by
    unfold level; rw [Nat.cast_add,Nat.cast_one]; exact Nat.floor_le (sqrt_nonneg _)
  apply nextfloor.trans
  apply sqrt_le_iff.mpr
  refine ⟨by linarith,?_⟩
  have y := (div_le_iff₀ pos).mp up
  apply (div_le_iff₀ pos).mpr
  linarith only [next,y,mul_le_mul_of_nonneg_right one pos.le,pos.le]

theorem jump (b : ℕ) (h : 4 ≤ b) (C : ℝ) (hc : 1 ≤ C) :
    envelope C (b+1) ≤ (level b + 12*C+40)*scale b := by
  obtain ⟨dl,l,db,ds,_,dn⟩ := levels b h
  have bp : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have bs : (0:ℝ) < b := by linarith
  have lp : 0 ≤ log b := by linarith
  have logNext : log (↑(b+1:ℕ)) ≤ log b + 1 := by
    have g := log_le_log (by positivity : 0 < (b:ℝ)+1) (by linarith : (b:ℝ)+1 ≤ b*2)
    rw [log_mul bs.ne' (by norm_num)] at g
    rw [Nat.cast_add,Nat.cast_one]
    linarith [logTwo.2]
  have s1 : scale (b+1) ≤ scale b + (b:ℝ)^2 + 6*b*log b := by
    have t := mul_le_mul_of_nonneg_left logNext (sq_nonneg (↑(b+1:ℕ):ℝ))
    rw [Nat.cast_add,Nat.cast_one] at t
    unfold scale
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [t,mul_le_mul_of_nonneg_right bp lp,bp,mul_le_mul_of_nonneg_left l bs.le]
  have s2 : 0 ≤ scale (b+1) := mul_nonneg (sq_nonneg _) (log_nonneg (by exact_mod_cast (show 1 ≤ b+1 by omega)))
  unfold envelope
  apply (mul_le_mul (add_le_add_left dn C) s1 s2 (by linarith)).trans
  unfold scale
  have t : (b:ℝ)*log b ≤ (b:ℝ)^2*log b := by nlinarith only [mul_le_mul_of_nonneg_right bp (mul_nonneg bs.le lp)]
  have g : (b:ℝ)^2 ≤ (b:ℝ)^2*log b := by nlinarith only [mul_le_mul_of_nonneg_left l (sq_nonneg (b:ℝ))]
  linarith only [t,g,mul_le_mul_of_nonneg_left t (zero_le_one.trans hc),
    mul_le_mul_of_nonneg_left g (zero_le_one.trans hc),
    mul_le_mul_of_nonneg_right ds (sq_nonneg (b:ℝ)),
    mul_le_mul_of_nonneg_right db (mul_nonneg bs.le lp),mul_nonneg (zero_le_one.trans hc) (mul_nonneg (sq_nonneg (b:ℝ)) lp),
    mul_nonneg (sq_nonneg (b:ℝ)) lp]
end
end BitScale.Interpolation

namespace BitScale.Interpolation
open Real
noncomputable section

theorem scalePos (b : ℕ) (h : 4 ≤ b) : 0 < scale b :=
  mul_pos (pow_pos (by exact_mod_cast (show 0 < b by omega)) _) (zero_lt_one.trans_le (levels b h).2.1)

theorem bridge (b : ℕ) (h : 4 ≤ b) (C M Y : ℝ) (hc : 1 ≤ C)
    (lo : envelope C b ≤ M) (hi : M < envelope C (b+1))
    (bits : (2*level b-C)*scale b ≤ Y) :
    2*M-(25*C+80)*(12*C+43)*M/√(log M) ≤ Y := by
  obtain ⟨dl,l,db,ds,lsq,_⟩ := levels b h
  have hb : (4:ℝ) ≤ b := by exact_mod_cast h
  have pb : (0:ℝ) < b := by linarith
  have ps := scalePos b h
  have se : 2 ≤ scale b := by
    unfold scale
    linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg (b:ℝ)),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hb 2]
  unfold envelope at lo
  have pm : 1 < M := by nlinarith only [lo,dl,hc,se]
  have lm := log_pos pm
  have mx := hi.le.trans (jump b h C hc)
  have u : M ≤ (12*C+43)*b*((b:ℝ)^2*log b) := by
    apply mx.trans
    apply mul_le_mul_of_nonneg_right _ ps.le
    nlinarith
  have pc : 1 ≤ 12*C+43 := by linarith
  have logBound : log M ≤ (12*C+43)^2 * level b^2 := by
    have z := log_le_log (zero_lt_one.trans pm) u
    have p1 := zero_lt_one.trans_le pc
    have p2 := zero_lt_one.trans_le l
    rw [log_mul (by positivity) (by positivity),log_mul p1.ne' pb.ne',
      log_mul (by positivity) p2.ne',log_pow] at z
    norm_num at z
    have a : 12*C+43 + 16 ≤ (12*C+43)^2 := by nlinarith
    have e : 1 ≤ level b^2 := by nlinarith
    linarith only [z,log_le_sub_one_of_pos p1,log_le_sub_one_of_pos p2,lsq,
      mul_le_mul_of_nonneg_right a (sq_nonneg (level b)),
      mul_le_mul_of_nonneg_left e p1.le]
  have sr : √(log M) ≤ (12*C+43)*level b := by
    apply sqrt_le_iff.mpr
    rw [mul_pow]
    exact ⟨mul_nonneg (by linarith) (by linarith),logBound⟩
  have sd : scale b * √(log M) ≤ (12*C+43)*M := by
    have e : level b*scale b ≤ M := by linarith only [lo,mul_nonneg (zero_le_one.trans hc) ps.le]
    linarith only [mul_le_mul_of_nonneg_left sr ps.le,mul_le_mul_of_nonneg_left e (zero_le_one.trans pc)]
  rw [sub_le_comm,le_div_iff₀ (sqrt_pos_of_pos lm)]
  have loss : 2*M-Y ≤ (25*C+80)*scale b := by linarith only [bits,mx]
  linarith only [mul_le_mul_of_nonneg_right loss (sqrt_nonneg (log M)),
    mul_le_mul_of_nonneg_left sd (by linarith : 0 ≤ 25*C+80)]

theorem interpolate (C : ℝ) (hc : 1 ≤ C) (B : ℕ) (hB : 4 ≤ B)
    (Y : ℕ → ℝ) (bits : ∀ b ≥ B, (2*level b-C)*scale b ≤ Y b)
    (M : ℝ) (hM : envelope C B ≤ M) :
    ∃ b ≥ B, envelope C b ≤ M ∧
    2*M-(25*C+80)*(12*C+43)*M/√(log M) ≤ Y b := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt M
  let a := n+B
  have ba : B ≤ a := by unfold a;omega
  have ha := hB.trans ba
  have step : M < envelope C a := by
    have ae : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have ne : (n:ℝ) ≤ a := by exact_mod_cast (show n ≤ a by unfold a;omega)
    have t := levels a ha
    have s : (a:ℝ) ≤ scale a := by
      unfold scale
      nlinarith only [mul_le_mul_of_nonneg_left t.2.1 (sq_nonneg (a:ℝ)),ae]
    apply (hn.trans_le (ne.trans s)).trans_le
    unfold envelope
    nlinarith only [s,ae, mul_le_mul_of_nonneg_right
      (show 1 ≤ level a+C by linarith [t.1]) (show 0 ≤ scale a by linarith)]
  have ex : ∃ i, B ≤ i ∧ M < envelope C i := ⟨a,ba,step⟩
  obtain ⟨bound,high⟩ := Nat.find_spec ex
  have lt : B < Nat.find ex := by
    apply lt_of_le_of_ne bound
    intro e
    rw [←e] at high; linarith
  let b := Nat.find ex - 1
  have bb : B ≤ b := by unfold b;omega
  have low : envelope C b ≤ M := le_of_not_gt fun gt =>
    (show ¬Nat.find ex ≤ b by unfold b; omega) (Nat.find_min' ex ⟨bb,gt⟩)
  have up : M < envelope C (b+1) := by rw [show b+1=Nat.find ex by unfold b;omega];exact high
  exact ⟨b,bb,low,bridge b (hB.trans bb) _ _ _ hc low up (bits b bb)⟩
#print axioms interpolate
end
end BitScale.Interpolation
