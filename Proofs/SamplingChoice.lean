import SamplingMotion
namespace BitScale.Sampling
open Real Finset
set_option synthInstance.maxSize 1024

theorem chooseSlopes (R M W τ : ℝ) (hr : 1 ≤ R) (hm : 1 ≤ M)
    (hτ : 0 < τ) (hw : τ ≤ W) :
    let B := 16*(W/τ)^2
    let C := 8*R^3*M
    let S := ⌈4*B*log (4*B*C)⌉₊
    0 < S ∧ B*log (8*R^3*S*M) ≤ S ∧ (S:ℝ) ≤ 8*B*log (4*B*C) := by
  let B := 16*(W/τ)^2
  let C := 8*R^3*M
  have h : 1 ≤ W/τ := (one_le_div hτ).mpr hw
  have hb : 1 ≤ B := by unfold B; nlinarith
  have hc : 1 ≤ C := by
    unfold C
    have a := pow_le_pow_left₀ zero_le_one hr 3
    norm_num at a
    nlinarith
  obtain ⟨a,b⟩ := slopeCeiling B C hb hc
  have pos : 0 < 4*B*log (4*B*C) := mul_pos (by linarith) (log_pos (by nlinarith))
  have ps := Nat.ceil_pos.mpr pos
  refine ⟨ps,?_,b⟩
  rw [show 8*R^3*(⌈4*B*log (4*B*C)⌉₊:ℝ)*M = C*(⌈4*B*log (4*B*C)⌉₊:ℝ) by unfold C;ring]
  exact a

variable {V U A D B X C E E' : Type} [AddCommGroup X]
    [Fintype A] [Fintype D] [Fintype B] [Fintype X] [Fintype C]
    [Nonempty A] [Nonempty D] [Nonempty B] [Nonempty C]
    [DecidableEq A] [DecidableEq D] [DecidableEq B] [DecidableEq X] [DecidableEq C]
    [Fintype E] [Fintype E'] [Nonempty E] [Nonempty E'] [Fintype V]
    {Y : X → Prop} [DecidablePred Y] [Nonempty {y // Y y}] [Fintype (Affine Y)]
    {R S : ℕ}

theorem cheapestFails
    (bern : Tropp (Line R S) (Rand (Fin R) A D B C (Affine Y) X)
      (Fin (2*R*S) × Label A D B X C {y // Y y}))
    (motion : TransitiveSteps Y) (δ : ℝ) (d b : ℕ)
    (hd : 0 < δ) (hu : δ < 1) (hs : 0 < S)
    (layers : R = ⌊4/((epsilon A D d)^2*δ)⌋₊ + 1)
    (hS : 16*(loadFactor A D B C/((epsilon A D d)^2*δ/8))^2 *
      log (8*(R:ℝ)^3*S*Fintype.card (Label A D B X C {y // Y y})) ≤ S)
    {rows : Fraction.Box (B × X) E} {cells : Fraction.Box (C × {y // Y y}) E'}
    (sr : Fraction.Strong rows d) (sc : Fraction.Strong cells d)
    (exponent : b*(8^d)^2 ≤ Fintype.card (B × X) * (Fintype.card (C × {y // Y y}) - 8^d)) :
    ∃ σ : Line R S → Rand (Fin R) A D B C (Affine Y) X,
    ∀ (G : Fin R → Fin (2*R*S) → V → V → Prop)
      (r : Fin R → Fin (2*R*S) → Label A D B X C {y // Y y} → Request V)
      (_ : ∀ x v, LocalRules (G x v) (r x v) rows cells)
      (H : U → U → Prop) (q : Line R S × X × {y // Y y} → Request U)
      (up : Fin R → Fin (2*R*S) → V → U),
      (∀ x v i j, G x v i j → H (up x v i) (up x v j)) →
      (∀ x z, LocalCopy (G x (height x z.1)) H (up x (height x z.1))
        (r x (height x z.1) (assign (frameMotion motion x.val) (σ z.1 x) z.2)) (q z)) →
      ∀ w, Fits H w b → ∀ good : Finset (Line R S × X × {y // Y y}),
        (∀ z ∈ good, Wins H w (q z)) →
        (good.card:ℝ) < δ * Fintype.card (Line R S × X × {y // Y y}) := by
  have hr : 0 < R := by omega
  letI : NeZero R := ⟨hr.ne'⟩
  letI : NeZero S := ⟨hs.ne'⟩
  letI : NeZero (R*S) := ⟨(Nat.mul_pos hr hs).ne'⟩
  letI := affineNonempty Y
  have ha : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast (Fintype.card_pos (α:=A))
  have hb : (1:ℝ) ≤ Fintype.card B := by exact_mod_cast (Fintype.card_pos (α:=B))
  have hc : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast (Fintype.card_pos (α:=C))
  have h : (1:ℝ) ≤ (Fintype.card A:ℝ) + Fintype.card D :=
    ha.trans (le_add_of_nonneg_right (by positivity))
  have hw : 1 ≤ loadFactor A D B C :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h hb) hc
  have eps : epsilon A D d ≤ 1 := by
    unfold epsilon
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) _ |>.trans (by simp)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))) h
  have ep : 0 < epsilon A D d := by unfold epsilon; positivity
  have tiny : (epsilon A D d)^2*δ/8 ≤ loadFactor A D B C := by
    apply le_trans _ hw
    have e : (epsilon A D d)^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e hd.le]
  exact globalFailure (U:=U) (V:=V) bern
    (fun x _ => frameMotion motion x.val) height δ S d b hd (by positivity) tiny
    (by simpa using layers) (by simpa using hS) (lineCount R S).2 (lineCount R S).1
    degree sr sc exponent
#print axioms cheapestFails
#print axioms chooseSlopes
end BitScale.Sampling
