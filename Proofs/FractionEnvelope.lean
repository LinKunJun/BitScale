import SamplingConclusion
import InterpolationBudget
namespace BitScale.Sampling
open KleinSwap Projected Real Interpolation
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
def MatrixInput := ∀ (F Ω X : Type) [Fintype F] [Fintype Ω] [Fintype X]
    [DecidableEq F] [DecidableEq X], Tropp F Ω X

def Barrier (N b : ℕ) (δ : ℝ) :=
  ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J), Fintype.card V ≤ N ∧
    ∃ (G : V → V → Prop) (W : Edge V → ℤ) (q : J → Request V),
      (∀ a b, G a b → 0 < W (a,b)) ∧
      (∀ z, Wins G W (q z)) ∧ Function.Injective (fun z => ((q z).s,(q z).t)) ∧
      (∀ z, (q z).s ≠ (q z).t) ∧
      ∀ w, Fits G w b → ∀ good : Finset J, (∀ z ∈ good, Wins G w (q z)) →
        (good.card:ℝ) < δ*Fintype.card J

variable {A B C D X V : Type} [AddCommGroup X] {Y : X → Prop}
    [Fintype A] [Fintype D] [Fintype B] [Fintype C] [Fintype X] [Fintype V]
    [DecidableEq A] [DecidableEq D] [DecidableEq B] [DecidableEq C] [DecidableEq X]
    [DecidablePred Y] [Fintype (Affine Y)] [Nonempty {y // Y y}]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    {k d b P : ℕ} {δ : ℝ}

theorem fromPacket (bern : MatrixInput) (T : Packet A D B C X V Y)
    (rig : Rigid Y (2*(k+1))) (motion : TransitiveSteps Y)
    (heavy : T.Heavy d b) (hd : 0 < δ) (hu : δ < 1) (hk : 0 < k) (pd : 1 ≤ d) (pp : 1 ≤ P)
    (layers : k+1 = ⌊4/((epsilon A D d)^2*δ)⌋₊ + 1)
    (tags : (Fintype.card A:ℝ)+Fintype.card D ≤ 78*d)
    (labels : (Fintype.card (Label A D B X C {y // Y y}):ℝ) ≤
      ((Fintype.card A:ℝ)+Fintype.card D)*(P:ℝ)^(2*d))
    (load : loadFactor A D B C ≤ ((Fintype.card A:ℝ)+Fintype.card D)*(P:ℝ)^2)
    (count : Fintype.card V ≤ 256*d*P^(d+1)) :
    ∃ N : ℕ, Barrier N b δ ∧ log N ≤ ((d:ℝ)+6)*log P + (20*overhead δ)*d := by
  classical
  let M := (Fintype.card (Label A D B X C {y // Y y}):ℝ)
  let a := (Fintype.card A:ℝ)+Fintype.card D
  let τ := (epsilon A D d)^2*δ/8
  have ma : 1 ≤ M := by unfold M;exact_mod_cast (Fintype.card_pos (α:=Label A D B X C {y // Y y}))
  have ha : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast (Fintype.card_pos (α:=A))
  have hb : (1:ℝ) ≤ Fintype.card B := by exact_mod_cast (Fintype.card_pos (α:=B))
  have hc : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast (Fintype.card_pos (α:=C))
  have h : 1 ≤ a := ha.trans (le_add_of_nonneg_right (by positivity))
  have hw : 1 ≤ loadFactor A D B C :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h hb) hc
  have ep : 0 < epsilon A D d := by unfold epsilon; positivity
  have eps : epsilon A D d ≤ 1 := by
    unfold epsilon
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) _ |>.trans (by simp)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))) h
  have tiny : τ ≤ loadFactor A D B C := by
    apply le_trans _ hw
    have e : (epsilon A D d)^2 ≤ 1 := by nlinarith
    unfold τ;nlinarith [mul_le_mul_of_nonneg_right e hd.le]
  let R := k+1
  have rp : (1:ℝ) ≤ R := by exact_mod_cast Nat.succ_pos k
  let S := ⌈4*(16*(loadFactor A D B C/τ)^2)*log (4*(16*(loadFactor A D B C/τ)^2)*(8*(R:ℝ)^3*M))⌉₊
  have pt : 0 < τ := by unfold τ;positivity
  have hs : 0 < S ∧ 16*(loadFactor A D B C/τ)^2 * log (8*(R:ℝ)^3*S*M) ≤ S :=
    ⟨(chooseSlopes _ _ _ _ rp ma pt tiny).1,(chooseSlopes _ _ _ _ rp ma pt tiny).2.1⟩
  have q := hs.2
  unfold R at q
  rw [Nat.cast_add,Nat.cast_one] at q
  obtain ⟨g,w,f,c,t,i,j,l⟩ := packetLower T (bern _ _ _) rig motion δ d b heavy hd hu hs.1 hk layers q
  let N := 2*R^2*S*(256*d*P^(d+1))
  have ss := hs.1
  have pn : 0 < N := by unfold N R;positivity
  refine ⟨N,⟨Host (k+1) S V,Trip k S Y,inferInstance,inferInstance,?_,g,w,f,c,t,i,j,l⟩,?_⟩
  · simp only [Host,Fintype.card_prod,Fintype.card_fin]
    unfold N R
    apply le_trans _ (Nat.mul_le_mul_left _ count)
    exact le_of_eq (by ring)
  · exact budget pd hu hd h tags (R:=R) layers (τ:=τ) rfl pp ma tiny labels load (S:=S) rfl le_rfl pn
#print axioms fromPacket
end BitScale.Sampling
