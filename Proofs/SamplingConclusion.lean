import SamplingBuild
namespace BitScale.Sampling
open KleinSwap Projected Finset Real
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
variable {A B C D X V : Type} [AddCommGroup X] {Y : X → Prop}
    [Fintype A] [Fintype D] [Fintype B] [Fintype C] [Fintype X]
    [DecidableEq A] [DecidableEq D] [DecidableEq B] [DecidableEq C] [DecidableEq X]
    [DecidablePred Y] [Fintype (Affine Y)] [Nonempty {y // Y y}]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    {k S : ℕ}

theorem packetLower (T : Packet A D B C X V Y)
    (bern : Tropp (Line (k+1) S) (Rand (Fin (k+1)) A D B C (Affine Y) X)
      (Fin (2*(k+1)*S) × Label A D B X C {y // Y y}))
    (rig : Rigid Y (2*(k+1))) (motion : TransitiveSteps Y)
    (δ : ℝ) (d b : ℕ) (heavy : T.Heavy d b)
    (hd : 0 < δ) (hu : δ < 1) (hs : 0 < S) (hk : 0 < k)
    (layers : k+1 = ⌊4/((epsilon A D d)^2*δ)⌋₊ + 1)
    (hS : 16*(loadFactor A D B C/((epsilon A D d)^2*δ/8))^2 *
      log (8*((k:ℝ)+1)^3*S*Fintype.card (Label A D B X C {y // Y y})) ≤ S) :
    ∃ (G : Host (k+1) S V → Host (k+1) S V → Prop)
      (W : Edge (Host (k+1) S V) → ℤ) (q : Trip k S Y → Request (Host (k+1) S V)),
      (∀ a b, G a b → 0 < W (a,b)) ∧
      (∀ z, Wins G W (q z)) ∧ Function.Injective (fun z => ((q z).s,(q z).t)) ∧
      (∀ z, (q z).s ≠ (q z).t) ∧
      ∀ w, Fits G w b → ∀ good : Finset (Trip k S Y), (∀ z ∈ good, Wins G w (q z)) →
        (good.card:ℝ) < δ*Fintype.card (Trip k S Y) := by
  classical
  letI : NeZero S := ⟨hs.ne'⟩
  letI : NeZero ((k+1)*S) := ⟨(Nat.mul_pos (Nat.succ_pos _) hs).ne'⟩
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
  obtain ⟨σ,bound⟩ := sampledLabels bern (fun x _ => frameMotion motion x.val)
    height (epsilon A D d) δ S ep hd (by positivity) tiny
    (by simpa using layers) (by simpa using hS) (lineCount (k+1) S).2 (lineCount (k+1) S).1 degree
  obtain ⟨G,W,q,pos,inc,win,inj,ne,copies⟩ := makeTrips T rig hk σ
  refine ⟨G,W,q,pos,win,inj,ne,?_⟩
  intro w fit good won
  have price (i : Fin (k+1)) (j : Fin (2*(k+1)*S)) :
      Fits T.G (restrict (put i j) w) b := fun x y e => fit _ _ (inc i j x y e)
  choose bad mass safe using fun i j => heavy _ (price i j)
  apply bound bad mass good
  intro z hz i
  have localWin := localWinner (inc i (height i z.1)) (copies z i) (won z hz)
  rw [←selectEq motion]
  exact safe i (height i z.1) _ _ _ localWin
#print axioms packetLower
end BitScale.Sampling
