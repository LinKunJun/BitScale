import OccStep
import BlockTriDefs

namespace BitScale.Occ
open Finset Real Matrix Rotation Minor
noncomputable section
variable {I G : Type} [Fintype I] [DecidableEq G]

/-- A partition into slices with fixed outside rows and columns. The
summands are the squared minor totals within each slice, before and
after reordering. Pattern describes their scalar rotation or exterior
power identity. -/
def Slice (n a : ℕ) (b w : ℝ) (y : Bits → ℝ) : Prop :=
  ∃ J : Type, ∃ _ : Fintype J, ∃ z : J → ℝ, ∃ f : J → Bits → ℝ,
    w = ∑ j, z j ∧ (∀ v, y v = ∑ j, f j v) ∧
    ∀ j, 0 ≤ z j ∧ Pattern n a b (z j) (f j)

theorem sliced {n a : ℕ} {b w : ℝ} {y : Bits → ℝ}
    (bp : 0 < b) (big : 10000000 ≤ log b) (h : Slice n a b w y) :
    Gain n (w / scale b a) y := by
  obtain ⟨J,inst,z,f,rfl,eq,ok⟩ := h
  rw [funext eq]
  have div : (∑ j, z j) / scale b a = ∑ j, z j / scale b a := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [div]
  exact gainSum (n:=n) univ (fun j => z j / scale b a) f (fun j _ =>
    columnBlock bp big (ok j).1 (ok j).2)

abbrev Mask (G : Type) := G → Option Bits

def draws (n : G → ℕ) : List G → (Mask G → ℝ) → Mask G → ℝ
| [],f,σ => f σ
| g::l,f,σ => avg (n g) (fun v => draws n l f (Function.update σ g (some v)))

def collisions (a : I → G → ℕ) (i : I) (l : List G) :=
  (l.map fun g => bad (a i g)).sum

def discount (a : I → G → ℕ) (b : ℝ) (l : List G) (i : I) :=
  (b^(4 * collisions a i l))⁻¹

omit [Fintype I] [DecidableEq G] in
theorem headDiscount (a : I → G → ℕ) (b : ℝ) (l : List G) (i : I) (g : G) (w : ℝ) :
    discount a b (g::l) i * w = discount a b l i * (w / scale b (a i g)) := by
  simp only [discount,collisions,List.map_cons,List.sum_cons,Nat.mul_add,pow_add,
    mul_inv,div_eq_mul_inv,scale]
  ring

omit [Fintype I] [DecidableEq G] in
theorem positiveDiscount (a : I → G → ℕ) (b : ℝ) (bp : 0 < b) (l : List G) (i : I) :
    0 < discount a b l i := inv_pos.mpr (pow_pos bp _)

/-- Simultaneous replacement, with no claim of independence between minors.
The only random choices are fresh independent coin flips for the current group.
The application takes the list of all groups without repetitions. -/
theorem swapAll (n : G → ℕ) (a : I → G → ℕ) (b : ℝ) (Z : Mask G → I → ℝ)
    (bp : 0 < b) (big : 10000000 ≤ log b)
    (slices : ∀ σ g, σ g = none → ∀ i, Slice (n g) (a i g) b (Z σ i)
      (fun v => Z (Function.update σ g (some v)) i))
    (nn : ∀ σ i, 0 ≤ Z σ i)
    (l : List G) (σ : Mask G) (fresh : ∀ g ∈ l, σ g = none) (nd : l.Nodup)
    (nonzero : 0 < ∑ i, Z σ i) :
    log (∑ i, discount a b l i * Z σ i) ≤
      draws n l (fun ω => log (∑ i, Z ω i)) σ := by
  induction l generalizing σ with
  | nil => simp [draws,discount,collisions]
  | cons g l ih =>
    obtain ⟨notin,uniq⟩ := List.nodup_cons.mp nd
    have h (i) : Gain (n g) (discount a b (g::l) i * Z σ i)
        (fun v => discount a b l i * Z (Function.update σ g (some v)) i) := by
      rw [headDiscount]
      exact gainScale (sliced bp big (slices σ g (fresh g (by simp)) i))
        (positiveDiscount a b bp l i)
    have ex : ∃ i, 0 < Z σ i := by
      by_contra! bad
      exact (not_le.mpr nonzero) (sum_nonpos fun i _ => bad i)
    obtain ⟨k,pk⟩ := ex
    have z : 0 < ∑ i, discount a b (g::l) i * Z σ i :=
      sum_pos' (fun i _ => (h i).nn) ⟨k,mem_univ _,mul_pos (positiveDiscount a b bp _ _) pk⟩
    have avgH := (gainSum (n:=n g) univ (fun i => discount a b (g::l) i * Z σ i)
      (fun i v => discount a b l i * Z (Function.update σ g (some v)) i) (fun i _ => h i)).mean z
    apply avgH.trans
    rw [draws]
    apply avgLe
    intro v
    apply ih _ _ uniq
    · have t := (h k).preserve (mul_pos (positiveDiscount a b bp _ _) pk) v
      have p := pos_of_mul_pos_right t (positiveDiscount a b bp l k).le
      exact sum_pos' (fun i _ => nn _ i) ⟨k,mem_univ _,p⟩
    · intro a ha
      exact (Function.update_of_ne (show a ≠ g from fun e => notin (e ▸ ha)) _ _).trans
        (fresh a (List.mem_cons_of_mem _ ha))

variable {b p : ℕ} [DecidableEq I]
theorem totalOccupied (W : Matrix (Blocks b p) (Blocks b p) ℂ) (occ : Finset (Blocks b p) → I)
    (k : ℕ) : ∑ i, occupied W occ k i = Z k W := by
  unfold occupied Z
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases e : t.card = k <;> simp [e]

theorem occupancy (n : G → ℕ) (a : I → G → ℕ)
    (A : Mask G → Matrix (Blocks b p) (Blocks b p) ℂ)
    (occ : Finset (Blocks b p) → I) (K : ℕ) (bp : 0 < (b:ℝ)) (big : 10000000 ≤ log b)
    (slices : ∀ σ g, σ g = none → ∀ i, Slice (n g) (a i g) b (occupied (A σ) occ K i)
      (fun v => occupied (A (Function.update σ g (some v))) occ K i))
    (l : List G) (nd : l.Nodup) (positive : 0 < Z K (A (fun _ => none))) :
    log (∑ i, discount a b l i * occupied (A (fun _ => none)) occ K i) ≤
       draws n l (fun ω => log (Z K (A ω))) (fun _ => none) := by
  have nn (σ i) : 0 ≤ occupied (A σ) occ K i :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  have e := swapAll n a b (fun σ i => occupied (A σ) occ K i) bp big slices nn l
    (fun _ => none) (fun _ _ => rfl) nd (by rw [totalOccupied];exact positive)
  simp only [totalOccupied] at e
  exact e

#print axioms swapAll
#print axioms occupancy
end
end BitScale.Occ
