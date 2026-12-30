import ProjectedArray
import FractionPath
namespace BitScale.Projected.ReflectedOrder
open Finset BitScale.Fraction
variable {A E Y X H : Type} {d N : ℕ}

def relabel (e : A ≃ Y) (R : Box A E) : Box Y E :=
  ⟨fun x y => R.adj (e.symm x) (e.symm y),fun b i => e (R.port b i)⟩

theorem reindex [Fintype A] [Fintype Y] [Fintype E] (e : A ≃ Y) {R : Box A E}
    (good : Strong R d) : Strong (relabel e R) d := by
  classical
  intro D budget
  let D' := D.map e.symm.toEmbedding
  have he : D'.card = D.card := card_map _
  have card := Fintype.card_congr e
  obtain ⟨bad,hb,win⟩ := good D' (by rw [he,card];exact budget)
  refine ⟨bad,by rw [card,he] at hb;exact hb,?_⟩
  intro a b ha h
  obtain ⟨l,p,bd⟩ := win _ _ ha h
  exact ⟨l,p.map e (by intro x hx mem; exact hx (mem_map.mpr ⟨e x,mem,e.symm_apply_apply _⟩))
    (by intro u v h; simpa [relabel] using h),card.symm.le.trans bd⟩

theorem relabelAdj (e : A ≃ Y) {R : Box A E} {P : Y → Y → Prop}
    (good : ∀ x y, R.adj x y → P (e x) (e y)) :
    ∀ x y, (relabel e R).adj x y → P x y := by
  intro x y h
  simpa using good (e.symm x) (e.symm y) h

def Same (x y : Fin d → H) := ∃ i : Fin d, ∀ j, j ≠ i → x j = y j

def flip (M : ℕ) (t : Bool) (x : ℕ) := if t then M-1-x else x

theorem flipSmall {M x : ℕ} (t : Bool) (h : x < M) : flip M t x < M := by
  unfold flip;split <;> omega

theorem blockLt {M a b s t : ℕ} (h : a < b) (hs : s < M) : a*M+s < b*M+t := by
  have g := Nat.mul_le_mul_right M (show a+1 ≤ b from h)
  rw [Nat.succ_mul] at g
  omega

def rank (M : ℕ) (f : H → Fin M) (mark : H → Bool) :
    (d : ℕ) → (Fin d → H) → ℕ
  | 0,_ => 0
  | d+1,x => (f (x 0)).val*M^d+
      flip (M^d) (mark (x 0)) (rank M f mark d (fun i => x i.succ))

theorem rankSmall (M : ℕ) (f : H → Fin M) (mark : H → Bool) (d : ℕ) (x : Fin d → H) :
    rank M f mark d x < M^d := by
  induction d with
  | zero => simp [rank]
  | succ d ih =>
    rw [rank,pow_succ',← Nat.add_zero (M*M^d)]
    exact blockLt (f (x 0)).isLt (flipSmall _ (ih _))

theorem rankInjective (M : ℕ) (f : H → Fin M) (inj : Function.Injective f)
    (mark : H → Bool) (d : ℕ) : Function.Injective (rank M f mark d) := by
  induction d with
  | zero => intro x y _;funext i;exact Fin.elim0 i
  | succ d ih =>
    intro x y e
    simp only [rank] at e
    have l := rankSmall M f mark d (fun i => x i.succ)
    have r := rankSmall M f mark d (fun i => y i.succ)
    have eq : x 0 = y 0 := by
      rcases lt_trichotomy (f (x 0)).val (f (y 0)).val with a|a|a
      · exact ((ne_of_lt (blockLt a (flipSmall _ l))) e).elim
      · exact inj (Fin.ext a)
      · exact ((ne_of_lt (blockLt a (flipSmall _ r))) e.symm).elim
    rw [eq] at e
    have t := Nat.add_left_cancel e
    have z : (fun i : Fin d => x i.succ) = (fun i : Fin d => y i.succ) :=
      ih (by unfold flip at t;split at t <;> omega)
    funext i;exact Fin.cases eq (fun j => congrFun z j) i

def prepend (a : Fin N ≃ X) (d : ℕ) : (Fin N × (Fin d → X)) ≃ (Fin (d+1) → X) :=
  (a.prodCongr (Equiv.refl _)).trans (Fin.consEquiv (fun _ => X))

theorem head (a : Fin N ≃ X) (i : Fin N) (x : Fin d → X) :
    prepend a d (i,x) 0 = a i := rfl

theorem tail (a : Fin N ≃ X) (i : Fin N) (x : Fin d → X) (j : Fin d) :
    prepend a d (i,x) j.succ = x j := by
  change Fin.cons (α:=fun _ => X) (a i) x j.succ = x j
  rw [Fin.cons_succ]

end BitScale.Projected.ReflectedOrder
