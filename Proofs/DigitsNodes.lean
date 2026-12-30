import Digits
import FractionNear
namespace BitScale.Digits
open Finset Fraction KleinSwap

abbrev RowTag := Bool ⊕ (Fin 7 × Bool × Bool) ⊕ Fin 4
abbrev CellTag := (Fin 7 × Bool × Bool) ⊕ (Fin 3 × Bool) ⊕ (Bool × Bool) ⊕ Fin 4

def K (b : ℕ) := (2^b)^b
def M (b : ℕ) := K b * 2^(4*b+3)
abbrev Idx (b : ℕ) := Fin (K b)
abbrev Physical (b : ℕ) := Fin (M b)
abbrev Key (b : ℕ) := Fin (K b + M b)
abbrev Tag (b : ℕ) := Idx b × Idx b × (RowTag ⊕ CellTag)

abbrev Aux (b : ℕ) :=
  (Idx b × Fin 3) ⊕ Fin 3 ⊕ (Idx b × Fin 6) ⊕ (Idx b × Fin 4) ⊕
  Fin 2 ⊕ (Physical b × Fin 5) ⊕ (Idx b × Fin 7) ⊕ (Key b × Fin 10) ⊕
  (Idx b × RowTag) ⊕ (Key b × CellTag) ⊕ (Idx b × Bool) ⊕ (Physical b × Bool)
abbrev V (b : ℕ) (D : Finset ℕ) :=
  Aux b ⊕ ↥(crossings (2^b) b D) ⊕ (Idx b × ↥D)

theorem tagCount (b : ℕ) : Fintype.card (Tag b) = 76*(K b)^2 := by
  simp [Tag,Idx,CellTag,RowTag,Fintype.card_prod,pow_two];ring

theorem auxCount (b : ℕ) : Fintype.card (Aux b) = 108*K b + 59*M b + 5 := by
  simp [Aux,Idx,Physical,Key,CellTag,RowTag,Fintype.card_prod];ring

theorem kp (b : ℕ) : 0 < K b := by unfold K;positivity
theorem mp (b : ℕ) : 0 < M b := by unfold M; have := kp b; positivity

theorem budget {C b : ℕ} {D : Finset ℕ}
    (size : D.card ≤ C*((K b).log2+2)^2) :
    Fintype.card (V b D) ≤ (172+2*C)*K b*2^(12*b+9) := by
  have kpos := kp b
  have ml : M b ≤ K b*2^(12*b+9) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have kl : K b ≤ K b*2^(12*b+9) := Nat.le_mul_of_pos_right _ (by positivity)
  have dc : D.card ≤ C*2^(12*b+9) :=
    size.trans (Nat.mul_le_mul_left _ ((logEstimate b).trans
      (Nat.pow_le_pow_right (by decide) (by omega))))
  have qc : (crossings (2^b) b D).card ≤ K b*C*2^(12*b+9) := crossingEstimate size
  simp only [V,Fintype.card_sum,Fintype.card_bool,Fintype.card_coe,Fintype.card_prod,Idx,Fintype.card_fin]
  linarith only [ml,kl,kpos,qc,Nat.mul_le_mul_left (K b) dc]

def phys {b : ℕ} (i u : Idx b) : Physical b :=
  ⟨i.val + offset (2^b) b u.val,
   (Nat.add_lt_add i.isLt (offsetBound (by positivity : 0 < 2^b) b u.val)).trans_le
     (lengthEstimate b)⟩

theorem physLt {b : ℕ} (i : Idx b) {u v : Idx b} (lt : u < v) : phys i u < phys i v :=
  Nat.add_lt_add_left (offsetMono (by positivity : 0 < 2^b) lt v.isLt) i.val

def key {b : ℕ} (i j : Idx b) : Key b := ⟨i.val + (phys i j).val,Nat.add_lt_add i.isLt (phys i j).isLt⟩

theorem physInj {b : ℕ} (i : Idx b) : Function.Injective (phys i) := by
  intro x y eq
  rcases lt_trichotomy x y with h|e|h
  · exact ((physLt i h).ne eq).elim
  · exact e
  · exact ((physLt i h).ne eq.symm).elim

theorem keyInj {b : ℕ} (i : Idx b) : Function.Injective (key i) := by
  intro x y eq
  exact physInj i (Fin.ext (Nat.add_left_cancel (Fin.mk.inj eq)))

theorem privateSignals {b : ℕ} (i j u v : Idx b) (same : key i u = key j v)
    (ne : (i,u) ≠ (j,v)) :
    (∀ y, phys i y ≠ phys j v) ∧ (∀ x, phys j x ≠ phys i u) := by
  have diff : i ≠ j := by
    intro e;subst j
    exact ne (Prod.ext rfl (keyInj i same))
  have ai : Active (2^b) b i.val (phys i u).val := ⟨u.val,u.isLt,rfl⟩
  have aj : Active (2^b) b j.val (phys j v).val := ⟨v.val,v.isLt,rfl⟩
  have neq : (i.val,(phys i u).val) ≠ (j.val,(phys j v).val) :=
    fun eq => diff (Fin.ext (Prod.mk.inj eq).1)
  obtain ⟨a,d⟩ := crossed (by positivity) ai aj (Fin.mk.inj same) neq
  exact ⟨fun y eq => a ⟨y.val,y.isLt,(congrArg Fin.val eq).symm⟩,
    fun x eq => d ⟨x.val,x.isLt,(congrArg Fin.val eq).symm⟩⟩

variable {b : ℕ} {D : Finset ℕ}
def core (v : Aux b) : V b D := .inl v
def inner (i : Idx b) (r : Fin 3) : V b D := .inl (.inl (i,r))
def outer (r : Fin 3) : V b D := .inl (.inr (.inl r))
def pre (i : Idx b) (r : Fin 6) : V b D := .inl (.inr (.inr (.inl (i,r))))
def priv (i : Idx b) (r : Fin 4) : V b D := .inl (.inr (.inr (.inr (.inl (i,r)))))
def ref (r : Fin 2) : V b D := .inl (.inr (.inr (.inr (.inr (.inl r)))))
def sig (j : Physical b) (r : Fin 5) : V b D :=
  .inl (.inr (.inr (.inr (.inr (.inr (.inl (j,r)))))))
def rowSink (i : Idx b) (r : Fin 7) : V b D :=
  .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,r))))))))
def cellSink (s : Key b) (r : Fin 10) : V b D :=
  .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s,r)))))))))
def rowEnd (i : Idx b) (r : RowTag) : V b D :=
  .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,r))))))))))
def cellEnd (s : Key b) (r : CellTag) : V b D :=
  .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s,r)))))))))))

def owner (t : Tag b) := t.1.val
def col (t : Tag b) := t.2.1.val
def rt (i : Idx b) (r : RowTag) (j : Idx b) : Tag b := (i,j,.inl r)
def ct (i j : Idx b) (r : CellTag) : Tag b := (i,j,.inr r)

def start (r : RowTag → Fin 6) (c : CellTag → Fin 3) (t : Tag b) : V b D :=
  match t.2.2 with
  | .inl e => pre t.2.1 (r e)
  | .inr e => inner t.1 (c e)

def keyColumn (p : Physical b) : Key b := ⟨p.val,by have := p.isLt; omega⟩

def terminalKey (i j : Idx b) : CellTag → Key b
 | .inr (.inr (.inr _)) => keyColumn (phys i j)
 | _ => key i j

theorem terminalKeyInj (i : Idx b) {j l : Idx b} (t : CellTag)
    (e : terminalKey i j t = terminalKey i l t) : j = l := by
  rcases t with a|a|a|a
  · exact keyInj i e
  · exact keyInj i e
  · exact keyInj i e
  · exact physInj i (Fin.ext (Fin.mk.inj e))

def terminal (t : Tag b) : V b D :=
  match t.2.2 with
  | .inl e => rowEnd t.1 e
  | .inr e => cellEnd (terminalKey t.1 t.2.1 e) e

theorem uniquePairs (r : RowTag → Fin 6) (c : CellTag → Fin 3) :
    Function.Injective (fun t : Tag b => (start (D:=D) r c t,terminal (D:=D) t)) := by
  rintro ⟨i,j,u|u⟩ ⟨x,y,v|v⟩ h <;>
    simp [start,terminal,pre,inner,rowEnd,cellEnd] at h
  · obtain ⟨⟨rfl,_⟩,rfl,rfl⟩ := h; rfl
  · obtain ⟨⟨rfl,_⟩,e,rfl⟩ := h
    rw [terminalKeyInj i u e]

#print axioms tagCount
#print axioms budget
#print axioms privateSignals
#print axioms uniquePairs
end BitScale.Digits
