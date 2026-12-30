import NearView
namespace BitScale.Digits
open Fraction KleinSwap Finset
open scoped Classical
variable {b : ℕ} {D : Finset ℕ}
abbrev Mode (b : ℕ) := Option (Idx b) × Fin 6
def ir (r : Fin 3) : Fin 6 := ⟨r.val,by omega⟩
def er (r : Fin 3) : Fin 6 := ⟨3+r.val,by omega⟩
def insideM (i : Idx b) (r : Fin 3) : Mode b := (some i,ir r)
def outsideM (r : Fin 6) : Mode b := (none,r)
def Z (b : ℕ) := scale (M b)
def L (i : Idx b) := levelL (M b) i.val
def H (i : Idx b) := levelH (M b) i.val
def X (i : Idx b) (j : Physical b) := levelX (M b) i.val j.val
def localPrice (i : Idx b) (r : Fin 6) (a : Fin 4) :=
  match a with
  | 0 => Z b
  | 1 => if r=2 ∨ r=5 then Z b + 1-L i else Z b+1
  | 2 => if r=2 ∨ r=4 ∨ r=5 then Z b-H i else Z b
  | 3 => Z b/2
def colPrice (i : Idx b) (r : Fin 6) (j : Physical b) (a : Fin 5) :=
  match a with
  | 0 => Z b
  | 1 => if r=2 then Z b-X i j else Z b
  | 2 => if r=0 then Z b else Z b-X i j
  | 3 => if r=0 then Z b else if r=1 then Z b-X i j else Z b-2*X i j
  | 4 => if r=0 then Z b else Z b-2*X i j
def rowCharge (i : Idx b) (d : Fin 7) (a : Fin 4) :=
  match d,a with
  | 0,3 => 3*Z b-Z b/2
  | 1,1 => 2*Z b-1
  | 2,1 => 2*Z b-1+L i
  | 5,2 => 2*Z b+H i
  | _,_ => 2*Z b
def sigCharge (s : Key b) (d : Fin 10) (j : Physical b) (a : Fin 5) :=
  let x := levelX (M b) (s.val-j.val) j.val
  match d,a with
  | 2,2 | 4,3 | 8,1 => 2*Z b+x
  | 6,4 => 2*Z b+2*x
  | _,_ => 2*Z b
noncomputable def rowValue (b : ℕ) (r : Fin 6) (d : Fin 7) :=
  let test := match d with
    | 0 => r=1 ∨ r=2
    | 1 => r=0 ∨ r=3
    | 2 => r=2 ∨ r=5
    | 3 => r=4 ∨ r=5
    | 4 => r=0 ∨ r=3
    | 5 => r=2 ∨ r=4
    | 6 => r=3 ∨ r=5
  if test then 3*Z b else 0
def cellValue (i : Idx b) (j : Physical b) (r : Fin 6) (d : Fin 10) :=
  let z := 3*Z b
  match d with
  | 0 => if r=0 ∨ r=1 then z else 0
  | 1 => if r=0 then z else if r=2 then z-X i j else 0
  | 2 => if r=1 ∨ r=2 then z else 0
  | 3 => if r=0 then z else if r=1 then z-X i j else 0
  | 4 => if r=1 then z else if r=2 then z-X i j else 0
  | 5 => if r=0 then z else if r=2 then z-2*X i j else 0
  | 6 => if r=1 ∨ r=2 then z else 0
  | 7 => z
  | 8 => if r=0 then z+L i else if r=2 then z else 0
  | 9 => if r=0 then z else if r=2 then z-H i else 0

noncomputable def sinkVal (q : Mode b) (s : Key b) (d : Fin 10) :=
  match q.1 with
  | none => 0
  | some i => if h : ∃ j, key i j = s then cellValue i (phys i h.choose) q.2 d else 0
theorem sinkAt (i j : Idx b) (r : Fin 6) (d : Fin 10) :
    sinkVal (some i,r) (key i j) d = cellValue i (phys i j) r d := by
  have h : ∃ u, key i u = key i j := ⟨j,rfl⟩
  simp only [sinkVal,dite_eq_left h,keyInj i h.choose_spec]
theorem otherSink {i j k : Idx b} (ne : k ≠ i) (reach : ∃ u, phys k u = phys i j)
    (r : Fin 6) (d : Fin 10) : sinkVal (some k,r) (key i j) d = 0 := by
  obtain ⟨u,e⟩ := reach
  have h : ¬∃ v, key k v = key i j := by
    rintro ⟨v,t⟩
    exact (privateSignals k i v j t (fun eq => ne (Prod.mk.inj eq).1)).1 u e
  simp [sinkVal,h]
theorem levelsNear (i : Idx b) (j : Physical b) :
    2 ≤ L i ∧ L i ≤ X i j ∧ X i j ≤ H i ∧ 4*H i < Z b ∧ Z b = 2*2^((M b)^2+7) := by
  have ib : i.val < M b := i.isLt.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have t := localBounds ib j.isLt
  exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,by unfold Z scale;rw [mul_comm,←pow_succ]⟩
theorem rowBounds (i : Idx b) : 2 ≤ L i ∧ L i ≤ H i ∧ 4*H i < Z b ∧ Z b = 2*2^((M b)^2+7) := by
  obtain ⟨a,c,d,e,f⟩ := levelsNear i (phys i i)
  exact ⟨a,c.trans d,e,f⟩
def timeOf : Point b → ℤ
  | .priv _ r => if r=1 then 1 else 0
  | .inX u v | .outX u v => clock u v
  | .cellTail .. | .rowTail .. => cap b
  | _ => 0
def charge : Point b → Point b → ℤ
  | .pre ..,_ => 1
  | .inner _ r,.priv i a => localPrice i (ir r) a
  | .outer r,.priv i a => localPrice i (er r) a
  | .inner i r,.sig j a => colPrice i (ir r) j a
  | .outer _,.ref s => if s=0 then Z b/2 else Z b
  | .priv _ 0,.priv _ 1 => 1
  | .priv i 1,.priv _ 0 => L i-1
  | .ref 0,.priv i 2 => Z b/2-H i
  | .priv i 3,.sig j 4 => Z b/2-2*X i j
  | .priv _ a,.rowSink i d => rowCharge i d a
  | .ref s,.rowSink .. => if s=0 then 3*Z b-Z b/2 else 2*Z b
  | .sig j a,.cellSink k d => sigCharge k d j a
  | .priv i _,.cellSink _ d => if d=8 then 2*Z b-1+L i else 2*Z b
  | _,.rowEnd .. | _,.cellEnd .. => 1
  | x,y => timeOf y-timeOf x
def price (e : Edge (V b D)) := charge (view e.1) (view e.2)
end BitScale.Digits
