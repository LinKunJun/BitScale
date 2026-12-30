import PacketTrim
namespace BitScale.Projected.Array
open KleinSwap Sampling
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)
def useSite : Reservoir I D G H → Prop
  | .inl (.inl (.inl (.joint a i j))) => same T a i j
  | .inl (.inr (.meet a i j)) => same T a i j
  | _ => True

theorem inBasic (id : EqID I D) : useSite T (.inl (shut id)) := trivial

theorem closedSite {x y} (h : ext T x y) : useSite T (.inl y) := by
  cases h with
  | old a =>
    cases a with
    | last => trivial
    | old _ _ g => cases g <;> first | trivial | assumption
  | new a => cases a <;> first | trivial | assumption

theorem stripeStart (W : Wires T) (r : RowTag D) (i : I) :
    useSite T (.inl (rowRequest T W r i).s) := by
  rcases r with b|⟨u,v⟩|⟨d,⟨k,u,v⟩|⟨b,u⟩⟩
  · cases b <;> trivial
  · cases u <;> trivial
  · have f : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases f with rfl|rfl|rfl|rfl|rfl|rfl <;> cases u <;> trivial
  · trivial
variable (W : Wires T) (d0 : D) (Z : H → Prop)
    (top : ∀ a j, 1 < T.finalRank a j false)
    (hf : ∀ a s, T.allowed s ↔ T.projected (T.coords a s).1 ∧ Z (T.coords a s).2)
theorem inStart (t x) : useSite T ((packet T W d0 Z top hf).L t x) := by
  rcases t with ⟨r|c,h,s⟩
  · exact stripeStart T W r _
  · trivial
theorem inEnd (t x) : useSite T ((packet T W d0 Z top hf).E t x) := by
  rcases t with ⟨r|c,h,s⟩ <;> trivial
theorem inClosed (x y) (a : (packet T W d0 Z top hf).G x y) (_ : useSite T x) : useSite T y := by
  cases a with
  | old h => exact closedSite T h
  | first | second => trivial
abbrev Used := {x // useSite T x}
def baseSite : Used T := ⟨.inl (orig 0 .A),trivial⟩
noncomputable def smallPacket :=
  trimmed (packet T W d0 Z top hf) (useSite T) (baseSite T)
    (inStart T W d0 Z top hf) (inEnd T W d0 Z top hf) (inClosed T W d0 Z top hf)
#print axioms smallPacket
end BitScale.Projected.Array
