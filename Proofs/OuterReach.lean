import ArrayMass
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale.Projected.Prices Base Channel
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)
def located (a : D) (g : G) : Global I D G H → Prop
  | .inl (.inl (.root i _)) | .inl (.inl (.privateV i _)) => pr T a i = g
  | .inr (.outer b x _) | .inr (.ref b x _) => b = a ∧ x = g
  | .inr (.meet b i j) => b = a → pr T a i = g ∧ pr T a j = g
  | .inr (.last b j _) => b = a → pr T a j = g
  | .inr (.sink (.local0 i)) => pr T a i = g
  | .inr (.sink (.link b i _)) => b = a → pr T a i = g
  | _ => True

theorem sinkLocated (a : D) (g : G) (id : EqID I D) (x)
    (h : located T a g x) (s : x = (four T id).x ∨ x = (four T id).y) :
    located T a g (shut id) := by
  cases id with
  | local0 i => rcases s with rfl|rfl <;> exact h
  | link b i j =>
    intro eq;subst b
    have f : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases f with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases s with rfl|rfl <;> first | exact h | exact h.2

theorem moveLocated (a : D) (g : G) {x y} (e : ext T x y)
    (h : located T a g x) : located T a g y := by
  cases e with
  | old u =>
    cases u with
    | last => trivial
    | old _ _ z => cases z <;> first | trivial | exact h
  | new u =>
    cases u with
    | start b i r v _ | detour b i =>
      change b = a ∧ pr T b i = g at h
      rw [h.1] at h;exact h.2
    | enter => exact h
    | firstG b i j s _ =>
      intro eq;subst b
      exact ⟨h,Eq.trans (Eq.symm s) h⟩
    | firstV b i j s _ =>
      intro eq;subst b
      exact ⟨Eq.trans s h,h⟩
    | nextG b i j k s _ =>
      intro eq;subst b
      exact ⟨(h rfl).1,Eq.trans (Eq.symm s) (h rfl).1⟩
    | nextV b i j k s _ =>
      intro eq;subst b
      exact ⟨Eq.trans s (h rfl).2,(h rfl).2⟩
    | doneG => exact fun e => (h e).1
    | doneV => exact fun e => (h e).2
    | emptyG | emptyV => exact fun _ => h
    | left id => exact sinkLocated T _ _ id _ h (.inl rfl)
    | right id => exact sinkLocated T _ _ id _ h (.inr rfl)

theorem rowMotion (W : Wires T) (d0 : D) (r : RowTag D) (i j : I) {p}
    (w : Walk (ext T) (rowRequest T W r i).s (rowRequest T W r j).t p) :
    pr T (rowAxis d0 r) i = pr T (rowAxis d0 r) j := by
  let a := rowAxis d0 r
  let g := pr T a i
  have keep {x y l} (walk : Walk (ext T) x y l) (h : located T a g x) : located T a g y := by
    induction walk with
    | nil => exact h
    | step z _ ih => exact ih (moveLocated T a g z h)
  have start : located T a g (rowRequest T W r i).s := by
    unfold g a
    rcases r with b|⟨u,v⟩|⟨d,⟨k,u,v⟩|⟨b,u⟩⟩
    · cases b <;> rfl
    · cases u <;> rfl
    · have f : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
      rcases f with rfl|rfl|rfl|rfl|rfl|rfl <;> cases u <;> first | rfl | exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have t := keep w start
  unfold g a at t
  symm
  rcases r with b|⟨u,v⟩|⟨d,⟨k,u,v⟩|⟨b,u⟩⟩
  · cases b <;> exact t
  · exact t
  · exact t rfl
  · exact t rfl
#print axioms rowMotion
end BitScale.Projected.Array
