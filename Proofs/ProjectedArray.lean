import ProjectedChain
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale BitScale.Projected.Prices

inductive Priv | o | l | r | z
deriving DecidableEq
inductive Signal | O | V | E | F | G
deriving DecidableEq

inductive Base (I D : Type)
 | root (i : I) (r : Channel)
 | privateV (i : I) (k : Priv)
 | signal (j : I) (k : Signal)
 | joint (axis : D) (u v : I)
 | final (axis : D) (j : I) (kind : Bool)
open Base Channel

structure ArrayData (I D G H : Type) [AddCommGroup I] [AddCommGroup G] [AddCommGroup H] where
  coords : D → I ≃+ (G × H)
  allowed : I → Prop
  projected : G → Prop
  projOK : ∀ a s, allowed s → projected (coords a s).1
  noAverage : Rigid projected 2
  M : ℕ
  rank : I → ℕ
  small : ∀ i, rank i < M
  finalRank : D → I → Bool → ℤ
  finalPos : ∀ a j b, 1 ≤ finalRank a j b

variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)

def pr (a : D) (i : I) := (T.coords a i).1
def active (i j : I) := T.allowed (j-i)
def same (a : D) (u v : I) := pr T a u = pr T a v
def up (u v : I) := T.rank u < T.rank v
def x (i j : I) := amount T.M (T.rank i) (T.rank j)
def k := scale T.M
def l (i : I) := base T.M (T.rank i)
def high (i : I) := peak T.M (T.rank i)
def e (u v : I) : ℤ := 4 + T.rank u + T.rank v

def lookup (r : Channel) (q : Entry) := match r with
  | A => q.A | B => q.B | C => q.C

def privatePrice (i : I) (m : Priv) : Entry :=
  let b := Prices.row (k T) (l T i) (high T i)
  match m with
  | .o => b.o | .l => b.l | .r => b.r | .z => b.z

def signalPrice (i j : I) (m : Signal) : Entry :=
  let b := cell (k T) (x T i j)
  match m with
  | .O => b.o | .V => b.v | .E => b.e | .F => b.f | .G => b.g

def potential (i : I) (r : Channel) : Base I D → ℤ
  | root _ _ => 0
  | privateV _ m => lookup r (privatePrice T i m)
  | signal j m => lookup r (signalPrice T i j m)
  | joint _ u v => lookup r (BitScale.entry (k T + e T u v) (2*x T i u) (x T i v))
  | final a j b => lookup r (if b then ⟨k T,k T - 2*x T i j,k T - 2*high T i⟩
      else ⟨k T,k T - 2*high T i,k T - x T i j⟩) + T.finalRank a j b

/-- The last extension price is the remaining difference to finalRank.
Selecting finalRank = last e + 1 realizes precisely the unit extension. -/
def fee : Edge (Base I D) → ℤ
 | (root i r,u) => potential T i r u
 | (privateV _ .o, _) => 1
 | (privateV i .l, _) => l T i - 1
 | (privateV i .z, signal j .G) => k T/2 - 2*x T i j
 | (signal _ _,joint _ u v) => e T u v
 | (signal _ _,final a j b) => T.finalRank a j b
 | (joint _ u v,joint _ y z) => e T y z - e T u v
 | (joint _ u v,final a j b) => T.finalRank a j b - e T u v
 | _ => 1

inductive BaseArc : Base I D → Base I D → Prop
 | personal (i r m) : (m = Priv.z → r ≠ A) → BaseArc (root i r) (privateV i m)
 | forward (i) : BaseArc (privateV i .o) (privateV i .l)
 | back (i) : BaseArc (privateV i .l) (privateV i .o)
 | direct (i j r m) : active T i j → BaseArc (root i r) (signal j m)
 | detour (i j) : active T i j → BaseArc (privateV i .z) (signal j .G)
 | firstG (a u v) : same T a u v → up T u v → BaseArc (signal u .G) (joint a u v)
 | firstV (a u v) : same T a u v → up T u v → BaseArc (signal v .V) (joint a u v)
 | nextG (a u v z) : same T a u z → up T v z → BaseArc (joint a u v) (joint a u z)
 | nextV (a u v z) : same T a z v → up T u z → BaseArc (joint a u v) (joint a z v)
 | doneG (a u v) : up T u v → e T u v < T.finalRank a u true → BaseArc (joint a u v) (final a u true)
 | doneV (a u v) : e T u v < T.finalRank a v false → BaseArc (joint a u v) (final a v false)
 | emptyG (a u) : BaseArc (signal u .G) (final a u true)
 | emptyV (a v) : BaseArc (signal v .V) (final a v false)

def reachable (i : I) (r : Channel) : Base I D → Prop
 | root j t => i=j ∧ r=t
 | privateV j m => i=j ∧ (m=Priv.z → r ≠ A)
 | signal j _ => active T i j
 | joint a u v => T.projected (pr T a u - pr T a i) ∧ same T a u v
 | final a j _ => T.projected (pr T a j - pr T a i)

theorem projectStep (i j : I) (a : D) (h : active T i j) :
    T.projected (pr T a j - pr T a i) := by
  simpa [pr,map_sub] using T.projOK a _ h

theorem nextOK (i : I) (r : Channel) {u v} (a : BaseArc T u v) (h : reachable T i r u) :
    reachable T i r v := by
  cases a with
  | personal j t m g =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,g⟩
  | forward | back => exact ⟨h.1,by simp⟩
  | direct j z t m g =>
    obtain ⟨rfl,rfl⟩ := h
    exact g
  | detour j z g => exact h.1.symm ▸ g
  | firstG a u v g _ => exact ⟨projectStep T i u a h,g⟩
  | firstV a u v g _ => exact ⟨by rw [show pr T a u = pr T a v from g]; exact projectStep T i v a h,g⟩
  | nextG a u v z g _ => exact ⟨h.1,g⟩
  | nextV a u v z g _ =>
    have eq : pr T a z = pr T a u := Eq.trans g (Eq.symm h.2)
    exact ⟨by rw [eq];exact h.1,g⟩
  | doneG => exact h.1
  | doneV a u v _ =>
    change T.projected (pr T a v - pr T a i)
    rw [← show pr T a u = pr T a v from h.2]
    exact h.1
  | emptyG | emptyV => exact projectStep T _ _ _ h

theorem feasibleArc (i : I) (r : Channel) {u v} (arc : BaseArc T u v) (h : reachable T i r u) :
    potential T i r v ≤ potential T i r u + fee T (u,v) := by
  cases arc with
  | personal j t m _ | direct j _ t m _ =>
    obtain ⟨rfl,rfl⟩ := h
    simp [fee,potential]
  | forward j =>
    have g : 2 ≤ l T i := (levels (T.small i) (T.small i)).1
    cases r <;> simp [fee,potential,lookup,privatePrice,row,BitScale.entry] <;> omega
  | back j =>
    obtain ⟨rfl,_⟩ := h
    have g : 2 ≤ l T i := (levels (T.small i) (T.small i)).1
    cases r <;> simp [fee,potential,lookup,privatePrice,row,BitScale.entry] <;> omega
  | detour j z _ =>
    obtain ⟨rfl,h⟩ := h
    have e : k T = 2 * 2^(T.M^2+7) := (levels (T.small i) (T.small i)).2.2.2.2
    cases r <;> simp [fee,potential,lookup,privatePrice,row,signalPrice,cell,BitScale.entry] at * <;> omega
  | firstG a u v _ g =>
    have b : 2*x T i u ≤ x T i v := innerOrder _ _ _ _ g
    cases r <;> simp [fee,potential,lookup,signalPrice,cell,BitScale.entry] <;> omega
  | firstV a u v _ g =>
    have b : 0 ≤ x T i u := by unfold x amount; positivity
    cases r <;> simp [fee,potential,lookup,signalPrice,cell,BitScale.entry] <;> omega
  | nextG a u v z _ g =>
    have b : 2*x T i v ≤ x T i z := innerOrder _ _ _ _ g
    have n : 0 ≤ x T i v := by unfold x amount; positivity
    cases r <;> simp [fee,potential,lookup,BitScale.entry] <;> omega
  | nextV a u v z _ g =>
    have b : 2*x T i u ≤ x T i z := innerOrder _ _ _ _ g
    have n : 0 ≤ x T i u := by unfold x amount; positivity
    cases r <;> simp [fee,potential,lookup,BitScale.entry] <;> omega
  | doneG a u v _ _ | doneV a u v _ =>
    have h1 : x T i u ≤ high T i := (levels (T.small i) (T.small u)).2.2.1
    have h2 : x T i v ≤ high T i := (levels (T.small i) (T.small v)).2.2.1
    have b : 0 ≤ x T i v := by unfold x amount; positivity
    cases r <;> simp [fee,potential,lookup,BitScale.entry] <;> omega
  | emptyG a u | emptyV a u =>
    have h1 : x T i u ≤ high T i := (levels (T.small i) (T.small u)).2.2.1
    have b : 0 ≤ x T i u := by unfold x amount; positivity
    cases r <;> simp [fee,potential,lookup,signalPrice,cell,BitScale.entry] <;> omega

theorem positive {u v} (arc : BaseArc T u v) : 0 < fee T (u,v) := by
  have size (i j : I) : 2 ≤ l T i ∧ l T i ≤ x T i j ∧ x T i j ≤ high T i ∧
      4*high T i < k T ∧ k T = 2 * 2^(T.M^2+7) := levels (T.small i) (T.small j)
  cases arc with
  | personal i r m _ =>
    have g := size i i
    cases r <;> cases m <;> simp [fee,potential,lookup,privatePrice,row,BitScale.entry] <;> omega
  | direct i j r m _ =>
    have g := size i j
    cases r <;> cases m <;> simp [fee,potential,lookup,signalPrice,cell,BitScale.entry] <;> omega
  | forward => exact one_pos
  | back i =>
    have g := size i i
    simp [fee];omega
  | detour i j _ =>
    have g := size i j
    simp [fee];omega
  | firstG | firstV => simp [fee,e]; omega
  | nextG a u v z _ g | nextV a u v z _ g =>
    unfold up at g
    simp [fee,e];omega
  | doneG _ _ _ _ g | doneV _ _ _ g => exact sub_pos.mpr g
  | emptyG | emptyV => exact T.finalPos _ _ _

theorem lower (i : I) (r : Channel) {u v p} (path : Walk (BaseArc T) u v p)
    (h : reachable T i r u) :
    reachable T i r v ∧ potential T i r v ≤ potential T i r u + cost (fee T) p := by
  induction path with
  | nil => simp [cost,h]
  | @step a b c p arc tail ih =>
    obtain ⟨reach,price⟩ := ih (nextOK T i r arc h)
    have le := feasibleArc T i r arc h
    refine ⟨reach,?_⟩
    change _ ≤ _ + (fee T (a,b) + cost (fee T) p)
    omega

#print axioms lower
#print axioms positive
end BitScale.Projected.Array
