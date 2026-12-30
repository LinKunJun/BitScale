import SnakeFinite
namespace BitScale.Sampling
open KleinSwap
variable {A D B C X U : Type} [AddCommGroup X] {Y : X → Prop}
    (T : Packet A D B C X U Y) (S : U → Prop) (v : {x // S x})
noncomputable def clip (x : U) : {x // S x} := by
  classical
  exact if h : S x then ⟨x,h⟩ else v

theorem clipVal (x : U) (p : S x) : (clip S v x).val = x := by simp [clip,p]

theorem fixedWalk (cl : ∀ x y, T.G x y → S x → S y)
    {x y p} (h : Walk T.G x y p) (s : S x) :
    S y ∧ ∀ e ∈ p, (clip S v e.1).val = e.1 ∧ (clip S v e.2).val = e.2 := by
  induction h with
  | nil => exact ⟨s,by simp⟩
  | @step x y z p a w ih =>
    have u := cl x y a s
    obtain ⟨l,r⟩ := ih u
    exact ⟨l,fun e h => by rcases List.mem_cons.mp h with rfl|h
                           · exact ⟨clipVal S v _ s,clipVal S v _ u⟩
                           · exact r e h⟩

variable (left : ∀ t x, S (T.L t x)) (right : ∀ t x, S (T.E t x))
  (cl : ∀ x y, T.G x y → S x → S y)
include left right cl in
theorem fixedSegment (t x y) : InBox Subtype.val (clip S v) (T.segment t x y) :=
  ⟨clipVal S v _ (left _ _),clipVal S v _ (right _ _),
    (fixedWalk T S v cl (T.win t x y).1 (left _ _)).2⟩

noncomputable def trimmed (left : ∀ t x, S (T.L t x)) (right : ∀ t x, S (T.E t x))
    (cl : ∀ x y, T.G x y → S x → S y) : Packet A D B C X {x // S x} Y where
  G := induced Subtype.val T.G
  w := restrict Subtype.val T.w
  pos := fun _ _ h => T.pos _ _ h
  L := fun t x => clip S v (T.L t x)
  E := fun t x => clip S v (T.E t x)
  li := by
    intro t x z h
    have e := congrArg Subtype.val h
    rw [clipVal S v _ (left _ _),clipVal S v _ (left _ _)] at e
    exact T.li _ e
  ei := by
    intro t x z h
    have e := congrArg Subtype.val h
    rw [clipVal S v _ (right _ _),clipVal S v _ (right _ _)] at e
    exact T.ei _ e
  part := fun t x y => mapPath (clip S v) (T.part t x y)
  win := fun t x y => downWinner (r:=T.segment t x y) (G:=T.G) (w:=T.w) (T.win t x y) (fixedSegment T S v left right cl t x y)
  displacement := by
    intro t x z p h
    have e := mapWalk h
    rw [clipVal S v _ (left _ _),clipVal S v _ (right _ _)] at e
    exact T.displacement _ _ _ _ e

variable [Fintype A] [Fintype D] [Fintype B] [Fintype C] [Fintype X] [Fintype {y // Y y}]
theorem heavyTrim {d b : ℕ} (pb : 0 < b) (h : T.Heavy d b) :
    (trimmed T S v left right cl).Heavy d b := by
  classical
  intro w fit
  let W := fun e : Edge U => if S e.1 then restrict (clip S v) w e else 1
  have small : Fits T.G W b := by
    intro x y a
    by_cases u : S x
    · simp only [W,u,↓reduceIte]
      exact fit _ _ (show induced Subtype.val T.G (clip S v x) (clip S v y) by
        unfold induced;rw [clipVal S v _ u,clipVal S v _ (cl _ _ a u)];exact a)
    · simp only [W,u,↓reduceIte]
      exact ⟨le_rfl,one_lt_pow₀ (by norm_num) pb.ne'⟩
  have eq {x y p} (walk : Walk T.G x y p) (sx : S x) :
      cost W p = cost w (mapPath (clip S v) p) := by
    induction walk with
    | nil => simp [cost,mapPath]
    | step a _ ih =>
      have z := ih (cl _ _ a sx)
      simp only [cost,List.map_cons,List.sum_cons,mapPath,W,sx,↓reduceIte,restrict] at z ⊢
      rw [z]
  obtain ⟨bad,mass,good⟩ := h _ small
  refine ⟨bad,mass,?_⟩
  intro t x y win
  apply good t x y
  refine ⟨(T.win t x y).1,fun q wq => ?_⟩
  have u := win.2 _ (downWalk wq (fixedWalk T S v cl wq (left _ _)).2)
  change cost W (T.part t x y) ≤ _
  rw [eq (T.win t x y).1 (left _ _),eq wq (left _ _)]
  exact u
#print axioms heavyTrim
end BitScale.Sampling
