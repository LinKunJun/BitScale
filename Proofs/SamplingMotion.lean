import SamplingJoin
namespace BitScale.Sampling
open Projected Finset
variable {G : Type} [AddCommGroup G]

abbrev Affine (A : G → Prop) :=
  {k : (G ≃+ G) × G // ∀ x, A (k.1 x + k.2) ↔ A x}

variable {A : G → Prop}
def frame (k : Affine A) (p : G) : Frame G := ⟨k.val.1,k.val.2,p⟩

theorem framePreserves (k : Affine A) (p : G) : preserves (frame k p) A := k.property

def onSteps (k : Affine A) : Equiv.Perm {g // A g} :=
  Equiv.subtypeEquiv (k.val.1.toEquiv.trans (Equiv.addRight k.val.2))
    (fun g => (k.property g).symm)

def after (l k : Affine A) : Affine A :=
  ⟨(k.val.1.trans l.val.1,l.val.1 k.val.2+l.val.2),by
    intro g
    change A (l.val.1 (k.val.1 g)+(l.val.1 k.val.2 + l.val.2)) ↔ A g
    rw [←add_assoc,←map_add,l.property,k.property]⟩

theorem compose (l k : Affine A) (g : {g // A g}) :
    onSteps (after l k) g = onSteps l (onSteps k g) := by
  apply Subtype.ext
  change l.val.1 (k.val.1 g.val)+(l.val.1 k.val.2+l.val.2) =
    l.val.1 (k.val.1 g.val+k.val.2)+l.val.2
  rw [map_add,add_assoc]

theorem afterInjective (l : Affine A) : Function.Injective (after l) := by
  intro a b e
  have h := Prod.mk.inj (congrArg Subtype.val e)
  apply Subtype.ext
  apply Prod.ext
  · ext x
    exact l.val.1.injective (DFunLike.congr_fun h.1 x)
  · exact l.val.1.injective (add_right_cancel h.2)

def entrance (k : Affine A) (t : G) (i : ℕ) (y : {g // A g}) : Equiv.Perm G :=
  (Equiv.addRight ((2*i) • y.val)).trans (k.val.1.toEquiv.trans (Equiv.addRight t))

def TransitiveSteps (A : G → Prop) :=
  ∀ i l : {g // A g}, ∃ k : Affine A, onSteps k i = l

noncomputable def frameMotion [Fintype (Affine A)] (trans : TransitiveSteps A) (i : ℕ) :
    Motion (Affine A) G {g // A g} where
  step := onSteps
  enter k t y := entrance k t i y
  translation k x y := (Equiv.addLeft (k.val.1 (x + (2*i) • y.val))).bijective
  transitive y a b := by
    obtain ⟨l,m⟩ := trans a b
    let e := Equiv.ofBijective (after l)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨afterInjective l,rfl⟩)
    refine ⟨e,fun k => ?_⟩
    change onSteps k y = a ↔ onSteps (after l k) y = b
    rw [compose,←m]
    exact (onSteps l).injective.eq_iff.symm

theorem onTrack [Fintype (Affine A)] (trans : TransitiveSteps A) (i : ℕ)
    (k : Affine A) (t x : G) (y : {g // A g}) :
    (frameMotion trans i).enter k t y x = Projected.entry (frame k t) (Projected.track x y.val i) ∧
    ((frameMotion trans i).step k y).val = step (frame k t) y.val := ⟨rfl,rfl⟩

theorem affineNonempty (A : G → Prop) : Nonempty (Affine A) :=
  ⟨⟨(AddEquiv.refl G,0),by intro x; simp⟩⟩

abbrev Line (R S : ℕ) := Fin (R*S) × Fin S
def height {R S : ℕ} (x : Fin R) (f : Line R S) : Fin (2*R*S) :=
  ⟨f.1.val+(f.2.val+1)*x.val,by
    have h := Nat.mul_le_mul f.2.isLt (Nat.le_of_lt x.isLt)
    change (f.2.val+1)*x.val ≤ S*R at h
    rw [Nat.mul_comm S R] at h
    rw [Nat.mul_assoc]
    omega⟩

theorem degree {R S : ℕ} (x : Fin R) (v : Fin (2*R*S)) :
    ((univ.filter (fun f => height (S:=S) x f = v)).card:ℝ) ≤ S := by
  have h : (univ.filter (fun f => height (S:=S) x f = v)).card ≤ (univ : Finset (Fin S)).card := by
    apply card_le_card_of_injOn Prod.snd (by intro _ _; exact mem_univ _)
    rintro ⟨c,l⟩ m ⟨d,k⟩ n e
    change l=k at e
    subst k
    have z := congrArg Fin.val ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm)
    exact Prod.ext (Fin.ext (Nat.add_right_cancel z)) rfl
  rw [card_univ,Fintype.card_fin] at h
  exact_mod_cast h

theorem lineCount (R S : ℕ) :
    (Fintype.card (Line R S):ℝ) = (Fintype.card (Fin R):ℝ)*(S:ℝ)^2 ∧
    (Fintype.card (Fin (2*R*S)):ℝ) = 2*Fintype.card (Fin R)*S := by
  simp only [Line,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  exact ⟨by ring,trivial⟩
#print axioms frameMotion
#print axioms onTrack
#print axioms degree
end BitScale.Sampling

namespace BitScale.Sampling
open Projected
variable {b Q : ℕ} [NeZero Q] [Fact (1 < Q)]
def permute (π : Equiv.Perm (Digits b)) (flip : Bool) : Word b Q ≃+ Word b Q where
  toFun x
    | none => if flip then -x none else x none
    | some j => x (some (π j))
  invFun x
    | none => if flip then -x none else x none
    | some j => x (some (π.symm j))
  left_inv := by intro x;funext j;cases j <;> cases flip <;> simp
  right_inv := by intro x;funext j;cases j <;> cases flip <;> simp
  map_add' := by intro x y;funext j;cases j <;> cases flip <;> simp [add_comm]

def shiftOne (f : Bool) : Word b Q
| none => if f then 1 else 0
| some _ => 0

theorem bitIff (x : ZMod Q) :
    (x.val = 0 ∨ x.val = 1) ↔ (x = 0 ∨ x = 1) := by
  constructor
  · rintro (a|a)
    · left; exact ZMod.val_injective _ (by rw [a,ZMod.val_zero])
    · right; exact ZMod.val_injective _ (by rw [a,ZMod.val_one])
  · rintro (rfl|rfl)
    · exact .inl ZMod.val_zero
    · exact .inr (ZMod.val_one _)

theorem bitFlip (x : ZMod Q) (f : Bool) :
    ((((if f then -x else x) + (if f then 1 else 0)) : ZMod Q).val = 0 ∨
     (((if f then -x else x) + (if f then 1 else 0)) : ZMod Q).val = 1) ↔
     (x.val=0 ∨ x.val=1) := by
  rw [bitIff,bitIff]
  cases f
  · simp
  · simp [neg_add_eq_zero,or_comm]

theorem movable (π : Equiv.Perm (Digits b)) (f : Bool) (x : Word b Q) :
    Balanced (permute π f x + shiftOne f) ↔ Balanced x := by
  unfold Balanced
  change (_ ∨ _) ∧ (∃ a : Equiv.Perm (Digits b), ∀ j,
    (x (some (π j)) + 0).val = (a j).1.val) ↔ _
  constructor
  · rintro ⟨h,a,v⟩
    refine ⟨(bitFlip (x none) f).mp h,π.symm.trans a,?_⟩
    intro j
    simpa using v (π.symm j)
  · rintro ⟨h,a,v⟩
    refine ⟨(bitFlip (x none) f).mpr h,π.trans a,?_⟩
    intro j
    simpa using v (π j)

theorem balancedTransitive : TransitiveSteps (Balanced (b:=b) (Q:=Q)) := by
  rintro ⟨x,u,p,v⟩ ⟨y,r,q,s⟩
  let π := q.trans p.symm
  obtain ⟨f,h⟩ : ∃ f : Bool,
      (if f then -x none else x none) + (if f then 1 else 0) = y none := by
    rcases (bitIff _).mp u with a|a <;> rcases (bitIff _).mp r with z|z
    · exact ⟨false,by simp [a,z]⟩
    · exact ⟨true,by simp [a,z]⟩
    · exact ⟨true,by simp [a,z]⟩
    · exact ⟨false,by simp [a,z]⟩
  refine ⟨⟨(permute π f,shiftOne f),movable π f⟩,?_⟩
  apply Subtype.ext
  change permute π f x + shiftOne f = y
  funext j
  cases j with
  | none => exact h
  | some j =>
    change x (some (π j)) + 0 = y (some j)
    rw [add_zero]
    apply ZMod.val_injective _
    simp [π,v,s]

theorem productTransitive {G T : Type} [AddCommGroup G] {A : G → Prop}
    (t : TransitiveSteps A) : TransitiveSteps (fun x : T → G => ∀ i, A (x i)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  choose k eq using fun i : T => t ⟨x i,hx i⟩ ⟨y i,hy i⟩
  let D : (T → G) ≃+ (T → G) := AddEquiv.piCongrRight (fun i => (k i).val.1)
  let z := fun i => (k i).val.2
  have ok (p : T → G) : (∀ i, A ((D p + z) i)) ↔ ∀ i, A (p i) :=
    forall_congr' (fun i => (k i).property (p i))
  refine ⟨⟨(D,z),ok⟩,?_⟩
  apply Subtype.ext
  change D x + z = y
  exact funext fun i => congrArg Subtype.val (eq i)
#print axioms balancedTransitive
#print axioms productTransitive
end BitScale.Sampling
