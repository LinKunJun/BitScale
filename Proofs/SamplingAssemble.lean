import SamplingLayout
namespace BitScale.Sampling
open KleinSwap Projected
set_option synthInstance.maxSize 2048
variable {A B C D X V : Type} [AddCommGroup X] {Y : X → Prop} {k S : ℕ}
variable (T : Packet A D B C X V Y)
abbrev Trip (k S : ℕ) (Y : X → Prop) := Line (k+1) S × X × {y // Y y}

def origin (f : ℤ → ℤ → ℕ → Page A D B C X Y) (z : Trip k S Y) : Site V :=
  (0,intercept z.1,T.L (role (f (intercept z.1) (slope z.1) 0))
    (Projected.entry (pageFrame (f (intercept z.1) (slope z.1) 0)) z.2.1))

def dest (f : ℤ → ℤ → ℕ → Page A D B C X Y) (z : Trip k S Y) : Site V :=
  (k,intercept z.1+slope z.1*k,T.E (role (f (intercept z.1) (slope z.1) k))
    (Projected.output (pageFrame (f (intercept z.1) (slope z.1) k))
     (track z.2.1 z.2.2.val (k+1))))

theorem tripInj (f : ℤ → ℤ → ℕ → Page A D B C X Y)
    (rig : Rigid Y (2*(k+1))) (hk : 0 < k) :
    Function.Injective (fun z : Trip k S Y => (origin T f z,dest T f z)) := by
  rintro ⟨l,x,y⟩ ⟨m,u,v⟩ e
  have a := (Prod.mk.inj (Prod.mk.inj e).1).2
  have b := (Prod.mk.inj (Prod.mk.inj e).2).2
  have al : intercept l = intercept m := (Prod.mk.inj a).1
  have bl : intercept l + slope l*k = intercept m + slope m*k := (Prod.mk.inj b).1
  have sl : slope l = slope m := (lineUnique (i:=0) (j:=k) hk (by simpa) bl).2
  have lm : l=m := by
    unfold intercept at al
    unfold slope at sl
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  subst m
  have ex := T.li _ (Prod.mk.inj a).2
  have ey := T.ei _ (Prod.mk.inj b).2
  have h := distinctOD rig (by omega) (layout T f).F y.property v.property al
    (by exact bl) ex ey
  exact Prod.ext rfl (Prod.ext h.2.2.1 (Subtype.ext h.2.2.2))

variable [NeZero S]
theorem onLine (f : ℤ → ℤ → ℕ → Page A D B C X Y)
    (rig : Rigid Y (2*(k+1))) (M : ℤ) (pm : 0 ≤ M)
    (cap : ∀ u i x y, cost T.w (leg T u i x y).path ≤ M)
    (z : Trip k S Y) :
    ∃ p, let r : Request (Site V) := ⟨origin T f z,dest T f z,p⟩
         Wins (layout T f).graph ((layout T f).price M (k+1)) r ∧
         InBox inc (shrink (R:=k+1) (S:=S)) r ∧
         ∀ i : Fin (k+1), LocalCopy T.G (layout T f).graph
           (System.up i.val (intercept z.1+slope z.1*i.val))
           (leg T (f (intercept z.1) (slope z.1) i.val) i.val z.2.1 z.2.2) r := by
  let a := intercept z.1
  let l := slope z.1
  let P := fun i => (leg T (f a l i) i z.2.1 z.2.2).path
  have h := (layout T f).concatCert k rig z.2.1 z.2.2.val z.2.2.property a l
    (fun i _ => framePreserves _ _) P M pm (fun _ _ => T.pos)
  have legwin (i : ℕ) (_ : i < k+1) :
      Optimal T.G T.w (T.L (role (f a l i)) (point (f a l i) i z.2.1 z.2.2))
        (T.E (role (f a l i)) (Projected.output (pageFrame (f a l i))
          (track z.2.1 z.2.2.val (i+1)))) (P i) := by
    rw [pointShift]
    exact T.win _ _ _
  obtain ⟨p,winner,_,safe,copies⟩ := h legwin (fun i _ => cap _ _ _ _)
    (fun _ _ _ _ _ path => T.displacement _ _ _ _ path)
  refine ⟨p,winner,⟨fixLine z.1 _ ⟨Nat.zero_le _,by simp [origin]⟩,
    fixLine z.1 _ ⟨le_rfl,rfl⟩,fun e m => ⟨fixLine z.1 _ (safe e m).1,fixLine z.1 _ (safe e m).2⟩⟩,?_⟩
  intro i
  have copy := copies i (Nat.le_of_lt_succ i.isLt)
  simp only [layout] at copy
  rw [pointShift] at copy
  exact copy
#print axioms onLine
end BitScale.Sampling
