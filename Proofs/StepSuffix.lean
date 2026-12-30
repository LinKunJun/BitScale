import OuterReach
namespace BitScale.Sampling.Suffix
open KleinSwap
variable {U R X : Type} [AddCommGroup X]
abbrev Space (U R X : Type) := U ⊕ (R × Bool × X)
variable (G : U → U → Prop) (A : X → Prop) (B : R → X → Request U)
inductive Arc : Space U R X → Space U R X → Prop
  | old {u v} : G u v → Arc (.inl u) (.inl v)
  | first (r x y) : A y → Arc (.inl (B r x).t) (.inr (r,false,x+y))
  | second (r x y) : A y → Arc (.inr (r,false,x)) (.inr (r,true,x+y))
def weight (w : Edge U → ℤ) : Edge (Space U R X) → ℤ
  | (.inl x,.inl y) => w (x,y)
  | _ => 1
def lift (p : Route U) : Route (Space U R X) := p.map fun e => (.inl e.1,.inl e.2)
theorem liftWalk {s t p} (h : Walk G s t p) :
    Walk (Arc G A B) (.inl s) (.inl t) (lift p) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step (.old e) ih
theorem liftCost (w : Edge U → ℤ) (p : Route U) :
    cost (weight (R:=R) (X:=X) w) (lift p) = cost w p := by
  simp [lift,cost,List.map_map,Function.comp_def,weight]
theorem pull {s t p} (h : Walk (Arc G A B) (.inl s) (.inl t) p) :
    ∃ q, Walk G s t q ∧ p = lift q := by
  induction p generalizing s with
  | nil => cases h;exact ⟨[],.nil _,rfl⟩
  | cons e p ih =>
    cases h with
    | step a g =>
      cases a with
      | old z =>
        obtain ⟨q,w,rfl⟩ := ih g
        exact ⟨_::q,.step z w,rfl⟩
      | first =>
        cases g with
        | step z w => cases z with | second => cases w with | step e _ => cases e
theorem lastTwo (w : Edge U → ℤ) {s r t p}
    (h : Walk (Arc G A B) (.inl s) (.inr (r,true,t)) p) :
    ∃ x y z q, A y ∧ A z ∧ t=x+y+z ∧ Walk G s (B r x).t q ∧
      cost (weight w) p = cost w q + 2 := by
  induction p generalizing s with
  | nil => cases h
  | cons e p ih =>
    cases h with
    | step a g =>
      cases a with
      | old z =>
        obtain ⟨x,y,u,q,f,b,e,walk,c⟩ := ih g
        refine ⟨x,y,u,_::q,f,b,e,.step z walk,?_⟩
        simp only [cost,List.map_cons,List.sum_cons,weight] at c ⊢
        omega
      | first r' x y hy =>
        cases g with
        | step z w' =>
          cases z with
          | second _ _ t' ht =>
            cases w' with
            | nil => exact ⟨x,y,t',[],hy,ht,rfl,.nil _,by norm_num [cost,weight]⟩
            | step e _ => cases e
#print axioms lastTwo
end BitScale.Sampling.Suffix
