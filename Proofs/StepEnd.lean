import StepSuffix
namespace BitScale.Sampling.Suffix
open KleinSwap
variable {U R X : Type} [AddCommGroup X]
variable (G : U → U → Prop) (A : X → Prop) (B : R → X → Request U)
def post (r : R) (x y : X) : Route (Space U R X) :=
  Two (.inl (B r x).t) (.inr (r,false,x+y)) (.inr (r,true,x+(y+y)))
def extended (r : R) (x y : X) : Request (Space U R X) :=
  ⟨.inl (B r x).s,.inr (r,true,x+(y+y)),lift (B r x).path ++ post B r x y⟩
theorem suffixWalk (r : R) (x y : X) (h : A y) :
    Walk (Arc G A B) (.inl (B r x).t) (.inr (r,true,x+(y+y))) (post B r x y) := by
  unfold post
  rw [←add_assoc]
  exact .step (.first _ _ _ h) (.step (.second _ _ _ h) (.nil _))
theorem wins {w : Edge U → ℤ} (r : R) (x y : X) (h : A y)
    (base : Wins G w (B r x))
    (pin : ∀ u p, Walk G (B r x).s (B r u).t p → x=u) :
    Wins (Arc G A B) (weight w) (extended B r x y) := by
  refine ⟨(liftWalk G A B base.1).join (suffixWalk G A B r x y h),?_⟩
  intro p walk
  obtain ⟨u,j,k,q,_,_,_,z,c⟩ := lastTwo G A B w walk
  obtain rfl := pin u q z
  have t : cost (weight w) (post B r x y) = 2 := by norm_num [post,Two,cost,weight]
  simp only [extended,cost_join,liftCost,t,c]
  exact add_le_add_left (base.2 q z) _
theorem recover (w : Edge (Space U R X) → ℤ) (r : R) (x y : X) (h : A y)
    (base : Walk G (B r x).s (B r x).t (B r x).path)
    (win : Wins (Arc G A B) w (extended B r x y)) :
    Wins G (restrict Sum.inl w) (B r x) :=
  localWinner (fun _ _ a => .old a) ⟨base,[],post B r x y,.nil _,suffixWalk G A B r x y h,rfl⟩ win

def old (q : Request U) : Request (Space U R X) := ⟨.inl q.s,.inl q.t,lift q.path⟩
theorem oldWins (w : Edge U → ℤ) (q : Request U) (win : Wins G w q) :
    Wins (Arc G A B) (weight w) (old q) := by
  refine ⟨liftWalk G A B win.1,?_⟩
  intro p h
  obtain ⟨a,z,rfl⟩ := pull G A B h
  simp only [old,liftCost]
  exact win.2 a z
theorem oldRecover (w : Edge (Space U R X) → ℤ) (q : Request U)
    (base : Walk G q.s q.t q.path) (win : Wins (Arc G A B) w (old q)) :
    Wins G (restrict Sum.inl w) q :=
  localWinner (fun _ _ a => .old a) ⟨base,[],[],.nil _,.nil _,by simp [old,lift]⟩ win
#print axioms wins
#print axioms recover
end BitScale.Sampling.Suffix
