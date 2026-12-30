import SamplingInterface
namespace BitScale.Sampling
open KleinSwap Projected

variable {V U : Type}
def mapPath (f : V → U) (p : Route V) : Route U := p.map (fun e => (f e.1,f e.2))
def mapReq (f : V → U) (r : Request V) : Request U :=
  ⟨f r.s,f r.t,mapPath f r.path⟩
def induced (f : V → U) (G : U → U → Prop) (x y : V) := G (f x) (f y)

theorem imageCost (f : V → U) (w : Edge U → ℤ) (p : Route V) :
    cost w (mapPath f p) = cost (restrict f w) p := by
  unfold mapPath cost restrict
  simp [List.map_map,Function.comp_def]

theorem mapWalk {f : V → U} {G : U → U → Prop} {x y p}
    (h : Walk (induced f G) x y p) : Walk G (f x) (f y) (mapPath f p) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step e ih

def InBox (up : V → U) (dn : U → V) (r : Request U) :=
  up (dn r.s) = r.s ∧ up (dn r.t) = r.t ∧
    ∀ e ∈ r.path, up (dn e.1) = e.1 ∧ up (dn e.2) = e.2

theorem downWalk {up : V → U} {dn : U → V} {G : U → U → Prop} {x y p}
    (h : Walk G x y p) (fix : ∀ e ∈ p, up (dn e.1) = e.1 ∧ up (dn e.2) = e.2) :
    Walk (induced up G) (dn x) (dn y) (mapPath dn p) := by
  induction h with
  | nil => exact .nil _
  | @step a b t p e _ ih =>
    have h := fix (a,b) (by simp)
    change up (dn a)=a ∧ up (dn b)=b at h
    exact .step (by unfold induced;rw [h.1,h.2]; exact e) (ih (fun e he => fix e (by simp [he])))

theorem downWinner {up : V → U} {dn : U → V} {G : U → U → Prop}
    {r : Request U} {w : Edge U → ℤ}
    (h : Wins G w r) (fix : InBox up dn r) :
    Wins (induced up G) (restrict up w) (mapReq dn r) := by
  have eq : mapPath up (mapPath dn r.path) = r.path := by
    unfold mapPath
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id _)
    intro e he
    exact Prod.ext (fix.2.2 e he).1 (fix.2.2 e he).2
  refine ⟨downWalk h.1 fix.2.2,?_⟩
  intro p hp
  have e := mapWalk hp
  change Walk G (up (dn r.s)) (up (dn r.t)) _ at e
  rw [fix.1,fix.2.1] at e
  change cost (restrict up w) (mapPath dn r.path) ≤ cost (restrict up w) p
  rw [←imageCost,←imageCost,eq]
  exact h.2 _ e

theorem downCopy {Z : Type} {g : Z → Z → Prop} {G : U → U → Prop}
    {up : V → U} {dn : U → V} {f : Z → U} {p : Request Z} {r : Request U}
    (copy : LocalCopy g G f p r) (fix : InBox up dn r) :
    LocalCopy g (induced up G) (dn ∘ f) p (mapReq dn r) := by
  obtain ⟨a,l,s,pre,post,e⟩ := copy
  have b := fix.2.2
  rw [e] at b
  refine ⟨a,_,_,downWalk pre (fun i hi => b i (by simp [hi])),
    downWalk post (fun i hi => b i (by simp [hi])),?_⟩
  simp [mapReq,mapPath,e,List.map_map,Function.comp_def]

theorem downInjective {J : Type} {r : J → Request U} {up : V → U} {dn : U → V}
    (fix : ∀ j, InBox up dn (r j))
    (inj : Function.Injective (fun j => ((r j).s,(r j).t))) :
    Function.Injective (fun j => ((mapReq dn (r j)).s,(mapReq dn (r j)).t)) := by
  intro i j e
  have a := congrArg up (Prod.mk.inj e).1
  have b := congrArg up (Prod.mk.inj e).2
  simp only [mapReq,(fix i).1,(fix j).1,(fix i).2.1,(fix j).2.1] at a b
  exact inj (Prod.ext a b)
end BitScale.Sampling
