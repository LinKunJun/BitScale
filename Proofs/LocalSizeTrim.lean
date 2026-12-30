import SamplingInterface

namespace BitScale.Sampling.Packet
open Finset KleinSwap
open scoped Classical
noncomputable section
variable {A D B C X V : Type} [AddCommGroup X] {Y : X → Prop}

def shrink (U : Finset V) (e : Edge V) : Option (Edge ↥U) :=
  if h : e.1 ∈ U ∧ e.2 ∈ U then some (⟨e.1,h.1⟩,⟨e.2,h.2⟩) else none

def project (U : Finset V) (w : Edge V → ℤ) (e : Edge ↥U) := w (e.1.val,e.2.val)
def embed (U : Finset V) (p : Route ↥U) := p.map fun e => (e.1.val,e.2.val)
def clip (G : V → V → Prop) (U : Finset V) (x y : ↥U) := G x.val y.val

variable {G : V → V → Prop} {U : Finset V}
theorem takeWalk (sub : ∀ x y, G x y → y ∈ U) {x y p} (path : Walk G x y p)
    (hx : x ∈ U) (hy : y ∈ U) :
    Walk (clip G U) ⟨x,hx⟩ ⟨y,hy⟩ (p.filterMap (shrink U)) ∧
    embed U (p.filterMap (shrink U)) = p := by
  induction path with
  | nil => exact ⟨.nil _,rfl⟩
  | @step s v t p edge tail ih =>
    have hv := sub _ _ edge
    obtain ⟨walk,eq⟩ := ih hv hy
    have e : shrink U (s,v) = some (⟨s,hx⟩,⟨v,hv⟩) := by simp [shrink,hx,hv]
    rw [List.filterMap_cons,e]
    refine ⟨.step edge walk,?_⟩
    change (s,v)::embed U (p.filterMap (shrink U)) = _
    rw [eq]

theorem fromWalk {x y p} (path : Walk (clip G U) x y p) : Walk G x.val y.val (embed U p) := by
  induction path with
  | nil => exact .nil _
  | step edge _ ih => exact .step edge ih

theorem costProject (U : Finset V) (w : Edge V → ℤ) (p : Route ↥U) :
    cost (project U w) p = cost w (embed U p) := by simp only [embed,cost,List.map_map]; rfl

theorem trimOpt (sub : ∀ x y, G x y → y ∈ U) {x y p} (path : Walk G x y p)
    (hx : x ∈ U) (hy : y ∈ U) (w : Edge V → ℤ) :
    Optimal (clip G U) (project U w) ⟨x,hx⟩ ⟨y,hy⟩ (p.filterMap (shrink U)) ↔
      Optimal G w x y p := by
  obtain ⟨walk,eq⟩ := takeWalk sub path hx hy
  constructor
  · rintro ⟨_,best⟩
    refine ⟨path,fun q hq => ?_⟩
    obtain ⟨a,b⟩ := takeWalk sub hq hx hy
    have h := best _ a
    rwa [costProject,costProject,eq,b] at h
  · rintro ⟨_,best⟩
    refine ⟨walk,fun q hq => ?_⟩
    rw [costProject,costProject,eq]
    exact best _ (fromWalk hq)

variable (P : Packet A D B C X V Y) (U : Finset V)
  (sub : ∀ x y, P.G x y → y ∈ U)
  (mem : ∀ t x, P.L t x ∈ U ∧ P.E t x ∈ U)

def trim : Packet A D B C X ↥U Y where
  G := clip P.G U
  w := project U P.w
  pos := fun x y h => P.pos _ _ h
  L := fun t x => ⟨P.L t x,(mem t x).1⟩
  E := fun t x => ⟨P.E t x,(mem t x).2⟩
  li := fun t _ _ e => P.li t (congrArg Subtype.val e)
  ei := fun t _ _ e => P.ei t (congrArg Subtype.val e)
  part := fun t x y => (P.part t x y).filterMap (shrink U)
  win := fun t x y => (trimOpt sub (P.win t x y).1 (mem t x).1 (mem t _).2 P.w).mpr (P.win t x y)
  displacement := fun t x z p h => P.displacement t x z _ (fromWalk h)

def inflate (z : Edge ↥U → ℤ) (e : Edge V) :=
  if h : e.1 ∈ U ∧ e.2 ∈ U then z (⟨e.1,h.1⟩,⟨e.2,h.2⟩) else 1

theorem inflateFits (z : Edge ↥U → ℤ) (b : ℕ) (bp : 0 < b) (fit : Fits (clip G U) z b) :
    Fits G (inflate U z) b := by
  intro x y edge
  unfold inflate
  split
  · rename_i both
    exact fit _ _ edge
  · exact ⟨le_rfl,one_lt_pow₀ (by norm_num) bp.ne'⟩

theorem trimWins (z : Edge ↥U → ℤ) (t x y) :
    Wins (P.trim U sub mem).G z ((P.trim U sub mem).segment t x y) ↔
      Wins P.G (inflate U z) (P.segment t x y) := by
  have h := trimOpt sub (P.win t x y).1 (mem t x).1 (mem t _).2 (inflate U z)
  have eq : project U (inflate U z) = z := by
    funext e
    simp [project,inflate,e.1.property,e.2.property]
  rw [eq] at h
  exact h

variable [Fintype A] [Fintype D] [Fintype B] [Fintype C] [Fintype X] [Fintype {y // Y y}]

theorem trimHeavy (d b : ℕ) (bp : 0 < b) (h : P.Heavy d b) :
    (P.trim U sub mem).Heavy d b := by
  intro z fit
  obtain ⟨bad,loss,ok⟩ := h _ (inflateFits U z b bp fit)
  exact ⟨bad,loss,fun t x y win => ok t x y ((trimWins P U sub mem z t x y).mp win)⟩
#print axioms trimHeavy
end
end BitScale.Sampling.Packet
