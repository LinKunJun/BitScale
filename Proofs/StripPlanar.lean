import StripAnnulus
namespace BitScale.Strip
open KleinSwap Minor
noncomputable section

variable {X : Type} {q : ℕ}
structure Drawing (H : X → X → Prop) (loc : X → Pt) (arc : X → X → ℝ → Pt) : Prop where
  inj : Function.Injective loc
  loopless : ∀ x, ¬ H x x
  continuous : ∀ x y, H x y → Continuous (arc x y)
  ends : ∀ x y, H x y → arc x y 0 = loc x ∧ arc x y 1 = loc y
  avoids : ∀ x y, H x y → ∀ t, 0 < t → t < 1 → ∀ v, arc x y t ≠ loc v
  separate : ∀ x y a b, H x y → H a b → ∀ t u, 0 < t → t < 1 → 0 < u → u < 1 →
      arc x y t = arc a b u → x=a ∧ y=b ∧ t=u

def planar (H : X → X → Prop) : Prop := ∃ loc arc, Drawing H loc arc

def oppositeSides (H : X → X → Prop) : Prop :=
  ∃ loc arc, ∃ width height : ℝ, Drawing H loc arc ∧ 0 < width ∧ 0 < height ∧
    (∀ x, 0 ≤ (loc x).1 ∧ (loc x).1 ≤ width ∧ 0 < (loc x).2 ∧ (loc x).2 < height) ∧
    (∀ x y, H x y → ∀ t, 0 < t → t < 1 →
        0 < (arc x y t).1 ∧ (arc x y t).1 < width ∧ 0 < (arc x y t).2 ∧ (arc x y t).2 < height) ∧
    (∀ x, (¬∃ y, H y x) ↔ (loc x).1 = 0) ∧ (∀ x, (¬∃ y, H x y) ↔ (loc x).1 = width)

theorem drawStrip (q : ℕ) : Drawing (graph q) xy draw := by
  refine ⟨xyInjective,fun x e => lt_irrefl _ (topo e),?_,?_,
    fun x y e => noVertex e,fun x y a b e f => noCross e f⟩
  · intro x y _
    unfold draw
    exact (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).prodMk
      (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))
  · intro x y _
    simp [draw]

theorem diskStrip (q : ℕ) : oppositeSides (graph q) := by
  refine ⟨xy,draw,2*q+2,2*q+1,drawStrip q,by positivity,by positivity,?_,
    fun x y e => interior e,?_,?_⟩
  · intro x
    simp only [xy]
    exact ⟨by positivity,by exact_mod_cast (show x.1.val ≤ 2*q+2 by omega),
      by positivity,by exact_mod_cast (show x.2.val+1 < 2*q+1 by omega)⟩
  · intro x
    rw [sources]
    simp [xy]
  · intro x
    rw [sinks]
    simp only [xy]
    exact_mod_cast (Iff.rfl : x.1.val = 2*q+2 ↔ x.1.val = 2*q+2)

theorem planeTwin (q : ℕ) : planar (twinG q) := by
  classical
  let turn (x y : Twin q) := if e : twinG q x y then color e else false
  let ark (x y : Twin q) := curve x y (turn x y)
  have val {x y : Twin q} (e : twinG q x y) : ark x y = curve x y (color e) := by simp [ark,turn,e]
  refine ⟨layout,ark,layoutInjective,fun x e => lt_irrefl _ (twinTopo e),
    fun x y _ => curveContinuous _,?_,?_,?_⟩
  · intro x y e
    rw [val e]; exact curveEnds e
  · intro x y e
    rw [val e]; exact twinNoVertex e
  · intro x y a b e f
    rw [val e,val f]
    exact twinNoCross e f

theorem oneDisk (π : Equiv.Perm (Fin q)) :
    oppositeSides (graph q) ∧ Fintype.card (Vertex q) = 4*q*(q+1)+2*q ∧
    (∀ x y, graph q x y → x.1.val < y.1.val) ∧
    (∀ x y, graph q x y → 1 ≤ weight π (x,y) ∧ weight π (x,y) ≤ (q:ℤ)+2) :=
  ⟨diskStrip _,vertexCount _,fun _ _ => topo,fun _ _ _ => peak π _⟩

theorem twoDisks (π : Equiv.Perm (Fin q)) :
    planar (twinG q) ∧ Fintype.card (Twin q) + 4*q = 8*q*(q+1) ∧
    (∀ x y, twinG q x y → (base x).1.val < (base y).1.val) ∧
    (∀ x y, twinG q x y → 1 ≤ twinW π (x,y) ∧ twinW π (x,y) ≤ (q:ℤ)+1) :=
  ⟨planeTwin _,twinCount _,fun _ _ => twinTopo,fun _ _ => twinPeak π⟩
#print axioms oneDisk
#print axioms twoDisks
end
end BitScale.Strip
