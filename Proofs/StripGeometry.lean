import StripMatch
namespace BitScale.Strip
open KleinSwap Minor
variable {q : ℕ}
def xy (a : Vertex q) : ℝ × ℝ := ((a.1.val:ℝ),a.2.val+1)
def draw (x y : Vertex q) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*(xy x).1 + t*(xy y).1, (1-t)*(xy x).2 + t*(xy y).2)
def inside (p : ℝ × ℝ) (q : ℕ) :=
  0 < p.1 ∧ p.1 < 2*(q:ℝ)+2 ∧ 0 < p.2 ∧ p.2 < 2*(q:ℝ)+1

theorem xyInjective : Function.Injective (xy (q:=q)) := by
  intro a b h
  have e := Prod.mk.inj h
  simp at e
  exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)

theorem stepOrd {x y : Vertex q} (e : graph q x y) :
    y.1.val = x.1.val+1 ∧ (y.2.val = x.2.val ∨ (x.1.val%2=1 ∧ y.2.val=x.2.val+1)) :=
  ⟨e.2.1,e.2.2.2.2⟩

theorem pointDesc {x y : Vertex q} (e : graph q x y) (t : ℝ) (pos : 0 < t) (lt : t < 1) :
    (draw x y t).1 = x.1.val+t ∧
    (x.2.val:ℝ)+1 ≤ (draw x y t).2 ∧ (draw x y t).2 < (x.2.val:ℝ)+2 := by
  obtain ⟨h,s⟩ := stepOrd e
  simp only [draw,xy,h,Nat.cast_succ]
  refine ⟨by ring,?_⟩
  rcases s with s|⟨_,s⟩
  · rw [s];constructor <;> linarith
  · rw [s,Nat.cast_succ];constructor <;> linarith

theorem interior {x y : Vertex q} (e : graph q x y) (t : ℝ) (pos : 0 < t) (lt : t < 1) :
    inside (draw x y t) q := by
  obtain ⟨a,b,c⟩ := pointDesc e t pos lt
  have upper : (x.1.val:ℝ)+1 ≤ 2*q+2 := by exact_mod_cast (show x.1.val+1 ≤ 2*q+2 by have := (stepOrd e).1;omega)
  have lim : (x.2.val:ℝ)+1 ≤ 2*q := by exact_mod_cast x.2.isLt
  unfold inside
  exact ⟨by rw [a]; positivity,by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) x.2.val],by linarith⟩

theorem floorUnique {a b : ℕ} {z : ℝ} (al : (a:ℝ) ≤ z) (ah : z < a+1)
    (bl : (b:ℝ) ≤ z) (bh : z < b+1) : a=b := by
  have u : a < b+1 := by exact_mod_cast (al.trans_lt bh)
  have v : b < a+1 := by exact_mod_cast (bl.trans_lt ah)
  omega

theorem noVertex {x y : Vertex q} (e : graph q x y) (t : ℝ) (pos : 0 < t) (lt : t < 1)
    (v : Vertex q) : draw x y t ≠ xy v := by
  intro h
  have eq := (pointDesc e t pos lt).1
  rw [h] at eq
  change (v.1.val:ℝ) = _ at eq
  have a : x.1.val < v.1.val := by exact_mod_cast (show (x.1.val:ℝ) < v.1.val by linarith)
  have b : v.1.val < x.1.val + 1 := by exact_mod_cast (show (v.1.val:ℝ) < x.1.val+1 by linarith)
  omega

theorem noCross {x y a b : Vertex q} (e : graph q x y) (f : graph q a b)
    (t u : ℝ) (tp : 0 < t) (tl : t < 1) (up : 0 < u) (ul : u < 1)
    (h : draw x y t = draw a b u) : x=a ∧ y=b ∧ t=u := by
  obtain ⟨l,r,z⟩ := pointDesc e t tp tl
  rw [h] at l r z
  obtain ⟨i,j,k⟩ := pointDesc f u up ul
  have fst : x.1.val = a.1.val := floorUnique (z:=(draw a b u).1)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have snd : x.2.val = a.2.val := floorUnique (z:=(draw a b u).2-1)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have eq : x=a := Prod.ext (Fin.ext fst) (Fin.ext snd)
  subst a
  have tu : t=u := by linarith only [l,i]
  subst u
  have yy := (stepOrd e).1.trans (stepOrd f).1.symm
  have val := congrArg Prod.snd h
  simp only [draw,xy] at val
  have ys := mul_left_cancel₀ tp.ne' (add_left_cancel val)
  have yb : y.2.val = b.2.val := by exact_mod_cast add_right_cancel ys
  exact ⟨rfl,Prod.ext (Fin.ext yy) (Fin.ext yb),rfl⟩

theorem sources (x : Vertex q) : (¬∃ a, graph q a x) ↔ x.1.val = 0 := by
  constructor
  · intro h
    by_contra bad
    exact h ⟨(⟨x.1.val-1,by omega⟩,x.2),by
      unfold graph G; dsimp only [raw]; exact ⟨by omega,by omega,x.2.isLt,x.2.isLt,.inl rfl⟩⟩
  · rintro g ⟨a,e⟩
    have := topo e
    omega

theorem sinks (x : Vertex q) : (¬∃ b, graph q x b) ↔ x.1.val = 2*q+2 := by
  constructor
  · intro h
    by_contra bad
    exact h ⟨(⟨x.1.val+1,by omega⟩,x.2),by
      unfold graph G; dsimp only [raw]; exact ⟨by omega,by omega,x.2.isLt,x.2.isLt,.inl rfl⟩⟩
  · rintro g ⟨b,e⟩
    have := topo e
    omega
#print axioms noCross
#print axioms noVertex
#print axioms sources
#print axioms sinks
end BitScale.Strip
