import PlanarLowerBook

namespace BitScale.PlaneBound
open KleinSwap (Edge Route Unique Walk cost)
variable {V : Type}

def adjacency (G : V → V → Prop) (x y : V) := G x y ∨ G y x

/-- A subdivided triangle, with one of the three paths of length two. -/
def triangle (G : V → V → Prop) :=
  ∃ x y z u, [x,y,z,u].Nodup ∧ adjacency G x y ∧ adjacency G y z ∧
    adjacency G z u ∧ adjacency G u x

/-- A subdivision of K₄, with paths x-u-w, z-v-w. -/
def tetrahedron (G : V → V → Prop) :=
  ∃ x y z w u v, [x,y,z,w,u,v].Nodup ∧
    adjacency G x y ∧ adjacency G x z ∧ adjacency G x u ∧ adjacency G u w ∧
    adjacency G y z ∧ adjacency G y w ∧ adjacency G z v ∧ adjacency G v w

def Hard (G : V → V → Prop) (strict : Bool) (d : ℕ) :=
  ∃ w : Edge V → ℝ, (∀ x y, G x y → 0 < w (x,y)) ∧
  ∀ z bits, Fits G z bits →
    (∀ x y p, x ≠ y → Meets strict G w x y p → Meets strict G z x y p) → d ≤ bits

theorem toReal {G : V → V → Prop} {w : Edge V → ℤ} {x y : V} {p : Route V} {c : Bool}
    (h : Meets c G w x y p) : Meets c G (fun e => (w e:ℝ)) x y p := by
  have eq (l : Route V) : cost (fun e => (w e:ℝ)) l = ((cost w l : ℤ):ℝ) := by
    induction l with
    | nil => simp [cost]
    | cons q l ih => simp [cost] at ih ⊢; exact ih
  cases c
  · change Optimal G w x y p at h
    refine ⟨h.1,fun q walk => ?_⟩
    rw [eq,eq];exact_mod_cast h.2 q walk
  · change Unique G w x y p at h
    refine ⟨h.1,fun q walk ne => ?_⟩
    rw [eq,eq];exact_mod_cast h.2 q walk ne

theorem growth {d bits : ℕ} (h : (2:ℤ)^d ≤ 2*(2^bits-1)) : d ≤ bits := by
  by_contra! small
  have t := pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (show bits+1 ≤ d by omega)
  rw [pow_succ] at t
  omega

end BitScale.PlaneBound

namespace BitScale.Chain
open Width PlaneBound V
variable {d : ℕ}

theorem shortLower (d : ℕ) (hd : 1 ≤ d) :
    Fintype.card (V d) ≤ 3*d+2 ∧ TwoPages (G (d:=d)) ∧
      TreeDecomposition (G (d:=d)) 2 ∧ triangle (G (d:=d)) ∧
      ∀ strict, PlaneBound.Hard (G (d:=d)) strict d := by
  obtain ⟨f,inj⟩ := size (d:=d)
  refine ⟨by simpa using Fintype.card_le_of_injective f inj,book d,width d,?_,?_⟩
  · let i : Fin d := ⟨0,hd⟩
    refine ⟨a,b i.castSucc,b i.succ,m i false,?_,.inl .first',.inl (.next i),
      .inl (.bm _ _),.inl (.ma _ _)⟩
    simp [Fin.ext_iff]
  intro strict
  refine ⟨fun e => (price e:ℝ),?_,?_⟩
  · intro x y e; dsimp only; exact_mod_cast pricePos x y e
  intro w bits fit keep
  have both {x y : V d} {p} (ne : x ≠ y) (h : Both strict price x y p) :
      Both strict w x y p :=
    ⟨keep _ _ _ ne (toReal h.1),keep _ _ _ (Ne.symm ne) (toReal h.2)⟩
  obtain ⟨a',b',c'⟩ := valid strict d
  have ok : Valid strict w :=
    ⟨fun i => both (by simp) (a' i),fun i j => both (by simp) (b' i j),
      fun i => both (by simp) (c' i)⟩
  exact growth (peak ok (2^bits-1) (by intro x y e; have := fit _ _ e;omega))
#print axioms shortLower
end BitScale.Chain

namespace BitScale.WidthThree
open Width PlaneBound V
variable {d : ℕ}

theorem dagLower (d : ℕ) (hd : 1 ≤ d) :
    Fintype.card (V d) ≤ 7*d+4 ∧ TwoPages (G (d:=d)) ∧
      TreeDecomposition (G (d:=d)) 3 ∧ tetrahedron (G (d:=d)) ∧
      (∀ x y : V d, G x y → level x < level y) ∧
      PlaneBound.Hard (G (d:=d)) true d := by
  obtain ⟨f,inj⟩ := size (d:=d)
  refine ⟨by simpa using Fintype.card_le_of_injective f inj,book d,width d,?_,
    fun _ _ => top,?_⟩
  · let i : Fin d := ⟨0,hd⟩
    exact ⟨A,B,V.X i,D i,s i,t i,by simp,.inr .ba,.inr (.xa i),.inr (.ua i),
      .inl (.ud i),.inl (.bx i),.inr (.db i),.inr (.vx i),.inl (.vd i)⟩
  refine ⟨fun e => (price e:ℝ),?_,?_⟩
  · intro x y e; dsimp only; exact_mod_cast positive x y e
  intro w bits fit keep
  have transfer {x y : V d} {p} (ne : x ≠ y) (h : KleinSwap.Unique G price x y p) :
      KleinSwap.Unique G w x y p := keep _ _ _ ne (toReal (c:=true) h)
  obtain ⟨a,b,c,g⟩ := valid d
  have ok : Valid w := by
    refine ⟨transfer (by simp) a,transfer (by simp) b,fun j => transfer (by simp) (c j),?_⟩
    intro i
    obtain ⟨u,v,x,y,z'⟩ := g i
    exact ⟨transfer (by simp) u,transfer (by simp) v,transfer (by simp) x,
      transfer (by simp) y,transfer (by simp) z'⟩
  have low := lower ok (2^bits-1) (by intro x y e; have := fit _ _ e;omega)
  exact growth (by have : (0:ℤ) < 2^d := by positivity
                   omega)
#print axioms dagLower
end BitScale.WidthThree
