import BoundaryCone
import PlanarSep
import Virtual
import Compress

namespace Boundary
open KleinSwap BitScale Finset
variable {V R : Type} [Fintype V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G : V → V → Prop} {src : ℕ → V} {n : ℕ}

theorem binaryGeneration (cross : Alternating G src n) (rank : V → ℕ)
    (top : ∀ u v, G u v → rank u < rank v)
    (cover : ∀ v, ∃ a ≤ n, ∃ p, Walk G (src a) v p) (w : Edge V → R) :
    Generated G src n w := by
  obtain ⟨H,d,pos,att,best,adm,tight⟩ := virtualDistances G w src n rank top cover
  have valley := arcValley (w:=w) (d:=d) cross rank top pos.le att best
  exact generate (d:=d) ⟨adm,tight,valley⟩

def Inside (G : V → V → Prop) (H : V → V → Route V → Prop) (w : Edge V → R) :=
  ∀ s t p, H s t p → Optimal G w s t p

def SpanBinary (G : V → V → Prop) (H : V → V → Route V → Prop) (w : Edge V → R) :=
  ∃ (I : Type) (_ : Fintype I) (a : I → Edge V → ℤ) (φ : V → R) (c : I → R),
    (∀ i, Binary (a i)) ∧ (∀ i, Inside G H (a i)) ∧ (∀ i, 0 ≤ c i) ∧
    ∀ u v, G u v → w (u,v) = φ v - φ u + ∑ i, c i * (a i (u,v) : R)

theorem costLinear {I : Type} [Fintype I] (w : Edge V → R)
    (a : I → Edge V → ℤ) (φ : V → R) (c : I → R)
    (rep : ∀ u v, G u v → w (u,v) = φ v - φ u + ∑ i, c i * (a i (u,v) : R))
    {s t p} (h : Walk G s t p) :
    cost w p = φ t - φ s + ∑ i, c i * ((cost (a i) p : ℤ) : R) := by
  induction h with
  | nil => simp [cost]
  | @step x y t p e _ ih =>
    have z : cost w ((x,y)::p) = w (x,y)+cost w p := rfl
    have k (i) : cost (a i) ((x,y)::p) = a i (x,y)+cost (a i) p := rfl
    rw [z,ih,rep x y e]
    simp only [k,Int.cast_add,mul_add,sum_add_distrib]
    ring

theorem cone (cross : Alternating G src n) (rank : V → ℕ)
    (top : ∀ u v, G u v → rank u < rank v)
    (cover : ∀ v, ∃ a ≤ n, ∃ p, Walk G (src a) v p)
    (H : V → V → Route V → Prop)
    (valid : ∀ s t p, H s t p → Walk G s t p ∧ ∃ k ≤ n, src k = s)
    (w : Edge V → R) : Inside G H w ↔ SpanBinary G H w := by
  constructor
  · intro h
    obtain ⟨I,inst,a,φ,c,bin,keep,nn,rep⟩ := binaryGeneration cross rank top cover w
    refine ⟨I,inst,a,φ,c,bin,?_,nn,rep⟩
    intro i s t p req
    obtain ⟨k,hk,rfl⟩ := (valid s t p req).2
    exact keep i k hk t p (h _ _ _ req)
  · rintro ⟨I,inst,a,φ,c,_,keep,nn,rep⟩ s t p req
    have hp := (valid s t p req).1
    refine ⟨hp,fun q hq => ?_⟩
    rw [costLinear w a φ c rep hp,costLinear w a φ c rep hq]
    exact add_le_add le_rfl (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((keep i s t p req).2 q hq)) (nn i))

theorem peak [DecidableRel G] (cross : Alternating G src n) (rank : V → ℕ)
    (top : ∀ u v, G u v → rank u < rank v)
    (cover : ∀ v, ∃ a ≤ n, ∃ p, Walk G (src a) v p)
    (w : Edge V → ℝ) (pos : ∀ u v, G u v → 0 < w (u,v)) :
    ∃ z : Edge V → ℤ, (∀ u v, G u v → 1 ≤ z (u,v) ∧
       z (u,v) ≤ ((univ.filter (fun e : Edge V => G e.1 e.2)).card:ℤ)) ∧
      ∀ i ≤ n, ∀ t p, Optimal G w (src i) t p ↔ Optimal G z (src i) t p := by
  obtain ⟨I,inst,a,φ,c,bin,keep,_,rep⟩ := binaryGeneration cross rank top cover w
  obtain ⟨z,b,h⟩ := compressProfile G rank top w pos (fun s => ∃ i ≤ n, src i = s) a
    (fun i u v _ => bin i (u,v)) (by
      rintro i _ t p ⟨k,hk,rfl⟩
      exact keep i k hk t p) φ c rep
  exact ⟨z,b,fun i hi t p => h _ t p ⟨i,hi,rfl⟩⟩

#print axioms binaryGeneration
#print axioms cone
#print axioms peak
end Boundary
