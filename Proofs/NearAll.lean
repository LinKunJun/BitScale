import NearRate
import CrossListActual
namespace BitScale.Digits
open Real KleinSwap Fraction
theorem joined {b : ℕ} {D : Finset ℕ} (G : V b D → V b D → Prop)
    (w : Edge (V b D) → ℤ) : Joins G w := by
  intro g v z r L R inc a d e f
  obtain ⟨t,p,q,l,m,h,k,_,_,u,j⟩ := inc
  rw [u] at a d
  rw [j] at e f
  have edge : G z g := by
    have aux (x y : V b D) (s : Route (V b D)) (a : Walk G x y ((x,z)::(z,g)::s)) : G z g := by
      cases a with | step _ s => cases s with | step g1 _ => exact g1
    exact aux _ _ _ d.1
  exact ⟨t,p,q,(z,g)::p,⟨h,[(r.A,g)],l,L.gEnd,a⟩,⟨h,[(r.B,z),(z,g)],l,L.gEnd,d⟩,
    ⟨k,[(r.A,v)],m,R.vEnd,e⟩,⟨k,[(r.C,v)],m,R.vEnd,f⟩,
    ⟨.step edge h,[(r.B,z)],l,L.gEnd,d⟩⟩

theorem nearAll (ar : Survive.Cayley) :
    ∃ (c : ℝ) (N : ℕ), ∀ n ≥ N, ∃ (b : ℕ) (D : Finset ℕ),
      Fintype.card (V b D) ≤ n ∧
      Function.Injective (fun t : Tag b => (source (D:=D) t,terminal (D:=D) t)) ∧
      (∀ t, Walk (actualGraph b D) (source t) (terminal t) (requests (concreteArray b D) t)) ∧
      ∀ (w : Edge (V b D) → ℤ) (lost : Finset (Tag b)) (bits : ℕ),
        failed (concreteArray b D) (actualGraph b D) w lost →
        76*48^2*lost.card ≤ Fintype.card (Tag b) → Fits (actualGraph b D) w bits →
        (n:ℝ)^2 * exp (-c*√(log n)) ≤ bits := by
  obtain ⟨C,sp⟩ := Survive.sparseExpansion ar
  let A := 200+2*C
  refine ⟨(4*(A:ℝ)+10)*2,reserve A 2,fun n hn => ?_⟩
  obtain ⟨b,h,lo,hi⟩ := pickBudget A n hn
  obtain ⟨D,sz,_,loc⟩ := sp (K b)
  have lay := actualLayout b D
  refine ⟨b,D,(fitsReserve h sz).trans lo,uniquePairs rowStart cellStart,legal lay,?_⟩
  intro w lost bits win budget fit
  exact nearPenalty h lo hi (nearReal (joined _ _) lay loc lost win budget bits fit)
#print axioms nearAll
end BitScale.Digits
