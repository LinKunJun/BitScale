import CrossList
namespace BitScale.Digits
open KleinSwap Fraction Finset
variable {b : ℕ} {D : Finset ℕ}

def rowX (b : ℕ) (D : Finset ℕ) :=
  (univ : Finset (Idx b × Idx b)).filter fun e => e.1.val < e.2.val ∧ e.2.val-e.1.val ∈ D

def cellX (b : ℕ) (D : Finset ℕ) :=
  (univ : Finset (Physical b × Physical b)).filter fun e => (e.1.val,e.2.val) ∈ crossings (2^b) b D

def rowJoint (D : Finset ℕ) (i j : Idx b) : V b D :=
  if h : j.val-i.val ∈ D then .inr (.inr (i,⟨j.val-i.val,h⟩)) else inner i 0

def cellJoint (D : Finset ℕ) (i j : Physical b) : V b D :=
  if h : (i.val,j.val) ∈ crossings (2^b) b D then .inr (.inl ⟨(i.val,j.val),h⟩) else sig i 0

def rowTail (D : Finset ℕ) (i : Idx b) (s : Bool) : V b D :=
  .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,s))))))))))))
def cellTail (D : Finset ℕ) (i : Physical b) (s : Bool) : V b D :=
  .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i,s))))))))))))

def concreteArray (b : ℕ) (D : Finset ℕ) : Array b D :=
  ⟨chainLines (rowX b D) (rowJoint D) (fun i => (nodes i).r) (fun i => (nodes i).l)
    (fun i => rowTail D i false) (fun i => rowTail D i true),
   chainLines (cellX b D) (cellJoint D) (fun j => (cols j).g) (fun j => (cols j).v)
    (fun i => cellTail D i false) (fun i => cellTail D i true)⟩

def actualGraph (b : ℕ) (D : Finset ℕ) (x y : V b D) :=
  (∃ i, (x=(roots i).A ∨ x=(roots i).C) ∧ (y=(nodes i).o ∨ y=(nodes i).r)) ∨
    ∃ t, (x,y) ∈ requests (concreteArray b D) t

theorem linkWalk {U : Type} {G : U → U → Prop}
    (s t : U) (l : List U) (h : ∀ x y, (x,y) ∈ links s t l → G x y) :
    Walk G s t (links s t l) := by
  induction l generalizing s with
  | nil => exact .step (h s t (by simp [links])) (.nil _)
  | cons a l ih =>
    rw [links] at h ⊢
    exact .step (h _ _ (by simp)) (ih a (fun x y m => h _ _ (List.mem_cons_of_mem _ m)))

theorem rowUse (i : Idx b) (r : RowTag) (x y : V b D)
    (h : (x,y) ∈ ((concreteArray b D).row i r).1) : actualGraph b D x y :=
  .inr ⟨rt i r i,by simp [requests,rt,h]⟩

theorem cellUse (i j : Idx b) (r : CellTag) (x y : V b D)
    (h : (x,y) ∈ ((concreteArray b D).cell i j r).1) : actualGraph b D x y :=
  .inr ⟨ct i j r,by simp [requests,ct,h]⟩

theorem rowG (i : Idx b) :
    Walk (actualGraph b D) (nodes i).r ((concreteArray b D).rowLine i).gEnd
      ((concreteArray b D).rowLine i).gLine :=
  linkWalk _ _ _ fun x y h => rowUse i (rowChain 0) x y (List.mem_cons_of_mem _ h)

theorem rowV (i : Idx b) :
    Walk (actualGraph b D) (nodes i).l ((concreteArray b D).rowLine i).vEnd
      ((concreteArray b D).rowLine i).vLine :=
  linkWalk _ _ _ fun x y h => rowUse i (rowChain 2) x y (List.mem_cons_of_mem _ h)

theorem cellG (i j : Idx b) :
    Walk (actualGraph b D) (cols (phys i j)).g ((concreteArray b D).cellLine (phys i j)).gEnd
      ((concreteArray b D).cellLine (phys i j)).gLine :=
  linkWalk _ _ _ fun x y h => cellUse i j (cellChain 0) x y (List.mem_cons_of_mem _ h)

theorem cellV (i j : Idx b) :
    Walk (actualGraph b D) (cols (phys i j)).v ((concreteArray b D).cellLine (phys i j)).vEnd
      ((concreteArray b D).cellLine (phys i j)).vLine :=
  linkWalk _ _ _ fun x y h => cellUse i j (cellChain 2) x y (List.mem_cons_of_mem _ h)

theorem directWalk {U : Type} {G : U → U → Prop} (s x t : U)
    (h : ∀ a b, (a,b) ∈ Two s x t → G a b) :
    Walk G s t (Two s x t) :=
  .step (h _ _ (by simp [Two])) (.step (h _ _ (by simp [Two])) (.nil _))

theorem chainWalk {U : Type} {G : U → U → Prop} {L : Lines U}
    (r : Roots U) (g v z : U) (i : Fin 4)
    (hg : Walk G g L.gEnd L.gLine) (hv : Walk G v L.vEnd L.vLine)
    (h : ∀ x y, (x,y) ∈ chainPath L r g v z i → G x y) :
    Walk G (if i=0 ∨ i=2 then r.A else if i=1 then r.B else r.C) (chainEnd L i)
      (chainPath L r g v z i) := by
  have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases c with rfl|rfl|rfl|rfl
  · exact .step (h _ _ (by simp [chainPath])) hg
  · exact .step (h _ _ (by simp [chainPath])) (.step (h _ _ (by simp [chainPath])) hg)
  · exact .step (h _ _ (by simp [chainPath])) hv
  · exact .step (h _ _ (by simp [chainPath])) hv
end BitScale.Digits
