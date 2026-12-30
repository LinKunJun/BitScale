import Review

/-!
A binary generating family modulo vertex potentials need not be inclusion-minimal.
Use the triangle 0→1→2, 0→2, with the request consisting of the direct arc.
The one-dimensional quotient coordinate is the excess of the two-arc competitor.
This is not a counterexample to either displayed decomposition in Theorem 3.2.
-/
namespace BitScale.Triangle
open KleinSwap
abbrev V := Fin 3
abbrev Price := Edge V → ℤ
abbrev G : V → V → Prop := shortFin 2
def direct : Route V := [(0,2)]
def detour : Route V := [(0,1),(1,2)]
def admissible (w : Price) := Optimal G w 0 2 direct
def gap (w : Price) := w (0,1)+w (1,2)-w (0,2)
def ModGradient (w z : Price) :=
  ∃ f : V → ℤ, ∀ x y, G x y → w (x,y) - z (x,y) = f y - f x
def binary (w : Price) := ∀ e, w e = 0 ∨ w e = 1
def A : Set Price := {w | admissible w ∧ binary w}

theorem routes {p : Route V} (h : Walk G 0 2 p) : p = direct ∨ p = detour := by
  obtain ⟨a,b⟩ := dropWalk h
  rcases chainClass 2 (by decide) a with eq|⟨_,_,eq⟩
  · change p.map forget = [(0,1),(1,2)] at eq
    rw [eq] at b
    exact .inr b.symm
  · rw [eq] at b
    exact .inl b.symm

theorem admissible_iff (w : Price) : admissible w ↔ 0 ≤ gap w := by
  have dir : Walk G 0 2 direct := .step (by unfold G shortFin shortcut; decide) (.nil _)
  have det : Walk G 0 2 detour := .step (by unfold G shortFin shortcut; decide)
    (.step (by unfold G shortFin shortcut; decide) (.nil _))
  have costEq : cost w detour - cost w direct = gap w := by simp [cost,direct,detour,gap]
  constructor
  · intro h; rw [← costEq]; exact sub_nonneg.mpr (h.2 _ det)
  · intro h
    refine ⟨dir,fun p hp => ?_⟩
    rcases routes hp with rfl|rfl
    · exact le_rfl
    · rw [← costEq] at h; exact sub_nonneg.mp h

theorem mod_iff (w z : Price) : ModGradient w z ↔ gap w = gap z := by
  constructor
  · rintro ⟨f,h⟩
    have p := h 0 1 (by unfold G shortFin shortcut; decide)
    have q := h 1 2 (by unfold G shortFin shortcut; decide)
    have r := h 0 2 (by unfold G shortFin shortcut; decide)
    unfold gap; omega
  · intro h
    unfold gap at h
    let f : V → ℤ := fun v => if v = 0 then 0 else w (0,v)-z (0,v)
    refine ⟨f,fun x y e => ?_⟩
    have cases : (x=0 ∧ y=1) ∨ (x=1 ∧ y=2) ∨ (x=0 ∧ y=2) := by
      have all : ∀ x y : Fin 3, G x y → (x=0 ∧ y=1) ∨ (x=1 ∧ y=2) ∨ (x=0 ∧ y=2) := by unfold G shortFin shortcut; decide
      exact all x y e
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [f]; omega

def unit : Price := fun e => if e = (0,1) then 1 else 0
def double : Price := fun e => if e = (0,1) ∨ e = (1,2) then 1 else 0

theorem unitMem : unit ∈ A ∧ gap unit = 1 := by
  have e : gap unit = 1 := by decide
  exact ⟨⟨(admissible_iff _).mpr (by omega),fun z => by unfold unit; split <;> simp⟩,e⟩

theorem doubleMem : double ∈ A ∧ gap double = 2 := by
  have e : gap double = 2 := by decide
  exact ⟨⟨(admissible_iff _).mpr (by omega),fun z => by unfold double; split <;> simp⟩,e⟩

/-- Integer generation by the single class 1, allowing vertex potentials. -/
theorem unitGenerates (w : Price) (h : admissible w) :
    ∃ k : ℕ, ModGradient w (fun e => (k:ℤ)*unit e) := by
  refine ⟨(gap w).toNat,(mod_iff _ _).mpr ?_⟩
  have pos := (admissible_iff w).mp h
  have a : unit (0,1) = 1 := by decide
  have b : unit (1,2) = 0 := by decide
  have c : unit (0,2) = 0 := by decide
  simp only [gap,a,b,c,mul_one,mul_zero,add_zero,sub_zero]
  exact (Int.toNat_of_nonneg pos).symm

def Classes : Set ℤ := gap '' A
def Generates (S : Set ℤ) := ∀ w, admissible w →
  ∃ l : List ℤ, (∀ x ∈ l, x ∈ S) ∧ l.sum = gap w

theorem onlyOne : Generates {1} := by
  intro w h
  have pos := (admissible_iff w).mp h
  refine ⟨List.replicate (gap w).toNat 1,?_,?_⟩
  · intro x hx; exact (List.mem_replicate.mp hx).2
  · simp [Int.toNat_of_nonneg pos]

/-- Even after dropping the zero class, the nonzero binary classes are
redundant. They include 2 = 1+1, and class 1 alone already generates. -/
theorem notMinimal :
    Generates Classes ∧ (1:ℤ) ∈ Classes ∧ (2:ℤ) ∈ Classes ∧
      ∃ S : Set ℤ, S ⊂ (Classes \ {0}) ∧ Generates S := by
  have one : (1:ℤ) ∈ Classes := ⟨unit,unitMem⟩
  have two : (2:ℤ) ∈ Classes := ⟨double,doubleMem⟩
  refine ⟨?_,one,two,{1},?_,onlyOne⟩
  · intro w h
    obtain ⟨l,hl,e⟩ := onlyOne w h
    refine ⟨l,fun x hx => ?_,e⟩
    have he : x = 1 := hl x hx
    rwa [he]
  · constructor
    · intro x hx
      have e : x = 1 := hx
      rw [e]; exact ⟨one,by simp⟩
    · intro h
      have e : (2:ℤ) = 1 := h (show (2:ℤ) ∈ Classes \ {0} from ⟨two,by simp⟩)
      omega
#print axioms mod_iff
#print axioms unitGenerates
#print axioms notMinimal
end BitScale.Triangle
