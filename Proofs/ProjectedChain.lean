import ProjectedPrices
namespace BitScale.Projected.Prices
open KleinSwap hiding A B C
open BitScale

inductive Channel
 | A | B | C

inductive Vertex
 | signalG (u : ℕ)
 | signalV (v : ℕ)
 | joint (u v : ℕ)
deriving DecidableEq

open Vertex Channel

inductive GArc : Vertex → Vertex → Prop
 | first (u v : ℕ) : u < v → GArc (signalG u) (joint u v)
 | next (u v w : ℕ) : v < w → GArc (joint u v) (joint u w)

inductive VArc : Vertex → Vertex → Prop
 | first (u v : ℕ) : u < v → VArc (signalV v) (joint u v)
 | next (u v w : ℕ) : u < w → VArc (joint u v) (joint w v)

def Both (x y : Vertex) := GArc x y ∨ VArc x y

def altitude (δ : ℤ) : Vertex → ℤ
  | signalG _ => 0
  | signalV _ => δ
  | joint u v => 4 + u + v

def Bsave (g : ℕ → ℤ) : Vertex → ℤ
  | signalG u => g u
  | signalV _ => 0
  | joint u _ => g u
def Csave (g v : ℕ → ℤ) : Vertex → ℤ
  | signalG u => g u
  | signalV j => v j
  | joint _ j => v j
def save (g v : ℕ → ℤ) (r : Channel) (x : Vertex) :=
  match r with
  | A => 0
  | B => Bsave g x
  | C => Csave g v x

def chainPrice (δ : ℤ) (e : Edge Vertex) := altitude δ e.2 - altitude δ e.1

theorem chainPositive (δ : ℤ) (d : δ ≤ 1) (x y : Vertex) (e : Both x y) :
    0 < chainPrice δ (x,y) := by
  rcases e with e|e <;> cases e <;> simp [chainPrice,altitude] <;> omega

structure Discounts (g v : ℕ → ℤ) : Prop where
  pos : ∀ i, 0 ≤ g i
  monoG : ∀ i j, i < j → g i ≤ g j
  monoV : ∀ i j, i < j → v i ≤ v j
  dominates : ∀ i j, i < j → g i ≤ v j

theorem saves {g v : ℕ → ℤ} (h : Discounts g v)
    {x y : Vertex} (arc : Both x y) (r : Channel) : save g v r x ≤ save g v r y := by
  rcases arc with e|e
  · cases e with
    | first u w a => cases r <;> simp [save,Bsave,Csave,h.dominates u w a]
    | next u w z a => cases r <;> simp [save,Bsave,Csave,h.monoV w z a]
  · cases e with
    | first u w _ => cases r <;> simp [save,Bsave,Csave,h.pos]
    | next u w z a => cases r <;> simp [save,Bsave,Csave,h.monoG u z a]

def phi (K δ : ℤ) (g v : ℕ → ℤ) (r : Channel) (x : Vertex) :=
  K + altitude δ x - save g v r x

theorem certificate {g v : ℕ → ℤ} (h : Discounts g v) (K δ : ℤ) (r : Channel) :
    Admissible Both (chainPrice δ) (phi K δ g v r) := by
  intro x y e
  have t := saves h e r
  simp only [phi,chainPrice];omega

/-- No hidden-index switch, including one through an inactive column,
can beat a walk that follows a single chain owned by its prescribed root. -/
theorem noSwitch {g v : ℕ → ℤ} (h : Discounts g v) (K δ : ℤ) (r : Channel)
    (x y : Vertex) (p : Route Vertex)
    (line : ((r = A ∨ r = B) ∧ Walk GArc x y p) ∨
            ((r = A ∨ r = C) ∧ Walk VArc x y p))
    (u : Vertex) (q : Route Vertex) (qpath : Walk Both u y q) :
    phi K δ g v r x + cost (chainPrice δ) p ≤ phi K δ g v r u + cost (chainPrice δ) q := by
  have eq : phi K δ g v r y = phi K δ g v r x + cost (chainPrice δ) p := by
    rcases line with ⟨a,b⟩|⟨a,b⟩
    · induction b with
      | nil => simp [cost]
      | @step i j k p e tail ih =>
        have step : save g v r i = save g v r j := by
          rcases a with rfl|rfl <;> cases e <;> rfl
        change _ = _ + (chainPrice δ (i,j) + cost (chainPrice δ) p)
        rw [ih qpath]
        simp only [phi,chainPrice];omega
    · induction b with
      | nil => simp [cost]
      | @step i j k p e tail ih =>
        have step : save g v r i = save g v r j := by
          rcases a with rfl|rfl <;> cases e <;> rfl
        change _ = _ + (chainPrice δ (i,j) + cost (chainPrice δ) p)
        rw [ih qpath]
        simp only [phi,chainPrice];omega
  rw [←eq]
  exact (telescope (certificate h K δ r) qpath).1

theorem innerDiscounts (M i : ℕ) : Discounts (fun u => 2*amount M i u) (amount M i) := by
  constructor
  · intro u; unfold amount; positivity
  · intro u v h
    have l := innerOrder M i u v h
    have g : 0 ≤ amount M i u := by unfold amount; positivity
    omega
  · intro u v h
    have l := innerOrder M i u v h
    have g : 0 ≤ amount M i u := by unfold amount; positivity
    omega
  · exact innerOrder M i

theorem outerDiscounts (M : ℕ) : Discounts (peak M) (base M) := by
  constructor
  · intro u; unfold peak; positivity
  · intro u v h
    unfold peak
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right M (by omega))
  · intro u v h
    unfold base
    exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.mul_le_mul_right M h.le) _)
  · exact outerOrder M
#print axioms noSwitch
#print axioms innerDiscounts
#print axioms outerDiscounts
end BitScale.Projected.Prices
