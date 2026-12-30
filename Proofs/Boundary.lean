import Review
import AnalysisBounds
namespace Boundary
open KleinSwap BitScale Finset
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def gradient (d : V → R) (e : Edge V) := d e.2 - d e.1
def slack (w : Edge V → R) (d : ℕ → V → R) (i : ℕ) (e : Edge V) :=
  w e - gradient (d i) e
def step (d : ℕ → V → R) (i : ℕ) (x : V) := d (i+1) x - d i x
def down (r : V → R) (e : Edge V) := max (gradient r e) 0

-- No strict peak between two lower values. The minimum may be an interval.
def Valley (g : ℕ → R) (n : ℕ) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → k ≤ n → g j ≤ max (g i) (g k)

theorem valleyMoves {g : ℕ → R} {n k : ℕ} (h : Valley g n)
    (hk : k ≤ n) (minim : ∀ i ≤ n, g k ≤ g i) (i : ℕ) (hi : i < n) :
    (i < k → g (i+1) ≤ g i) ∧ (k ≤ i → g i ≤ g (i+1)) := by
  constructor
  · intro he
    exact (h i (i+1) k (by omega) he hk).trans (max_le le_rfl (minim i (by omega)))
  · intro he
    exact (h k i (i+1) he (by omega) hi).trans (max_le (minim _ hi) le_rfl)

theorem valleySum {g : ℕ → R} {n k : ℕ} (h : Valley g n)
    (hk : k ≤ n) (minim : ∀ i ≤ n, g k ≤ g i) :
    g 0 = g k + ∑ i ∈ range n, max (g i - g (i+1)) 0 := by
  have aux (j : ℕ) (hj : j ≤ n) :
      g 0 = g (min j k) + ∑ i ∈ range j, max (g i - g (i+1)) 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      rw [sum_range_succ]
      obtain ⟨l,r⟩ := valleyMoves h hk minim j hj
      by_cases e : j < k
      · rw [min_eq_left e.le] at prev
        rw [min_eq_left e,max_eq_left (sub_nonneg.mpr (l e))]
        linarith
      · have t := le_of_not_gt e
        rw [min_eq_right t] at prev
        rw [min_eq_right (by omega : k ≤ j+1),max_eq_right (sub_nonpos.mpr (r t))]
        simpa using prev
  simpa [min_eq_right hk] using aux n le_rfl

theorem gradientChange (w : Edge V → R) (d : ℕ → V → R) (i) (e) :
    gradient (step d i) e = slack w d i e - slack w d (i+1) e := by
  simp only [gradient,step,slack]
  ring

def bit (r : V → R) (a : R) (x : V) : ℤ := by
  classical
  exact if a ≤ r x then 1 else 0

noncomputable def cut (r : V → R) (a : R) (e : Edge V) : ℤ :=
  down (bit r a) e

theorem cutBinary (r : V → R) (a : R) (e : Edge V) :
    cut r a e = 0 ∨ cut r a e = 1 := by
  unfold cut down gradient bit
  split <;> split <;> omega

theorem cutOrder (r : V → R) (a : R) {u v : V} (huv : r u ≤ r v) :
    bit r a u ≤ bit r a v := by
  unfold bit
  split <;> split <;> first | omega | order

theorem cutTight {w : Edge V → R} {d : ℕ → V → R} {n i k : ℕ} {e : Edge V}
    (h : Valley (fun j => slack w d j e) n)
    (nn : ∀ j ≤ n, 0 ≤ slack w d j e)
    (hi : i < n) (hk : k ≤ n) (tight : slack w d k e = 0) (a : R) :
    cut (step d i) a e =
      gradient (if i < k then bit (step d i) a else fun _ => (0:ℤ)) e := by
  obtain ⟨l,r⟩ := valleyMoves h hk (fun j hj => tight.le.trans (nn j hj)) i hi
  have eq := gradientChange w d i e
  unfold gradient at eq
  unfold cut down gradient
  by_cases p : i < k
  · have g := l p
    have b := cutOrder (step d i) a (u:=e.1) (v:=e.2) (by linarith)
    rw [ite_eq_left p,max_eq_left (sub_nonneg.mpr b)]
  · have g := r (by omega)
    have b := cutOrder (step d i) a (u:=e.2) (v:=e.1) (by linarith)
    rw [ite_eq_right p,max_eq_right (sub_nonpos.mpr b)]
    simp

#print axioms valleySum
#print axioms cutTight
end Boundary

namespace Boundary
open KleinSwap BitScale Finset
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem layers (s : Finset R) :
    ∃ (m : R) (c : R → R), (∀ t ∈ s, 0 ≤ c t) ∧
    ∀ x ∈ s, x = m + ∑ t ∈ s, if t ≤ x then c t else 0 := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0,fun _ => 0,by simp⟩
  | insert a s lt ih =>
    obtain ⟨m,c,pos,eq⟩ := ih
    by_cases hs : s.Nonempty
    · let z := s.max' hs
      have mz : z ∈ s := s.max'_mem hs
      have az := lt z mz
      have out : a ∉ s := fun g => (lt_irrefl a) (lt a g)
      let f := fun t => if t = a then a-z else c t
      have same (t : R) (ht : t ∈ s) : f t = c t := by
        simp [f,(lt t ht).ne]
      refine ⟨m,f,?_,?_⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl|h
        · simp [f,az.le]
        · rw [same t h];exact pos t h
      · intro x hx
        rw [sum_insert out]
        have aux : (∑ t ∈ s, if t ≤ x then f t else 0) =
            ∑ t ∈ s, if t ≤ x then c t else 0 := by
          apply sum_congr rfl
          intro t h
          rw [same t h]
        rw [aux]
        rcases mem_insert.mp hx with e|h
        · subst x
          have zero := eq z mz
          have all (u : R) (hu : ∀ t ∈ s, t ≤ u) :
              (∑ t ∈ s, if t ≤ u then c t else 0) = ∑ t ∈ s, c t :=
            sum_congr rfl fun t ht => ite_eq_left (hu _ ht)
          rw [all z (fun t ht => le_max' s t ht)] at zero
          rw [all a (fun t ht => (lt _ ht).le),ite_eq_left le_rfl,show f a = a-z by simp [f]]
          linarith
        · rw [ite_eq_right (not_le.mpr (lt x h)),zero_add]
          exact eq x h
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨a,fun _ => 0,by simp⟩

theorem cutValue (r : V → R) (a : R) (e : Edge V) (c : R) :
    c * (cut r a e : R) = if r e.1 < a ∧ a ≤ r e.2 then c else 0 := by
  unfold cut down gradient bit
  by_cases l : a ≤ r e.1 <;> by_cases u : a ≤ r e.2 <;>
    simp [l,u,lt_of_not_ge,lt_iff_not_ge] <;> norm_num

theorem layerDecompose [Fintype V] (r : V → R) :
    ∃ c : R → R, (∀ t ∈ univ.image r, 0 ≤ c t) ∧
      ∀ e, down r e = ∑ t ∈ univ.image r, c t * (cut r t e : R) := by
  classical
  obtain ⟨m,c,nn,val⟩ := layers (univ.image r)
  refine ⟨c,nn,fun e => ?_⟩
  have eq (v : V) := val (r v) (mem_image_of_mem r (mem_univ v))
  by_cases le : r e.1 ≤ r e.2
  · rw [down,gradient,max_eq_left (sub_nonneg.mpr le)]
    have rep : r e.2 - r e.1 =
        ∑ t ∈ univ.image r, ((if t ≤ r e.2 then c t else 0) -
        (if t ≤ r e.1 then c t else 0)) := by
      rw [sum_sub_distrib];linarith only [eq e.1,eq e.2]
    rw [rep]
    apply sum_congr rfl
    intro t _
    rw [cutValue]
    by_cases ht : t ≤ r e.1
    · simp [ht,ht.trans le,not_lt.mpr ht]
    · simp [ht,lt_of_not_ge ht]
  · rw [down,gradient,max_eq_right (sub_nonpos.mpr (le_of_not_ge le))]
    symm
    apply sum_eq_zero
    intro t _
    rw [cutValue,ite_eq_right]
    exact fun h => le (h.1.trans_le h.2).le

#print axioms layerDecompose
end Boundary
