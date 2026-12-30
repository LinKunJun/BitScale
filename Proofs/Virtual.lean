import Boundary

namespace Boundary
open KleinSwap BitScale Finset
variable {V R : Type} [Fintype V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def toll (H : R) (i j : ℕ) : R :=
  if i ≤ j then ((j-i : ℕ):R)*H else ((i-j : ℕ):R)*H

theorem tollSelf (H : R) (i : ℕ) : toll H i i = 0 := by simp [toll]

theorem tollGap {H : R} (hp : 0 < H) {i a : ℕ} (ne : i ≠ a) : H ≤ toll H i a := by
  unfold toll
  split
  · have g : (1:R) ≤ ((a-i:ℕ):R) := by exact_mod_cast (show 1 ≤ a-i by omega)
    simpa using mul_le_mul_of_nonneg_right g hp.le
  · have g : (1:R) ≤ ((i-a:ℕ):R) := by exact_mod_cast (show 1 ≤ i-a by omega)
    simpa using mul_le_mul_of_nonneg_right g hp.le

omit [Fintype V] in
theorem rankLength {G : V → V → Prop} (rank : V → ℕ)
    (top : ∀ u v, G u v → rank u < rank v)
    {s t : V} {p : Route V} (h : Walk G s t p) :
    rank s + p.length ≤ rank t := by
  induction h with
  | nil => simp
  | @step s u t p e _ ih =>
    simp only [List.length_cons]
    have g := top s u e
    omega

/-- No positivity assumption on prices. Finiteness follows from the rank. -/
theorem virtualDistances (G : V → V → Prop) (w : Edge V → R) (src : ℕ → V) (n : ℕ)
    (rank : V → ℕ) (top : ∀ u v, G u v → rank u < rank v)
    (cover : ∀ v, ∃ a ≤ n, ∃ p, Walk G (src a) v p) :
    ∃ (H : R) (d : ℕ → V → R), 0 < H ∧
      (∀ i ≤ n, ∀ v, ∃ a ≤ n, ∃ p, Walk G (src a) v p ∧ d i v = toll H i a + cost w p) ∧
      (∀ i ≤ n, ∀ a ≤ n, ∀ v p, Walk G (src a) v p → d i v ≤ toll H i a + cost w p) ∧
      (∀ i ≤ n, Admissible G w (d i)) ∧
      (∀ i ≤ n, ∀ v p, Optimal G w (src i) v p → Tight w (d i) p) := by
  classical
  obtain ⟨z,_,bound⟩ := exists_max_image (univ : Finset V) rank ⟨src 0,mem_univ _⟩
  let P := (candidates (univ : Finset V).toList (rank z)).toFinset
  have paths {u v p} (hp : Walk G u v p) : p ∈ P := by
    have len := rankLength rank top hp
    have r := bound v (mem_univ v)
    exact List.mem_toFinset.mpr (covers _ (by simp) p _ (by omega))
  have pne : P.Nonempty := ⟨[],paths (Walk.nil z)⟩
  obtain ⟨q,_,maxQ⟩ := exists_max_image P (fun p => |cost w p|) pne
  let H := |cost w q| + |cost w q| + 1
  have positive : 0 < H := by unfold H; linarith [abs_nonneg (cost w q)]
  let S (v : V) := ((range (n+1)) ×ˢ P).filter fun x => Walk G (src x.1) v x.2
  have member {v a p} (ha : a ≤ n) (hp : Walk G (src a) v p) : (a,p) ∈ S v :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),paths hp⟩,hp⟩
  have sne (v : V) : (S v).Nonempty := by
    obtain ⟨a,ha,p,hp⟩ := cover v
    exact ⟨_,member ha hp⟩
  let f (i : ℕ) (x : ℕ × Route V) := toll H i x.1 + cost w x.2
  choose sel good best using fun i v => exists_min_image (S v) (f i) (sne v)
  let d := fun i v => f i (sel i v)
  have witness (i : ℕ) (v : V) :
      ∃ a ≤ n, ∃ p, Walk G (src a) v p ∧ d i v = toll H i a + cost w p := by
    obtain ⟨m,hp⟩ := mem_filter.mp (good i v)
    have ha := mem_range.mp (mem_product.mp m).1
    exact ⟨(sel i v).1,by omega,(sel i v).2,hp,rfl⟩
  have cheap (i a : ℕ) (ha : a ≤ n) (v p) (hp : Walk G (src a) v p) :
      d i v ≤ toll H i a + cost w p := best i v _ (member ha hp)
  have adm (i : ℕ) : Admissible G w (d i) := by
    intro u v e
    obtain ⟨a,ha,p,hp,eq⟩ := witness i u
    have b := cheap i a ha v _ (hp.join (.step e (.nil v)))
    rw [cost_join,show cost w [(u,v)] = w (u,v) by simp [cost]] at b
    rw [eq]; linarith
  refine ⟨H,d,positive,fun i _ => witness i,fun i _ => cheap i,fun i _ => adm i,?_⟩
  intro i hi v p hp
  have old := cheap i i hi v p hp.1
  rw [tollSelf,zero_add] at old
  obtain ⟨a,ha,r,hr,value⟩ := witness i v
  have force : i = a := by
    by_contra diff
    have ub := (abs_le.mp (maxQ p (paths hp.1))).2
    have lb := (abs_le.mp (maxQ r (paths hr))).1
    have gap := tollGap positive diff
    change |cost w q| + |cost w q| + 1 ≤ toll H i a at gap
    linarith only [gap,value,ub,lb,old,zero_lt_one (α:=R)]
  subst a
  rw [tollSelf,zero_add] at value
  have source := cheap i i hi (src i) [] (.nil _)
  simp [tollSelf,cost] at source
  apply (telescope (adm i) hp.1).2.mp
  linarith only [hp.2 r hr, value, source, (telescope (adm i) hp.1).1]

#print axioms virtualDistances
end Boundary
