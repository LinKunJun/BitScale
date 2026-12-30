import WidthApprox
import KleinWindows
namespace BitScale.Width
open Matrix Finset KleinSwap
variable {m n : ℕ}

theorem countOne (p : List (Fin m)) (h : p.Nodup) (k : Fin m) :
    p.count k ≤ 1 := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    by_cases e : x=k
    · subst x; simp [List.count_eq_zero_of_not_mem a]
    · simpa [List.count_cons,e,Ne.symm e] using ih b

noncomputable def dictV (P : Paths n) (e : Arcs n → Fin m) (D : Finset (Arcs n))
    (a : Fin D.card) (j : Fin m) : ℝ :=
  let r := D.equivFin.symm a
  (inc ((P r.val.1 r.val.2).map e) j:ℝ)

theorem express (P : Paths n) (e : Arcs n → Fin m) (D : Finset (Arcs n))
    (l : List (Arcs n)) (h : ∀ r ∈ l, r ∈ D) :
    ∃ c : Fin D.card → ℝ, ∀ k, ∑ a, c a * dictV P e D a k =
      (inc ((l.flatMap (fun r => P r.1 r.2)).map e) k:ℝ) := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 0, by simp [inc]⟩
  | cons x l ih =>
    obtain ⟨c,hc⟩ := ih (fun r hr => h r (by simp [hr]))
    let i := D.equivFin ⟨x,h x (by simp)⟩
    refine ⟨fun j => c j + if i=j then 1 else 0,?_⟩
    intro k
    simp only [add_mul,Finset.sum_add_distrib,hc,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    simp [dictV,i,inc,List.count_append,add_comm]

def ListCover (P : Paths n) (D : Finset (Arcs n)) (j : ℕ) :=
  ∀ x y, ∃ (l : List (Arcs n)) (a b : Route (Fin n)),
    (∀ z ∈ l, z ∈ D) ∧ P x y = a ++ l.flatMap (fun z => P z.1 z.2) ++ b ∧
    a.length+b.length ≤ 2^j

theorem dictionaryOfLists (P : Paths n) (e : Arcs n → Fin m) (D : Finset (Arcs n))
    (j : ℕ) (cover : ListCover P D j) (nd : ∀ s t, ((P s t).map e).Nodup) :
    Dictionary P e D.card j := by
  classical
  have ex (s t : Fin n) : ∃ c : Fin D.card → ℝ,
      ∑ k, ((inc ((P s t).map e) k:ℝ) - ∑ a, c a*dictV P e D a k)^2 ≤ 2^j := by
    obtain ⟨l,a,b,sub,eq,small⟩ := cover s t
    obtain ⟨c,hc⟩ := express P e D l sub
    refine ⟨c,?_⟩
    let r := (a++b).map e
    have h : r.Nodup := by
      have g := nd s t
      rw [eq,List.map_append,List.map_append] at g
      obtain ⟨u,v,q⟩ := List.nodup_append.mp g
      unfold r; rw [List.map_append]
      exact List.nodup_append.mpr ⟨(List.nodup_append.mp u).1,v,
        fun x hx => q x (List.mem_append_left _ hx)⟩
    have reduce (k : Fin m) :
        ((inc ((P s t).map e) k:ℝ)-∑ i,c i*dictV P e D i k)^2 = (|inc r k|:ℤ) := by
      rw [hc,eq]
      have one := countOne r h k
      have form : (inc ((a ++ l.flatMap (fun z => P z.1 z.2) ++ b).map e) k:ℝ) -
          (inc ((l.flatMap (fun z => P z.1 z.2)).map e) k:ℝ) = (r.count k:ℝ) := by
        simp only [r,inc,List.map_append,List.count_append,Int.cast_natCast,Nat.cast_add,Int.cast_add]
        ring
      rw [form]
      unfold inc
      rcases show r.count k = 0 ∨ r.count k = 1 by omega with g|g <;> simp [g]
    simp only [reduce,←Int.cast_sum,incMass,r,List.length_map,List.length_append]
    exact_mod_cast small
  choose u ok using ex
  exact ⟨dictV P e D,u,ok⟩

def Consistent (G : Fin n → Fin n → Prop) (P : Paths n) :=
  ∀ x y u v a b c, Walk G x u a → Walk G u v b → Walk G v y c →
    P x y = a ++ b ++ c → P u v = b

theorem canonical (G : Fin n → Fin n → Prop) (w : Edge (Fin n) → ℝ)
    (pos : ∀ u v, G u v → 0 < w (u,v)) :
    ∃ P : Paths n, (∀ s u, ¬ Reach G s u → P s u = []) ∧ (∀ s, P s s = []) ∧
      (∀ s u, Reach G s u → Optimal G w s u (P s u)) ∧
      (∀ s t, (vertices t (P s t)).Nodup) ∧ Consistent G P := by
  classical
  obtain ⟨W,wp,keep⟩ := breakTies pos
  obtain ⟨P,hp,_,op⟩ := pathTable G W wp
  let Q := fun s t => if Reach G s t then P s t else []
  have win (s t) (h : Reach G s t) : Optimal G w s t (Q s t) ∧ Unique G W s t (Q s t) := by
    unfold Q; rw [ite_eq_left h]; exact keep _ _ _ (op _ _ h)
  refine ⟨Q,fun s t no => by simp [Q,no],fun s => by simp [Q,hp],
    fun s t h => (win s t h).1,?_,?_⟩
  · intro s t
    by_cases h : Reach G s t
    · exact ((simpleEquiv wp).mpr (win _ _ h).2).2.1
    · simp [Q,h,vertices]
  · intro x y u v a b c ha hb hc eq
    have full := (win x y ⟨_,(ha.join hb).join hc⟩).2
    rw [eq] at full
    exact (uniqueByOpt.mp (win u v ⟨b,hb⟩).2).2 _ (uniqueByOpt.mp (uniqueSegment ha hb hc full)).1
#print axioms canonical
#print axioms dictionaryOfLists
end BitScale.Width
