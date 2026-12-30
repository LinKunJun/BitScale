import WidthCount
namespace BitScale.Width
open Finset Matrix KleinSwap
variable {m n t : ℕ} {G : Fin n → Fin n → Prop}

theorem gateSupply (hw : HasWidth G t) (P : Paths n) (e : Arcs n → Fin m)
    (empty : ∀ x y, ¬ Reach G x y → P x y = [])
    (valid : ∀ x y, Reach G x y → Walk G x y (P x y))
    (simpP : ∀ x y, (vertices y (P x y)).Nodup)
    (cons : Consistent G P)
    (inj : ∀ a b : Arcs n, G a.1 a.2 → G b.1 b.2 → e a = e b → a = b) :
    FitsWidth P e (32*(t+1)^2*n) := by
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨g,D,h,small⟩ := selectGates hw (2^j) (by positivity)
    rw [Fintype.card_fin] at small
    refine ⟨D.card,by rw [pow_succ]; linarith,?_⟩
    apply dictionaryOfLists P e D (j+1)
    · intro x y
      by_cases hx : Reach G x y
      · obtain ⟨l,a,b,m,eq,sz⟩ := gatePaths h (by positivity) P cons (valid x y hx) (simpP x y)
        exact ⟨l,a,b,m,eq,by rw [pow_succ];linarith⟩
      · exact ⟨[],[],[],by simp,by simp [empty x y hx],by simp⟩
    · intro x y
      by_cases hx : Reach G x y
      · have nd := (simpP x y).of_append_left
        refine List.Nodup.map_on ?_ (List.Nodup.of_map _ nd)
        rintro ⟨a,b⟩ i ⟨c,d⟩ k
        exact inj _ _ (walked (valid x y hx) i) (walked (valid x y hx) k)
      · simp [empty x y hx]

noncomputable def exactBits (m n t : ℕ) :=
  m*(((m+32*(t+1)^2*n)/m).log2+7)+1

theorem fixedBound (hm : m ≤ 2*(t+1)*n) :
    exactBits m n t ≤ (16*(t+1)+32*(t+1)^2)*n+1 := by
  unfold exactBits
  let a := m+32*(t+1)^2*n
  have cap : m*(a/m).log2 ≤ a :=
    (Nat.mul_le_mul_left m (Nat.log2_le_self _)).trans (Nat.mul_div_le a m)
  unfold a at cap
  linarith

theorem widthProfile [DecidableRel G] (hw : HasWidth G t) (w : Edge (Fin n) → ℝ)
    (pos : ∀ u v, G u v → 0 < w (u,v))
    (sz : Fintype.card {a : Arcs n // G a.1 a.2} = m)
    (hm : 0 < m)
    (svd : ∀ M : Matrix (Fin m) (Fin m) ℤ, ClassicalSVD M) :
    ∃ W, Fits G W (exactBits m n t) ∧
      Fits G W ((16*(t+1)+32*(t+1)^2)*n+1) ∧
      ∀ s u p, Optimal G w s u p ↔ Optimal G W s u p := by
  let E := {a : Arcs n // G a.1 a.2}
  let eq : E ≃ Fin m := (Fintype.equivFin E).trans (finCongr sz)
  let e := fun i : Arcs n => if h : G i.1 i.2 then eq ⟨i,h⟩ else ⟨0,hm⟩
  let x : Point m := fun i => w (eq.symm i).val
  have pw (i : Fin m) : 0 < x i := pos _ _ (eq.symm i).property
  obtain ⟨P,emp,initial,table,simple,consistent⟩ :=
    canonical G (x ∘ e) (fun _ _ _ => pw _)
  have inj (a b : Arcs n) (l : G a.1 a.2) (r : G b.1 b.2) (he : e a = e b) : a = b := by
    unfold e at he
    rw [dite_eq_left l,dite_eq_left r] at he
    exact congrArg Subtype.val (eq.injective he)
  have dict := gateSupply hw P e emp (fun s u h => (table s u h).1) simple consistent inj
  obtain ⟨W,fit,ok⟩ := widthUpper e P x hm pw initial table _ dict svd
  have narrow : m ≤ 2*(t+1)*n := by simpa [sz] using sparseWidth hw
  refine ⟨W,fit,fun u v g => ⟨(fit u v g).1,
    lt_of_lt_of_le (fit u v g).2 (pow_le_pow_right₀ (by norm_num) (fixedBound narrow))⟩,?_⟩
  have costs {s v p} (hp : Walk G s v p) : cost (x ∘ e) p = cost w p := by
    induction hp with
    | nil => rfl
    | step g _ ih => simp [cost,x,e,g] at ih ⊢; exact ih
  intro s u p
  rw [← ok]
  by_cases hp : Walk G s u p
  · exact ⟨fun h => ⟨hp,fun q hq => by rw [costs hp,costs hq];exact h.2 _ hq⟩,
      fun h => ⟨hp,fun q hq => by rw [←costs hp,←costs hq];exact h.2 _ hq⟩⟩
  · simp [Optimal,hp]

#print axioms gateSupply
#print axioms widthProfile
end BitScale.Width
