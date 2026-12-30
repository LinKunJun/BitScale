import Fraction
namespace BitScale.Fraction
open Finset

variable {A E : Type} {R : Box A E} {N d : ℕ}

theorem forwardOrder (h : Reflected N d R) :
    ∃ (L : ℕ) (f : A → ℕ), (∀ u, f u < L) ∧ ∀ u v, R.adj u v → f u < f v := by
  induction h with
  | base => exact ⟨1,fun _ => 0,fun _ => Nat.zero_lt_one,fun _ _ e => e.elim⟩
  | @step d A E R m alt g ih =>
    obtain ⟨L,r,b,strict⟩ := ih
    let j := fun i : Fin N => fun a : A => if m i then L-1-r a else r a
    have bj (i) (a) : j i a < L := by
      have := b a
      unfold j; split <;> omega
    refine ⟨N*L,fun p => p.1.val*L+j p.1 p.2,?_,?_⟩
    · rintro ⟨i,a⟩
      have le := Nat.mul_le_mul_right L i.isLt
      rw [Nat.succ_mul] at le
      exact (Nat.add_lt_add_left (bj i a) _).trans_le le
    · rintro ⟨i,a⟩ ⟨k,c⟩ (⟨lt,eq⟩|⟨eq,h⟩)
      · have le := Nat.mul_le_mul_right L (show i.val+1 ≤ k.val from lt)
        rw [Nat.add_mul,one_mul] at le
        dsimp only
        exact (Nat.add_lt_add_left (bj i a) _).trans_le (le.trans (Nat.le_add_right _ _))
      · change i = k at eq
        subst k
        dsimp only at *
        apply Nat.add_lt_add_left
        unfold j
        split
        · rename_i t
          simp only [t,↓reduceIte] at h
          have := strict c a h
          have := b a
          omega
        · rename_i t; simp only [t,↓reduceIte] at h; exact strict a c h

theorem Chain.toList {G : A → A → Prop} {survive : A → Prop} {x y : A} {n : ℕ}
    (h : Chain G survive x y n) :
    ∃ l : List A, l.head? = some x ∧ l.getLast? = some y ∧
    l.IsChain G ∧ (∀ a ∈ l, survive a) ∧ l.length = n := by
  induction h with
  | point x p => exact ⟨[x],rfl,rfl,List.isChain_singleton _,by simpa,rfl⟩
  | join _ _ arc i j =>
    obtain ⟨p,a,b,c,d,e⟩ := i
    obtain ⟨q,f,g,h,l,m⟩ := j
    refine ⟨p ++ q,by simp [a],by simp [g],c.append h ?_,?_,by simp [e,m]⟩
    · intro x hx y hy
      rw [b] at hx;rw [f] at hy
      have h1 := Option.some.inj (Option.mem_def.mp hx)
      have h2 := Option.some.inj (Option.mem_def.mp hy)
      subst x; subst y
      exact arc
    · intro x hx; exact (List.mem_append.mp hx).elim (d x) (l x)

theorem longPath [Fintype A] [Fintype E] [Nonempty A] [Nonempty E] (h : Reflected N d R)
    (robust : Strong R d) (D : Finset A) (budget : 4*32^d*D.card ≤ Fintype.card A) :
    ∃ l : List A, l.Nodup ∧ l.IsChain R.adj ∧ (∀ a ∈ l, a ∉ D) ∧ Fintype.card A ≤ 8^d*l.length := by
  obtain ⟨x,y,k,p,b⟩ := surviving robust D budget
  obtain ⟨l,_,_,chain,legal,rfl⟩ := p.toList
  obtain ⟨_,f,_,lt⟩ := forwardOrder h
  have ord : l.IsChain (fun x y => f x < f y) := chain.imp (fun {a b} => lt a b)
  have tr : Trans (fun a b => f a < f b) (fun a b => f a < f b) (fun a b => f a < f b) :=
    ⟨fun a b => lt_trans a b⟩
  refine ⟨l,List.nodup_iff_pairwise_ne.mpr ?_,chain,legal,b⟩
  exact (List.isChain_iff_pairwise.mp ord).imp (fun {a b} le eq => by subst b;exact (lt_irrefl _ le))

#print axioms longPath
end BitScale.Fraction
