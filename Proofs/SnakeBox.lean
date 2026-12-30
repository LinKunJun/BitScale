import SnakeRank
namespace BitScale.Snake
open Fraction
variable {H X : Type} {P N : ℕ}
def Single {d : ℕ} (x y : Fin d → X) := ∃ a, ∀ j, j ≠ a → x j = y j
def embed (f : Fin N ≃ X) (d : ℕ) :
    Fin N × (Fin d → X) ≃ (Fin (d+1) → X) :=
  (Equiv.prodCongr f (Equiv.refl _)).trans (Fin.consEquiv (fun _ => X))
theorem snakeBox [Fintype X] [Nonempty X] (key : H → Fin P) (flag : H → Bool)
    (hn : 64 ≤ N) (d : ℕ) (f : Fin d → X → H)
    (line : ∀ j, ∃ e : Fin N ≃ X, StrictMono (fun t => key (f j (e t))) ∧
       Alternates (fun t => flag (f j (e t)))) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (R : Box (Fin d → X) E),
      Fintype.card E = (width N)^d ∧ Strong R d ∧ ∀ x y, R.adj x y → Single x y ∧
        rank key flag d (fun j => f j (x j)) < rank key flag d (fun j => f j (y j)) := by
  induction d with
  | zero =>
    let e : Unit ≃ (Fin 0 → X) := ⟨fun _ j => Fin.elim0 j,fun _ => (),by intro; rfl,
      by intro;funext j;exact Fin.elim0 j⟩
    exact ⟨Unit,inferInstance,inferInstance,carry e seed,by simp,carryStrong e seedStrong,fun _ _ h => False.elim h⟩
  | succ d ih =>
    obtain ⟨E,fe,ne,R,card,s,g⟩ := ih (fun j => f j.succ) (fun j => line j.succ)
    obtain ⟨e,mono,alt⟩ := line 0
    let m := fun i => flag (f 0 (e i))
    let U := extend m R
    refine ⟨Fin (width N) × E,inferInstance,⟨⟨⟨0,by unfold width;omega⟩,Classical.choice ne⟩⟩,
      carry (embed e d) U,by simp [card,pow_succ,mul_comm],carryStrong _ (strongExtend s m hn alt),?_⟩
    intro x y
    obtain ⟨⟨i,u⟩,rfl⟩ := (embed e d).surjective x
    obtain ⟨⟨j,v⟩,rfl⟩ := (embed e d).surjective y
    simp only [carry,Equiv.symm_apply_apply,U,extend]
    rintro (⟨le,rfl⟩|⟨rfl,h⟩)
    · refine ⟨⟨0,?_⟩,firstLess key flag _ _ ?_⟩
      · intro k;cases k using Fin.cases <;> simp [embed]
      · simpa [embed] using mono le
    · have aux (p q : Fin d → X) (a : R.adj p q) :
          Single (embed e d (i,p)) (embed e d (i,q)) := by
        obtain ⟨k,t⟩ := (g p q a).1
        refine ⟨k.succ,?_⟩
        intro l
        cases l using Fin.cases with
        | zero => simp [embed]
        | succ l => simpa [embed] using t l
      let F := fun u : Fin d → X => fun j : Fin d => f j.succ (u j)
      have form (p : Fin d → X) :
          rank key flag (d+1) (fun j => f j (embed e d (i,p) j)) =
          (key (f 0 (e i))).val * P^d + reflect (P^d) (m i) (rank key flag d (F p)) := by
        have aux : Fin.tail (fun j => f j (embed e d (i,p) j)) = F p := by funext j;simp [F,embed,Fin.tail]
        rw [rank,aux];simp [embed,m]
      rw [form,form]
      split at h
      next z =>
        have l : rank key flag d (F v) < rank key flag d (F u) := (g _ _ h).2
        obtain ⟨k,t⟩ := aux v u h
        refine ⟨⟨k,fun j ne => (t j ne).symm⟩,?_⟩
        have b := below key flag d (F u)
        simp only [reflect,z,↓reduceIte];omega
      next z =>
        have l : rank key flag d (F u) < rank key flag d (F v) := (g _ _ h).2
        exact ⟨aux _ _ h,by simp [reflect,z,l]⟩
#print axioms snakeBox
end BitScale.Snake
