import SamplingLabels
namespace BitScale.Sampling
open Finset Real
variable {X Y B C K A D : Type}
variable [Fintype X] [Fintype Y] [Fintype B] [Fintype C] [Fintype A] [Fintype D] [Fintype K]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B] [DecidableEq C] [DecidableEq A] [DecidableEq D]

noncomputable def probabilityMass : Label A D B X C Y → ℝ
| .inl _ => 1/(((Fintype.card A:ℝ)+Fintype.card D)*Fintype.card B*Fintype.card X)
| .inr _ => 1/(((Fintype.card A:ℝ)+Fintype.card D)*Fintype.card B*Fintype.card X*Fintype.card C*Fintype.card Y)

theorem loads (M : Motion K X Y) (d : Draw A D B C K X) (i : Label A D B X C Y) :
    match i with
    | .inl _ => (univ.filter (fun j => assign M d j = i)).card ≤ Fintype.card Y
    | .inr _ => (univ.filter (fun j => assign M d j = i)).card ≤ 1 := by
  obtain ⟨a,b,c,k,t⟩ := d
  rcases i with ⟨u,v,x⟩|⟨u,⟨v,x⟩,l,y⟩
  · apply le_trans _ (card_univ (α:=Y)).le
    apply card_le_card_of_injOn Prod.snd (by intro i _;exact mem_univ _)
    rintro ⟨g,h⟩ m ⟨r,s⟩ n eq
    change h=s at eq
    subst s
    have e := (mem_filter.mp m).2.trans (mem_filter.mp n).2.symm
    cases a <;> simp [assign] at e <;> exact Prod.ext e rfl
  · apply card_le_one.mpr
    rintro ⟨g,h⟩ m ⟨r,s⟩ n
    have e := (mem_filter.mp m).2.trans (mem_filter.mp n).2.symm
    cases a with
    | inl => simp [assign] at m
    | inr =>
      simp [assign] at e
      obtain ⟨z,rfl⟩ := e
      exact Prod.ext ((M.enter k t h).injective z) rfl

variable [Nonempty A] [Nonempty D] [Nonempty X] [Nonempty Y] [Nonempty B] [Nonempty C] [Nonempty K]

theorem massPositive (i : Label A D B X C Y) : 0 < probabilityMass i := by
  have ha := poscard A;have hb := poscard B;have hc := poscard C;have hd := poscard D;have hx := poscard X;have hy := poscard Y
  cases i <;> simp only [probabilityMass] <;> positivity

theorem marginal (M : Motion K X Y) (j : X × Y) (i : Label A D B X C Y) :
    ((univ.filter (fun d : Draw A D B C K X => assign M d j = i)).card:ℝ) =
      Fintype.card (Draw A D B C K X) * probabilityMass i := by
  have h := poscard A
  have h' := poscard D
  have b := poscard B
  have x := poscard X
  have y := poscard Y
  have c := poscard C
  rcases i with ⟨r,u,v⟩|⟨r,⟨u,v⟩,s,t⟩
  · rw [rowCount]
    simp only [Draw,Fintype.card_prod,Fintype.card_sum,probabilityMass,Nat.cast_mul,Nat.cast_add]
    field_simp
  · apply mul_right_cancel₀ y.ne'
    rw [cellCount]
    simp only [Draw,Fintype.card_prod,Fintype.card_sum,probabilityMass,Nat.cast_mul,Nat.cast_add]
    field_simp

theorem normalized (M : Motion K X Y) :
    ∑ i : Label A D B X C Y, probabilityMass i = 1 := by
  classical
  obtain ⟨j⟩ : Nonempty (X × Y) := inferInstance
  have b := sum_fiberwise (univ : Finset (Draw A D B C K X)) (fun d => assign M d j) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,marginal M j,←mul_sum] at b
  exact mul_left_cancel₀ (poscard (Draw A D B C K X)).ne' (b.trans (mul_one _).symm)

theorem labelLoad (M : Motion K X Y) (d : Draw A D B C K X) :
    Load probabilityMass (assign M d) (((Fintype.card A:ℝ)+Fintype.card D)*Fintype.card B*
      Fintype.card C*Fintype.card (X × Y)) := by
  intro i
  have ha := poscard A
  have hd := poscard D
  have hb := poscard B
  have hx := poscard X
  have hy := poscard Y
  have cp : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast (Fintype.card_pos (α:=C))
  have hc := poscard C
  have h := loads M d i
  cases i
  · simp only [probabilityMass,Fintype.card_prod,Nat.cast_mul]
    apply le_trans (b:=(Fintype.card Y:ℝ)) (by exact_mod_cast h)
    field_simp
    exact cp
  · simp only [probabilityMass,Fintype.card_prod,Nat.cast_mul]
    apply le_trans (b:=(1:ℝ)) (by exact_mod_cast h)
    field_simp
    exact le_rfl
#print axioms marginal
#print axioms normalized
#print axioms labelLoad
end BitScale.Sampling
