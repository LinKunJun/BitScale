import PlanarLowerChain
namespace BitScale.Chain
open KleinSwap (Walk Unique Edge Route cost revPath walkRev revRev)
open V
variable {d : ℕ}

theorem tight (i : Fin (d+1)) {x : V d} (e : G (b i) x)
    (eq : height (b i) = price (b i,x) + height x) :
    (i=0 ∧ x=a) ∨ ∃ j : Fin d, i=j.succ ∧ x=b j.castSucc := by
  generalize hx : b i = u at e eq
  cases e with
  | first => left; exact ⟨V.b.inj hx,rfl⟩
  | back j => exact .inr ⟨j,V.b.inj hx,rfl⟩
  | next j =>
    simp [price,height,min_def,inc] at eq
    linarith [sn j.val]
  | bm j k =>
    simp [price,height,inc] at eq
    linarith [sn j.val]
  | _ => contradiction

theorem uniqueGo (i : Fin (d+1)) : Unique G price (b i) a (go i) := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨goPath _,?_⟩
    intro p walk ne
    cases walk with
    | @step _ x _ l e tail =>
      rw [costGo]
      change scale 0 < price (b (0:Fin (d+1)),x)+cost price l
      by_contra! h
      obtain ⟨down,_,_,z⟩ := paid tail
      have q := descent _ _ e
      have g : height (b (0:Fin (d+1))) = price (b 0,x) + height x := by
        simp only [height,Fin.val_zero] at down q ⊢;omega
      rcases tight 0 e g with ⟨_,rfl⟩|⟨j,jz,_⟩
      · apply ne;rw [goZero,z (by simp [height] at down g;omega)]
      · exact Fin.succ_ne_zero j jz.symm
  | succ i ih =>
    refine ⟨goPath _,?_⟩
    intro p walk ne
    cases walk with
    | @step _ x _ l e tail =>
      rw [goSucc] at ne ⊢
      change price (b i.succ,b i.castSucc)+cost price (go i.castSucc) <
        price (b i.succ,x)+cost price l
      by_contra! h
      obtain ⟨down,_,_,_⟩ := paid tail
      have q := descent _ _ e
      have g : height (b i.succ) = price (b i.succ,x) + height x := by
        change height x ≤ cost price l + 0 at down
        have eq : height (b i.succ) = price (b i.succ,b i.castSucc)+cost price (go i.castSucc) :=
          (costGo i.succ).symm.trans (by rw [goSucc];rfl)
        omega
      rcases tight i.succ e g with ⟨jz,_⟩|⟨j,ij,rfl⟩
      · exact Fin.succ_ne_zero i jz
      · have u := Fin.succ_injective _ ij
        subst j
        have lt := ih.2 l tail (fun hz => ne (by rw [hz]))
        omega

theorem shortArm (i : Fin d) (j : Bool) {x} (e : G (m i j) x) :
    x=a ∨ x=b i.succ := by cases e <;> simp

theorem toPrevWin (i : Fin d) (j : Bool) :
    Unique G price (m i j) (b i.castSucc) (toPrev i j) := by
  have r := reverseWin (uniqueGo i.castSucc)
  refine ⟨.step (.ma i j) r.1,?_⟩
  intro p path ne
  cases path with
  | @step _ x _ l e tail =>
    change price (m i j,a) + cost price (revPath (go i.castSucc)) <
      price (m i j,x) + cost price l
    rcases shortArm i j e with rfl|rfl
    · exact add_lt_add_right (r.2 l tail fun eq => ne (by rw [toPrev,eq])) _
    · have h := (paid tail).1
      rw [costBack,costGo]
      simp [price,height,inc] at h ⊢
      linarith only [h,sn i.val]

theorem shortestArm (i : Fin d) (j : Bool) {x : V d} {p}
    (ne : m i j ≠ x) (path : Walk G (m i j) x p) :
    2*scale i ≤ cost price p ∧
     (cost price p = 2*scale i → p = [(m i j,b i.succ)]) := by
  cases path with
  | nil => contradiction
  | @step _ y _ l e tail =>
    obtain ⟨_,_,nn,z⟩ := paid tail
    have c : cost price ((m i j,y)::l) = price (m i j,y) + cost price l := rfl
    rw [c]
    have s := sn i
    rcases shortArm i j e with rfl|rfl
    · simp only [price]; omega
    · simp only [price]
      exact ⟨by omega, fun eq => by rw [z (by omega)]⟩

theorem acrossWin (i : Fin d) : Unique G price (m i false) (m i true) (across i) := by
  refine ⟨.step (.mb _ _) (.step (.bm _ _) (.nil _)),?_⟩
  intro p path ne
  cases path with
  | @step _ x _ l e tail =>
    have gt := sn i
    have mne : m i true ≠ x := by rcases shortArm i false e with rfl|rfl <;> simp
    have lower := shortestArm i true mne (walkRev sym tail)
    rw [costBack] at lower
    have c : cost price ((m i false,x)::l) = price (m i false,x)+cost price l := rfl
    rw [c]
    rcases shortArm i false e with rfl|rfl
    · have g := lower.1
      simp [across,Two,cost,price] at g ⊢
      linarith only [g,gt]
    · have g := lower.1
      have diff : cost price l ≠ 2*scale i := by
        intro eq
        have r := congrArg revPath (lower.2 eq)
        rw [revRev] at r
        apply ne;rw [r];rfl
      simp [across,Two,cost,price] at g diff ⊢;omega

theorem valid (strict : Bool) (d : ℕ) : Valid strict (price (d:=d)) := by
  have both {x y : V d} {p} (h : Unique G price x y p) : Both strict price x y p := by
    have g := reverseWin h
    cases strict
    · exact ⟨(uniqueByOpt.mp h).1,(uniqueByOpt.mp g).1⟩
    · exact ⟨h,g⟩
  exact ⟨fun i => both (uniqueGo i),fun i j => both (toPrevWin i j),fun i => both (acrossWin i)⟩
#print axioms valid
end BitScale.Chain
