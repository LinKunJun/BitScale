import SurviveDefs
namespace BitScale.Survive
open Finset Fraction
open scoped Classical

def score (D : Finset ℕ) (x : ℕ) : ℤ := (x:ℤ) - 8*((D ∩ range x).card:ℤ)

theorem scoreDiff (D : Finset ℕ) (a b : ℕ) (le : a ≤ b) :
    score D b - score D a = (b:ℤ)-a-8*((D ∩ Ico a b).card:ℤ) := by
  have eq : D ∩ range b = D ∩ range a ∪ D ∩ Ico a b := by
    ext i
    simp only [mem_union,mem_inter,mem_Ico,mem_range]
    grind
  have dis : Disjoint (D ∩ range a) (D ∩ Ico a b) := by
    apply disjoint_left.mpr
    intro i h g
    exact (not_lt.mpr (mem_Ico.mp (mem_inter.mp g).2).1) (mem_range.mp (mem_inter.mp h).2)
  unfold score
  rw [eq,card_union_of_disjoint dis]
  omega

theorem rise (D : Finset ℕ) (x : ℕ) : score D (x+1) ≤ score D x + 1 := by
  have := scoreDiff D x (x+1) (by omega)
  omega

def Left (D : Finset ℕ) (x : ℕ) := ∀ a ≤ x, score D a ≤ score D (x+1)
def Right (k : ℕ) (D : Finset ℕ) (x : ℕ) := ∀ b, x < b → b ≤ k → score D x ≤ score D b

theorem survivors (k : ℕ) (D : Finset ℕ) :
    ∃ S : Finset ℕ, k ≤ S.card + 16*D.card ∧
      ∀ x ∈ S, x < k ∧ Left D x ∧ Right k D x := by
  classical
  let A := (range k).filter (Left D)
  let B := (range k).filter (Right k D)
  let J := range (k-8*D.card)
  have endScore : ((k:ℤ)-8*D.card) ≤ score D k := by
    have inc : (D ∩ range k).card ≤ D.card := card_le_card inter_subset_left
    unfold score
    omega
  have zero : score D 0 = 0 := by simp [score]
  have left : J ⊆ A.image (fun x => (score D (x+1)-1).toNat) := by
    intro i hi
    have bound := mem_range.mp hi
    have ex : ∃ x, (i:ℤ) < score D x := ⟨k,by omega⟩
    let y := Nat.find ex
    have spec : (i:ℤ) < score D y := Nat.find_spec ex
    have mx : y ≤ k := Nat.find_min' ex (by omega)
    have pos : 0 < y := by
      by_contra! b
      rw [Nat.eq_zero_of_le_zero b,zero] at spec
      omega
    let x := y-1
    have eq : x+1 = y := by unfold x;omega
    have pre : ∀ j ≤ x, score D j ≤ (i:ℤ) := by
      intro j hj
      exact le_of_not_gt (Nat.find_min ex (show j < y by omega))
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · intro j hj; rw [eq]; exact (pre j hj).trans spec.le
    · have a := rise D x
      have b := pre x le_rfl
      rw [eq] at a ⊢
      omega
  have right : J ⊆ B.image (fun x => (score D x).toNat) := by
    intro i hi
    have bound := mem_range.mp hi
    let P := fun x => score D x ≤ (i:ℤ)
    let x := Nat.findGreatest P k
    have hx : score D x ≤ (i:ℤ) := Nat.findGreatest_spec (P:=P) (Nat.zero_le k) (by unfold P;omega)
    have mx : x ≤ k := Nat.findGreatest_le (P:=P) k
    have lt : x < k := by
      by_contra! no
      rw [le_antisymm mx no] at hx
      omega
    have high (j) (h : x < j) (u : j ≤ k) : (i:ℤ) < score D j :=
      lt_of_not_ge (Nat.findGreatest_is_greatest (P:=P) h u)
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr lt,?_⟩,?_⟩
    · intro j h u;exact hx.trans (high j h u).le
    · have a := rise D x
      have b := high (x+1) (by omega) lt
      omega
  have al := (card_le_card left).trans card_image_le
  have bl := (card_le_card right).trans card_image_le
  have c : (A ∪ B).card ≤ k := by
    rw [←card_range k]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have u := card_union_add_card_inter A B
  have jc : J.card = k-8*D.card := card_range _
  refine ⟨A ∩ B,by omega,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := mem_inter.mp hx
  exact ⟨mem_range.mp (mem_filter.mp a).1,(mem_filter.mp a).2,(mem_filter.mp b).2⟩

#print axioms survivors
end BitScale.Survive

namespace BitScale.Survive
open Finset Fraction
open scoped Classical

variable {k : ℕ} {D : Finset ℕ} {G : ℕ → ℕ → Prop}

def reach (G : ℕ → ℕ → Prop) (k : ℕ) (D : Finset ℕ) (x y : ℕ) :=
  ∃ n, Chain G (fun i => i < k ∧ i ∉ D) x y n

theorem live {x} (r : Right k D x) (h : x < k) : x ∉ D := by
  intro m
  have le := r (x+1) (by omega) h
  have count : 0 < (D ∩ Ico x (x+1)).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨m,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩⟩
  have gap := scoreDiff D x (x+1) (by omega)
  omega

theorem live' {x} (r : Left D x) : x ∉ D := by
  intro m
  have le := r x le_rfl
  have count : 0 < (D ∩ Ico x (x+1)).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨m,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩⟩
  have gap := scoreDiff D x (x+1) (by omega)
  omega

theorem doubleMass (S T : Finset ℕ) (t : ℕ) (R : ℕ → Prop)
    (dis : Disjoint S T) (ts : T.card = t)
    (low : t ≤ 2*(S.filter R).card)
    (loss : 4*(D ∩ T).card ≤ t)
    (expand : ∀ U ⊆ T, t ≤ 4*U.card → ∃ y ∈ U, R y ∨ y ∈ D) :
    t ≤ ((S ∪ T).filter R).card := by
  classical
  let bad := T \ (T.filter R ∪ (D ∩ T))
  have sub : bad ⊆ T := sdiff_subset
  have few : 4*bad.card < t := by
    by_contra! no
    obtain ⟨y,m,case⟩ := expand bad sub no
    obtain ⟨yes,neg⟩ := mem_sdiff.mp m
    apply neg
    exact mem_union.mpr (case.imp (fun a => mem_filter.mpr ⟨yes,a⟩) (fun a => mem_inter.mpr ⟨a,yes⟩))
  have le : T.card ≤ bad.card + (T.filter R ∪ (D ∩ T)).card := card_le_card_sdiff_add_card
  have upper := card_union_le (T.filter R) (D ∩ T)
  rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
  omega

theorem forward (exp : Local k G) {x : ℕ} (r : Right k D x) (i : ℕ) (endPt : x+2^i ≤ k) :
    2^i ≤ 2*((Ico x (x+2^i)).filter (reach G k D x)).card := by
  classical
  induction i with
  | zero =>
    have p : reach G k D x x := ⟨1,.point _ ⟨endPt,live r endPt⟩⟩
    have h : 0 < ((Ico x (x+2^0)).filter (reach G k D x)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by norm_num⟩,p⟩⟩
    rw [pow_zero] at h ⊢
    omega
  | succ i ih =>
    let t := 2^i
    have pt : 0 < t := by unfold t; positivity
    rw [pow_succ] at endPt ⊢
    change x+t*2 ≤ k at endPt
    change t*2 ≤ 2*((Ico x (x+t*2)).filter (reach G k D x)).card
    have left := ih (show x+t ≤ k by omega)
    have sub : D ∩ Ico (x+t) (x+t*2) ⊆ D ∩ Ico x (x+t*2) := by
      intro u hu
      simp only [mem_inter,mem_Ico] at *
      exact ⟨hu.1,by omega⟩
    have le := card_le_card sub
    have gap := scoreDiff D x (x+t*2) (by omega)
    have bound := r (x+t*2) (by omega) endPt
    rw [← Ico_union_Ico_eq_Ico (show x ≤ x+t by omega) (show x+t ≤ x+t*2 by omega)]
    rw [show t*2 = 2*t by omega] at endPt
    nth_rw 1 [Nat.mul_comm t]
    apply Nat.mul_le_mul_left
    apply doubleMass (D:=D) (Ico x (x+t)) (Ico (x+t) (x+t*2)) t _ (Ico_disjoint_Ico_consecutive _ _ _) (by rw [Nat.card_Ico];omega) left (by omega)
    intro U su size
    have e := exp x t 0 pt (by omega) (by omega) _ U
      (filter_subset (reach G k D x) (Ico x (x+t)))
      (by simpa [Nat.mul_comm 2] using su)
      (by change t ≤ 2*((Ico x (x+t)).filter (reach G k D x)).card at left;omega) size
    obtain ⟨a,ma,b,mb,edge⟩ := e
    obtain ⟨n,path⟩ := (mem_filter.mp ma).2
    refine ⟨b,mb,?_⟩
    by_cases bad : b ∈ D
    · exact .inr bad
    have bl := (mem_Ico.mp (su mb)).2
    exact .inl ⟨_,.join path (.point b ⟨by omega,bad⟩) edge⟩
#print axioms forward
end BitScale.Survive

namespace BitScale.Survive
open Finset Fraction
open scoped Classical
variable {k : ℕ} {D : Finset ℕ} {G : ℕ → ℕ → Prop}

theorem backward (exp : Local k G) {x : ℕ} (r : Left D x) (limit : x < k)
    (i : ℕ) (endPt : 2^i ≤ x+1) :
    2^i ≤ 2*((Ico (x+1-2^i) (x+1)).filter (fun j => reach G k D j x)).card := by
  classical
  induction i with
  | zero =>
    have p : reach G k D x x := ⟨1,.point _ ⟨limit,live' r⟩⟩
    have h : 0 < ((Ico (x+1-2^0) (x+1)).filter (fun j => reach G k D j x)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,p⟩⟩
    rw [pow_zero] at h ⊢
    omega
  | succ i ih =>
    let t := 2^i
    have pt : 0 < t := by unfold t; positivity
    rw [pow_succ] at endPt ⊢
    change t*2 ≤ x+1 at endPt
    let a := x+1-t*2
    let b := x+1-t
    have left := ih (show t ≤ x+1 by omega)
    have lt : a < b := by unfold a b;omega
    have bt : b < x+1 := by unfold b;omega
    have atb : a+t=b := by unfold a b;omega
    have tc : a+2*t=x+1 := by unfold a;omega
    have sub : D ∩ Ico a b ⊆ D ∩ Ico a (x+1) := by
      intro u hu
      simp only [mem_inter,mem_Ico] at hu ⊢
      exact ⟨hu.1,by omega⟩
    have le := card_le_card sub
    have gap := scoreDiff D a (x+1) (by omega)
    have bound := r a (by omega)
    change t*2 ≤ 2*((Ico a (x+1)).filter (fun j => reach G k D j x)).card
    rw [← Ico_union_Ico_eq_Ico lt.le bt.le,union_comm,Nat.mul_comm t]
    apply Nat.mul_le_mul_left
    have dis := (Ico_disjoint_Ico_consecutive a b (x+1)).symm
    apply doubleMass (D:=D) (Ico b (x+1)) (Ico a b) t _ dis (by rw [Nat.card_Ico];omega) left (by omega)
    intro U su size
    have e := exp a t 0 pt (by omega) (by omega) U _
      (by rwa [atb]) (show (Ico b (x+1)).filter (fun j => reach G k D j x) ⊆ _ by
        rw [Nat.add_zero,Nat.add_zero,atb,tc]; exact filter_subset _ _)
      size (by change t ≤ 2*((Ico b (x+1)).filter (fun j => reach G k D j x)).card at left;omega)
    obtain ⟨u,mu,v,mv,edge⟩ := e
    obtain ⟨n,path⟩ := (mem_filter.mp mv).2
    refine ⟨u,mu,?_⟩
    by_cases bad : u ∈ D
    · exact .inr bad
    have bl := (mem_Ico.mp (su mu)).2
    exact .inl ⟨_,.join (.point u ⟨by omega,bad⟩) path edge⟩
#print axioms backward
end BitScale.Survive

namespace BitScale.Survive
open Finset Fraction
open scoped Classical
variable {k : ℕ} {D : Finset ℕ} {G : ℕ → ℕ → Prop}

theorem connect (exp : Local k G) {x y : ℕ} (r : Right k D x) (l : Left D y)
    (xy : x < y) (bound : y < k) : ∃ n, 2 ≤ n ∧ Chain G (fun i => i < k ∧ i ∉ D) x y n := by
  let t := (y+1-x)/2
  let g := (y+1-x)%2
  have pt : 0 < t := by unfold t;omega
  have pg : g ≤ 1 := by unfold g;omega
  have eq : x+2*t+g=y+1 := by unfold t g;omega
  let i := Nat.log2 t
  have low : 2^i ≤ t := Nat.log2_self_le pt.ne'
  have high : t < 2^i*2 := by simpa [i,pow_succ] using (Nat.lt_log2_self (n:=t))
  have f := forward exp r i (by omega)
  have b := backward exp l bound i (by omega)
  let S := (Ico x (x+2^i)).filter (reach G k D x)
  let T := (Ico (y+1-2^i) (y+1)).filter (fun j => reach G k D j y)
  have ssub : S ⊆ Ico x (x+t) := by
    intro j hj
    have h := mem_Ico.mp (mem_filter.mp hj).1
    exact mem_Ico.mpr ⟨h.1,by omega⟩
  have tsub : T ⊆ Ico (x+t+g) (x+2*t+g) := by
    intro j hj
    have h := mem_Ico.mp (mem_filter.mp hj).1
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  obtain ⟨u,s,v,t',edge⟩ := exp x t g pt pg (by omega) S T ssub tsub
    (by unfold S;omega) (by unfold T;omega)
  obtain ⟨m,a⟩ := (mem_filter.mp s).2
  obtain ⟨n,d⟩ := (mem_filter.mp t').2
  exact ⟨m+n,by have := a.pos;have := d.pos;omega,.join a d edge⟩

theorem glue {A : Type} {G : A → A → Prop} {ok : A → Prop} {u v t : A} {m n}
    (a : Chain G ok u v m) (b : Chain G ok v t n) :
    ∃ r, Chain G ok u t r ∧ r+1=m+n := by
  induction b with
  | point => exact ⟨m,a,rfl⟩
  | @join x y z w p q f g e ih _ =>
    obtain ⟨r,h,b⟩ := ih a
    exact ⟨_,.join h g e,by omega⟩

theorem spanning (exp : Local k G) (S : Finset ℕ)
    (h : ∀ x ∈ S, x < k ∧ Left D x ∧ Right k D x) (ne : S.Nonempty) :
    ∃ x y n, y ∈ S ∧ (∀ z ∈ S, z ≤ y) ∧ S.card ≤ n ∧
      Chain G (fun i => i < k ∧ i ∉ D) x y n := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let y := S.max' ne
    have my : y ∈ S := S.max'_mem ne
    have max (z) (hz : z ∈ S) : z ≤ y := S.le_max' z hz
    by_cases a : (S.erase y).Nonempty
    · obtain ⟨x,v,n,mv,_,big,path⟩ := ih (S.erase y) (erase_ssubset my)
        (fun z m => h z (mem_of_mem_erase m)) a
      have vy := lt_of_le_of_ne (max v (mem_of_mem_erase mv)) (mem_erase.mp mv).1
      obtain ⟨m,mm,step⟩ := connect exp (h v (mem_of_mem_erase mv)).2.2 (h y my).2.1 vy (h y my).1
      obtain ⟨r,t,eq⟩ := glue path step
      have c := card_erase_add_one my
      exact ⟨x,y,r,my,max,by omega,t⟩
    · have c := card_erase_add_one my
      have empty := not_nonempty_iff_eq_empty.mp a
      rw [empty,card_empty] at c
      exact ⟨y,y,1,my,max,by omega,.point y ⟨(h y my).1,live' (h y my).2.1⟩⟩

/-- Stronger loss bound k−16s (the manuscript only needs k−24s). -/
theorem survive (exp : Local k G) (pos : 0 < k) (few : 48*D.card ≤ k) :
    ∃ x y n, k ≤ 2*n ∧ k ≤ n + 16*D.card ∧
      Chain G (fun i => i < k ∧ i ∉ D) x y n := by
  obtain ⟨S,c,h⟩ := survivors k D
  obtain ⟨x,y,n,_,_,le,path⟩ := spanning exp S h (card_pos.mp (by omega))
  exact ⟨x,y,n,by omega,by omega,path⟩

#print axioms survive
end BitScale.Survive
