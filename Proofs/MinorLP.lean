import MinorActive
import StripPlanar

namespace BitScale.Minor
open Finset KleinSwap
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop} {w : Edge V → ℤ}

abbrev Arc (G : V → V → Prop) := {e : Edge V // G e.1 e.2}
abbrev Ix (G : V → V → Prop) := Arc G ⊕ ((V × Arc G) × Bool)
abbrev LPTable (V : Type) := V → V → Route V
def Choice (G : V → V → Prop) (w f : Edge V → ℤ) (r : LPTable V) :=
  ∀ s t p, Walk G s t p → Optimal G w s t (r s t) ∧
    ∀ q, Optimal G w s t q → cost f (r s t) ≤ cost f q

theorem choices (pos : ∀ x y, G x y → 0 < w (x,y)) (f : Edge V → ℤ) :
    ∃ r, Choice G w f r := by
  classical
  let vs := (univ : Finset V).toList
  have all (x : V) : x ∈ vs := by simp [vs]
  have ok (s t : V) : ∃ a : Route V, ∀ p, Walk G s t p →
      Optimal G w s t a ∧ ∀ q, Optimal G w s t q → cost f a ≤ cost f q := by
    by_cases e : ∃ p, Walk G s t p
    · obtain ⟨p,hp⟩ := e
      have valid (a : Route V) (h : Optimal G w s t a) :
          a ∈ candidates vs vs.length := by
        obtain ⟨b,hb,nd,le,eq⟩ := simplifyWalk pos h.1
        have z := eq (le_antisymm le (h.2 _ hb))
        subst b
        have l := nd.length_le_of_subset (l₂:=vs) (fun _ _ => all _)
        simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil] at l
        exact covers _ all _ _ (by omega)
      obtain ⟨q,hq⟩ := existsOptimal vs all pos hp
      obtain ⟨a,_,h,b⟩ := listBest (candidates vs vs.length) (Optimal G w s t)
        (cost f) ⟨q,valid _ hq,hq⟩
      exact ⟨a,fun _ _ => ⟨h,fun l hl => b _ (valid _ hl) hl⟩⟩
    · exact ⟨[],fun p h => (e ⟨p,h⟩).elim⟩
  choose r hr using ok
  exact ⟨r,hr⟩

def delta (e : Arc G) (j : Arc G) : ℝ := if e = j then 1 else 0
def coeff (p : Route V) (j : Arc G) : ℝ := p.count j.val
def priceVec (G : V → V → Prop) (w : Edge V → ℤ) (j : Arc G) : ℝ := w j.val

theorem deltaEval (e : Arc G) : delta e ⬝ᵥ priceVec G w = (w e.val : ℝ) := by
  simp [dotProduct,delta,priceVec,ite_mul]

theorem coeffEval {s t : V} {p : Route V} (walk : Walk G s t p) :
    coeff p ⬝ᵥ priceVec G w = ((cost w p : ℤ) : ℝ) := by
  induction walk with
  | nil => simp [dotProduct,coeff,cost]
  | @step x y t p e _ ih =>
    have eq : (coeff ((x,y)::p) : Arc G → ℝ) = coeff p + delta ⟨(x,y),e⟩ := by
      funext j
      simp [coeff,delta,List.count_cons,Subtype.ext_iff]
    rw [eq,add_dotProduct,ih,deltaEval]
    simp [cost,add_comm]

def recovery (r : LPTable V) (s : V) (e : Arc G) : Arc G → ℝ :=
  coeff (r s e.val.1) + delta e - coeff (r s e.val.2)
def orig (w : Edge V → ℤ) (r : LPTable V) (s : V) (e : Arc G) :=
  cost w (r s e.val.1) + w e.val - cost w (r s e.val.2)
def LPRows (G : V → V → Prop) (w : Edge V → ℤ) (r : LPTable V) : Ix G → Arc G → ℝ
  | .inl e => delta e
  | .inr ((s,e),b) => if ∃ p, Walk G s e.val.1 p then
      if b then recovery r s e else if orig w r s e = 0 then -recovery r s e else 0
    else 0
def rhs (G : V → V → Prop) (w : Edge V → ℤ) (r : LPTable V) : Ix G → ℝ
  | .inl _ => 1
  | .inr ((s,e),b) => if (∃ p, Walk G s e.val.1 p) ∧ b ∧ 0 < orig w r s e then 1 else 0

theorem feasibleRecovery {f : Edge V → ℤ} {r : LPTable V} (choose : Choice G w f r)
    (pos : ∀ x y, G x y → 0 < w (x,y)) :
    feasible (LPRows G w r) (rhs G w r) (priceVec G w) := by
  rintro (e|⟨⟨s,e⟩,b⟩)
  · rw [LPRows,rhs,deltaEval]
    exact_mod_cast (show 1 ≤ w e.val from pos _ _ e.property)
  · by_cases h : ∃ p, Walk G s e.val.1 p
    · obtain ⟨p,hp⟩ := h
      have h₀ := (choose _ _ p hp).1
      have h₁ := h₀.1.join (.step e.property (.nil _))
      have h₂ := (choose _ _ _ h₁).1
      have ge : 0 ≤ orig w r s e := by
        apply sub_nonneg.mpr
        simpa [cost_join,cost] using h₂.2 _ h₁
      have val : recovery r s e ⬝ᵥ priceVec G w = (orig w r s e : ℝ) := by
        rw [recovery,sub_dotProduct,add_dotProduct,deltaEval,coeffEval h₀.1,coeffEval h₂.1]
        simp [orig]
      have yes : ∃ p, Walk G s e.val.1 p := ⟨p,hp⟩
      rcases ge.eq_or_lt with g|g
      · cases b <;> simp [LPRows,rhs,yes,neg_dotProduct,val,←g]
      · cases b
        · simp [LPRows,rhs,yes,g.ne',zero_dotProduct]
        · simp only [LPRows,rhs,yes,g,↓reduceIte,true_and,val]
          exact_mod_cast (show 1 ≤ orig w r s e from g)
    · simp [LPRows,rhs,h,zero_dotProduct]

theorem activeRecovery {r : LPTable V} {s : V} {e : Arc G} {p : Route V}
    (walk : Walk G s e.val.1 p) (eq : orig w r s e = 0) {x : Arc G → ℝ}
    (feas : feasible (LPRows G w r) (rhs G w r) x) :
    ((.inr ((s,e),true)) : Ix G) ∈ active (LPRows G w r) (rhs G w r) x := by
  have a := feas (.inr ((s,e),true))
  have b := feas (.inr ((s,e),false))
  have h : ∃ p, Walk G s e.val.1 p := ⟨p,walk⟩
  simp [LPRows,rhs,h,eq,neg_dotProduct] at a b
  simp [active,rhs,LPRows,h,eq]
  exact le_antisymm a b
#print axioms feasibleRecovery
#print axioms activeRecovery
end
end BitScale.Minor

namespace BitScale.Minor
open Finset KleinSwap
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop} {w : Edge V → ℤ}

def ActiveMinor (G : V → V → Prop) (w f : Edge V → ℤ) (k : ℕ) (B : ℝ) : Prop :=
  ∃ r : LPTable V, Choice G w f r ∧
    feasible (LPRows G w r) (rhs G w r) (priceVec G w) ∧
    ∃ (l : ℕ) (a : Fin l → Ix G) (c : Fin l → Arc G),
      k ≤ l ∧ Function.Injective a ∧ Function.Injective c ∧
      (∀ j, ∃ s e, a j = .inr ((s,e),true)) ∧
      B ≤ ‖(Matrix.of fun i j => ((LPRows G w r (a i) (c j)):ℂ)).det‖ ∧
      (∀ x, feasible (LPRows G w r) (rhs G w r) x →
         Set.range a ⊆ active (LPRows G w r) (rhs G w r) x) ∧
      (∀ x, vertex (LPRows G w r) (rhs G w r) x →
        ∃ T : Set (Ix G), Set.range a ⊆ T ∧ T ⊆ active (LPRows G w r) (rhs G w r) x ∧
          LinearIndepOn ℝ (LPRows G w r) T ∧ Nat.card T = Fintype.card (Arc G))

theorem activeTwin {q k : ℕ} (perm : Equiv.Perm (Fin q)) {B : ℝ} (pB : 0 < B)
    (h : Strip.tightMinor perm k B) :
    ActiveMinor (Strip.twinG q) (Strip.twinW perm) Strip.secondEntry k B := by
  classical
  let G := Strip.twinG q
  let w := Strip.twinW perm
  have pos : ∀ x y, G x y → 0 < w (x,y) := fun x y e => (Strip.twinPeak perm e).1
  obtain ⟨r,ch⟩ := choices pos Strip.secondEntry
  obtain ⟨n,s,e,d,p,l,lower,si,di,valid,wit,mag⟩ := h
  let arc : Fin n → Arc G := fun i => ⟨e i,(wit i).1⟩
  let a : Fin n → Ix G := fun i => .inr ((s i,arc i),true)
  let c : Fin n → Arc G := fun i => ⟨d i,valid i⟩
  have e₁ (i) : r (s i) (e i).1 = p i :=
    ((uniqueByOpt.mp (wit i).2.1).2 _ (ch _ _ _ (wit i).2.1.1).1).symm
  have e₂ (i) : r (s i) (e i).2 = l i := by
    obtain ⟨u,v⟩ := ch _ _ _ (wit i).2.2.1.1
    by_contra ne
    exact (not_lt.mpr (v _ (wit i).2.2.1)) ((wit i).2.2.2.2 _ u (Ne.symm ne))
  have hz (i) : orig w r (s i) (arc i) = 0 := by
    unfold orig
    simp only [arc,e₁,e₂]
    exact sub_eq_zero.mpr (wit i).2.2.2.1
  have nonempty (i) : ∃ p, Walk G (s i) (arc i).val.1 p := ⟨_,(wit i).2.1.1⟩
  have act (x : Arc G → ℝ) (feas : feasible (LPRows G w r) (rhs G w r) x) :
      Set.range a ⊆ active (LPRows G w r) (rhs G w r) x := by
    rintro _ ⟨i,rfl⟩
    exact activeRecovery (wit i).2.1.1 (hz i) feas
  have bd : B ≤ ‖(Matrix.of fun i j => ((LPRows G w r (a i) (c j)):ℂ)).det‖ := by
    refine mag.trans_eq ?_
    congr 2
    ext i j
    have yes := nonempty i
    simp only [Matrix.of_apply,a,LPRows,yes,↓reduceIte,recovery,Pi.sub_apply,Pi.add_apply,
      coeff,delta,Subtype.ext_iff]
    simp [arc,c,e₁,e₂]; split <;> simp
  refine ⟨r,ch,feasibleRecovery ch pos,n,a,c,lower,?_,?_,fun i => ⟨_,_,rfl⟩,bd,act,?_⟩
  · intro i j eq
    obtain ⟨h,g⟩ := Prod.mk.inj (Prod.mk.inj (Sum.inr.inj eq)).1
    exact si (Prod.ext h (congrArg Subtype.val g))
  · exact fun i j eq => di (congrArg Subtype.val eq)
  · intro x vx
    apply extendRows vx _ (act x vx.1)
    exact minorLI a c _ (norm_pos_iff.mp (pB.trans_le bd))
#print axioms activeTwin
end
end BitScale.Minor

namespace BitScale.Minor
open Strip Real
noncomputable section

def BigMinors : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ q : ℕ, ∃ perm : Equiv.Perm (Fin q),
    let n := Fintype.card (Vertex q)
    let m := Fintype.card (Twin q)
    N ≤ n ∧ N ≤ m ∧
    oppositeSides (graph q) ∧
    (∀ x y, graph q x y → x.1.val < y.1.val) ∧
    (∀ e, 1 ≤ weight perm e ∧ weight perm e ≤ n) ∧
    rowMinor perm ⌈c*n⌉₊ (target c n) ∧
    planar (twinG q) ∧
    (∀ x y, twinG q x y → (base x).1.val < (base y).1.val ∧
      1 ≤ twinW perm (x,y) ∧ twinW perm (x,y) ≤ m) ∧
    ActiveMinor (twinG q) (twinW perm) secondEntry ⌈c*m⌉₊ (target c m)

theorem theoremF1_of_phase (P b : ℕ) (δ : ℝ) (hP : 0 < P) (hb : 1 < b)
    (hδ : 0 < δ) (phaseAvg : PhaseEstimate P b δ) : BigMinors := by
  obtain ⟨c,cp,h⟩ := largeStripsOfPhase P b δ hP hb hδ phaseAvg
  refine ⟨c,cp,fun N => ?_⟩
  obtain ⟨q,perm,lo,lo',_,price,twin,one,two⟩ := h N
  exact ⟨q,perm,lo,lo',(oneDisk perm).1,(oneDisk perm).2.2.1,price,one,(twoDisks perm).1,
    twin,activeTwin perm (exp_pos _) two⟩
#print axioms theoremF1_of_phase
end
end BitScale.Minor
