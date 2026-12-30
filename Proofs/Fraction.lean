import AnalysisBounds
namespace BitScale.Fraction
open Finset

/-- A path written as a nonempty concatenation tree. The number is the
number of vertices. Forward acyclicity supplies simplicity separately. -/
inductive Chain {V : Type} (G : V → V → Prop) (ok : V → Prop) : V → V → ℕ → Prop
| point (x : V) : ok x → Chain G ok x x 1
| join {x y z t n m} : Chain G ok x y n → Chain G ok z t m → G y z → Chain G ok x t (n+m)

variable {A B E : Type} {G : A → A → Prop} {ok : A → Prop} {x y : A} {n : ℕ}

theorem Chain.map (h : Chain G ok x y n) (f : A → B) {H : B → B → Prop} {p : B → Prop}
    (legal : ∀ u, ok u → p (f u)) (edge : ∀ u v, G u v → H (f u) (f v)) :
    Chain H p (f x) (f y) n := by
  induction h with
  | point u a => exact .point _ (legal _ a)
  | join _ _ e a b => exact .join a b (edge _ _ e)

theorem Chain.rev (h : Chain G ok x y n) (f : A → B) {H : B → B → Prop} {p : B → Prop}
    (legal : ∀ u, ok u → p (f u)) (edge : ∀ u v, G u v → H (f v) (f u)) :
    Chain H p (f y) (f x) n := by
  induction h with
  | point u a => exact .point _ (legal _ a)
  | join _ _ e a b => rw [Nat.add_comm]; exact .join b a (edge _ _ e)

theorem Chain.first (h : Chain G ok x y n) : ok x := by
  induction h with
  | point u a => exact a
  | join _ _ _ a _ => exact a

theorem Chain.last (h : Chain G ok x y n) : ok y := by
  induction h with
  | point u a => exact a
  | join _ _ _ _ b => exact b

theorem Chain.pos (h : Chain G ok x y n) : 0 < n := by
  induction h with
  | point => decide
  | join _ _ _ a b => omega

theorem Chain.span (h : Chain G ok x y n) (f : A → ℕ)
    (edge : ∀ u v, ok u → ok v → G u v → f u < f v) : f x + n ≤ f y + 1 := by
  induction h with
  | point => exact le_rfl
  | join a b e ih jh => have := edge _ _ a.last b.first e; omega

/-- A recursively reflected Cartesian graph with designated entry and exit maps. -/
structure Box (A E : Type) where
  adj : A → A → Prop
  port : Bool → E → A

def width (N : ℕ) := (N+7)/8

def slot {N : ℕ} (side : Bool) (i : Fin (width N)) : Fin N :=
  if side then ⟨N-1-2*i.val,by have hi : i.val < (N+7)/8 := i.isLt; omega⟩
  else ⟨2*i.val,by have hi : i.val < (N+7)/8 := i.isLt; omega⟩

def extend {N : ℕ} (m : Fin N → Bool) (R : Box A E) :
    Box (Fin N × A) (Fin (width N) × E) where
  adj u v := (u.1 < v.1 ∧ u.2 = v.2) ∨
    (u.1 = v.1 ∧ if m u.1 then R.adj v.2 u.2 else R.adj u.2 v.2)
  port s e := (slot s e.1, R.port (s ^^ m (slot s e.1)) e.2)

def Alternates {N : ℕ} (m : Fin N → Bool) :=
  ∀ i j : Fin N, i.val % 2 = 0 → i.val+1=j.val → m i ≠ m j

def Strong [Fintype A] [Fintype E] (R : Box A E) (d : ℕ) :=
  ∀ D : Finset A, 4*32^d * D.card ≤ Fintype.card A →
  ∃ bad : Bool → Finset E,
    (∀ s, (bad s).card * Fintype.card A ≤ 32^d * D.card * Fintype.card E) ∧
    ∀ e f, e ∉ bad false → f ∉ bad true → ∃ l,
      Chain R.adj (fun x => x ∉ D) (R.port false e) (R.port true f) l ∧
      Fintype.card A ≤ 8^d * l

def seed : Box Unit Unit := ⟨fun _ _ => False,fun _ _ => ()⟩
theorem seedStrong : Strong seed 0 := by
  intro D h
  simp at h
  have d : D = ∅ := card_eq_zero.mp (by omega)
  subst D
  exact ⟨fun _ => ∅, by simp, fun _ _ _ _ => ⟨1,.point () (by simp),by simp⟩⟩

variable [Fintype A] [Fintype E] [Nonempty A] [Nonempty E]
variable {N : ℕ} {m : Fin N → Bool}

def Sliced (R : Box A E) (m : Fin N → Bool) (D : Finset (Fin N × A))
    (d : ℕ) (good : Fin N → Prop) (loss : Fin N → Bool → Finset E) : Prop :=
  (∀ i, good i → ∀ s, 4*(loss i s).card ≤ Fintype.card E) ∧
  (∀ i s e, e ∉ loss i s → good i) ∧
  ∀ i e f, e ∉ loss i false → f ∉ loss i true → ∃ l,
    Chain (extend m R).adj (fun x => x ∉ D)
      (i,R.port (false ^^ m i) e) (i,R.port (true ^^ m i) f) l ∧
    Fintype.card A ≤ 8^d * l

theorem shared {R : Box A E} {D : Finset (Fin N × A)} {d : ℕ}
    {good : Fin N → Prop} {loss : Fin N → Bool → Finset E}
    (sl : Sliced R m D d good loss)
    {i j : Fin N} (gi : good i) (gj : good j) :
    ∃ x, x ∉ loss i true ∧ x ∉ loss j false := by
  classical
  by_contra! fail
  have sub : (univ : Finset E) ⊆ loss i true ∪ loss j false := by
    intro x _
    by_cases e : x ∈ loss i true
    · exact mem_union_left _ e
    · exact mem_union_right _ (fail x e)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ] at h
  have := Fintype.card_pos (α:=E)
  have a := sl.1 i gi true
  have b := sl.1 j gj false
  omega

def Pairs {N : ℕ} (good : Fin N → Prop) (a b : Fin N) (S : Finset ℕ) :=
  ∀ k ∈ S, ∃ i j : Fin N, i.val = 2*k ∧ j.val = 2*k+1 ∧ a < i ∧ j < b ∧ good i ∧ good j

theorem traverse {R : Box A E} {D : Finset (Fin N × A)} {d : ℕ}
    {good : Fin N → Prop} {loss : Fin N → Bool → Finset E}
    (sl : Sliced R m D d good loss) (alt : Alternates m)
    (S : Finset ℕ) (ne : S.Nonempty) (a b : Fin N) (pairs : Pairs good a b S)
    (e f : E) (he : e ∉ loss a false) (hf : f ∉ loss b true) :
    ∃ l, Chain (extend m R).adj (fun x => x ∉ D)
      (a,R.port (false ^^ m a) e) (b,R.port (true ^^ m b) f) l ∧
      (S.card+1)*Fintype.card A ≤ 8^d*l := by
  classical
  induction S using Finset.strongInductionOn generalizing a e
  rename_i S ih
  · let k := S.min' ne
    have km : k ∈ S := min'_mem _ _
    obtain ⟨i,j,ii,jj,ai,jb,gi,gj⟩ := pairs k km
    have flip := alt i j (by omega) (by omega)
    obtain ⟨z,gz,az,zb,mz,zle⟩ : ∃ z, good z ∧ a < z ∧ z < b ∧ m z ≠ m a ∧ z.val ≤ 2*k+1 := by
      by_cases v : m i = m a
      · exact ⟨j,gj,by omega,jb,by intro h; exact flip (v.trans h.symm),by omega⟩
      · exact ⟨i,gi,ai,by omega,v,by omega⟩
    have ga := sl.2.1 a false e he
    have gb := sl.2.1 b true f hf
    have connect (x y : Fin N) (lt : x < y) (diff : m x ≠ m y) (u : E) :
        (extend m R).adj (x,R.port (true ^^ m x) u) (y,R.port (false ^^ m y) u) := by
      left
      refine ⟨lt,?_⟩
      have r : (true ^^ m x) = (false ^^ m y) := by cases v : m x <;> cases w : m y <;> simp [v,w] at diff ⊢
      exact congrArg (fun b => R.port b u) r
    obtain ⟨u,lu,ru⟩ := shared sl ga gz
    obtain ⟨l,pl,bl⟩ := sl.2.2 a e u he lu
    have cut := connect a z az (Ne.symm mz) u
    by_cases rem : (S.erase k).Nonempty
    · have sub : Pairs good z b (S.erase k) := by
        intro t mem
        obtain ⟨neq,mt⟩ := mem_erase.mp mem
        have kt : k ≤ t := min'_le S t mt
        obtain ⟨v,w,hv,hw,_,wb,gv,gw⟩ := pairs t mt
        exact ⟨v,w,hv,hw,by omega,wb,gv,gw⟩
      obtain ⟨r,pr,br⟩ := ih (S.erase k) (erase_ssubset km) rem z sub u ru
      refine ⟨l+r,.join pl pr cut,?_⟩
      rw [Nat.mul_add,←Finset.card_erase_add_one km,Nat.add_mul  _ 1,one_mul]
      omega
    · have card : S.card = 1 := by
        have zero := Finset.not_nonempty_iff_eq_empty.mp rem
        have := card_erase_add_one km
        rw [zero,card_empty] at this
        omega
      by_cases v : m a = m b
      · obtain ⟨w,lw,rw'⟩ := shared sl gz gb
        obtain ⟨g,pg,bg⟩ := sl.2.2 z u w ru lw
        obtain ⟨r,pr,br⟩ := sl.2.2 b w f rw' hf
        refine ⟨l+(g+r),.join pl (.join pg pr (connect z b zb (by rw [←v];exact mz) w)) cut,?_⟩
        rw [card,Nat.mul_add,Nat.mul_add];omega
      · obtain ⟨w,lw,rw'⟩ := shared sl ga gb
        obtain ⟨g,pg,bg⟩ := sl.2.2 a e w he lw
        obtain ⟨r,pr,br⟩ := sl.2.2 b w f rw' hf
        refine ⟨g+r,.join pg pr (connect a b (az.trans zb) v w),?_⟩
        rw [card,Nat.mul_add];omega
end BitScale.Fraction

namespace BitScale.Fraction
open Finset
variable {A E U : Type} [Fintype A] [Fintype E]
variable {N : ℕ}

theorem filterSigma (f : A → Finset E) [DecidableEq E] :
    (univ.filter fun x : A × E => x.2 ∈ f x.1).card = ∑ x, (f x).card := by
  rw [card_filter,Fintype.sum_prod_type]
  simp

theorem fiberMass [DecidableEq A] [DecidableEq E] (D : Finset (A × E)) :
    (∑ x, (univ.filter fun y => (x,y) ∈ D).card) = D.card := by
  rw [←filterSigma (A:=A) (E:=E) (fun x => univ.filter fun y => (x,y) ∈ D)]
  simp

theorem sideSlot (s : Bool) (N : ℕ) : Function.Injective (slot (N:=N) s) := by
  intro i j e
  have g := congrArg Fin.val e
  have a : i.val < (N+7)/8 := i.isLt
  have b : j.val < (N+7)/8 := j.isLt
  apply Fin.ext
  cases s <;> simp [slot] at g <;> omega

theorem middle (N : ℕ) (hn : 64 ≤ N) (bad : Finset (Fin N)) (few : 32*bad.card ≤ N)
    (a b : Fin (width N)) :
    ∃ S : Finset ℕ, S.Nonempty ∧ N ≤ 8*(S.card + 1) ∧
      Pairs (fun i => i ∉ bad) (slot false a) (slot true b) S := by
  classical
  let mid := (range (N/2-width N)) \ range (width N)
  let erased := bad.image (fun i => i.val/2)
  let S := mid \ erased
  have count : N ≤ 8*(S.card+1) := by
    have hw : width N = (N+7)/8 := rfl
    have h1 := card_le_card_sdiff_add_card (s := range (N/2-width N)) (t := range (width N))
    rw [card_range,card_range] at h1
    change N / 2 - width N ≤ mid.card + width N at h1
    have h2 : mid.card ≤ S.card + erased.card := card_le_card_sdiff_add_card
    have h3 : erased.card ≤ bad.card := card_image_le
    omega
  refine ⟨S,card_pos.mp (by omega),count,?_⟩
  intro k hk
  obtain ⟨hk,nk⟩ := mem_sdiff.mp hk
  obtain ⟨hi,hlo⟩ := mem_sdiff.mp hk
  rw [mem_range] at hi
  simp only [mem_range,not_lt] at hlo
  let i : Fin N := ⟨2*k,by omega⟩
  let j : Fin N := ⟨2*k+1,by omega⟩
  have vi : i.val = 2*k := rfl
  have vj : j.val = 2*k+1 := rfl
  refine ⟨i,j,rfl,rfl,?_,?_,?_,?_⟩
  · change 2*a.val < i.val; omega
  · change j.val < N-1-2*b.val; omega
  · exact fun hb => nk (mem_image.mpr ⟨i,hb,by omega⟩)
  · exact fun hb => nk (mem_image.mpr ⟨j,hb,by omega⟩)

theorem manyRows {d : ℕ} [Nonempty A] (f : Fin N → Finset A) (count : ℕ)
    (mass : ∑ i, (f i).card = count)
    (budget : 4*32^(d+1)*count ≤ N * Fintype.card A) :
    ∃ b : Finset (Fin N), 32*b.card ≤ N ∧
      ∀ i, i ∉ b ↔ 4*32^d*(f i).card ≤ Fintype.card A := by
  let b := univ.filter (fun i => Fintype.card A < 4*32^d*(f i).card)
  refine ⟨b,?_,by simp [b]⟩
  have z := sum_le_sum (s := b) (f:=fun _ => Fintype.card A)
    (g:=fun i => 4*32^d*(f i).card) (fun i hi => (mem_filter.mp hi).2.le)
  rw [sum_const, smul_eq_mul, ←mul_sum] at z
  have y : (∑ i ∈ b, (f i).card) ≤ count := by
    rw [←mass]; exact sum_le_sum_of_subset (subset_univ _)
  have g := Nat.mul_le_mul_left 32 (z.trans (Nat.mul_le_mul_left _ y))
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=A))
  rw [pow_succ] at budget
  linarith only [g,budget]

theorem slicing [Nonempty A] {d : ℕ} {R : Box A E} (strong : Strong R d)
    (m : Fin N → Bool) (D : Finset (Fin N × A)) [DecidableEq A]
    (bad : Finset (Fin N)) (f : Fin N → Finset A)
    (rule : ∀ i x, x ∈ f i ↔ (i,x) ∈ D)
    (threshold : ∀ i, i ∉ bad ↔ 4*32^d*(f i).card ≤ Fintype.card A) :
    ∃ loss : Fin N → Bool → Finset E, Sliced R m D d (fun i => i ∉ bad) loss ∧
      ∀ i s, (loss i s).card * Fintype.card A ≤ 4*32^d*(f i).card*Fintype.card E := by
  classical
  have per (i : Fin N) :
      ∃ loss : Bool → Finset E,
        (∀ s, (loss s).card * Fintype.card A ≤ 4*32^d*(f i).card*Fintype.card E) ∧
        (i ∉ bad → ∀ s, 4*(loss s).card ≤ Fintype.card E) ∧
        (∀ s e, e ∉ loss s → i ∉ bad) ∧
        ∀ e g, e ∉ loss false → g ∉ loss true → ∃ l,
         Chain R.adj (fun x => x ∉ f i) (R.port false e) (R.port true g) l ∧
          Fintype.card A ≤ 8^d * l := by
    by_cases b : i ∈ bad
    · have large := lt_of_not_ge (mt (threshold i).mpr (not_not.mpr b))
      refine ⟨fun _ => univ,fun _ => ?_,by simp [b],by simp,by simp⟩
      rw [card_univ,Nat.mul_comm (Fintype.card E)]
      exact Nat.mul_le_mul_right _ large.le
    · have low := (threshold i).mp b
      obtain ⟨L,s,p⟩ := strong (f i) low
      refine ⟨L,fun t => ?_,fun _ t => ?_,fun _ _ _ => b,p⟩
      · exact (s t).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))))
      · by_cases pos : 0 < Fintype.card A
        · apply Nat.le_of_mul_le_mul_right _ pos
          linarith only [Nat.mul_le_mul_right (Fintype.card E) low,Nat.mul_le_mul_left 4 (s t)]
        · exfalso
          exact (not_lt.mpr (Nat.le_of_not_gt pos)) (Fintype.card_pos (α:=A))
  choose L ok using per
  refine ⟨fun i s => L i (s ^^ m i),⟨fun i b s => (ok i).2.1 b _,
    fun i s e he => (ok i).2.2.1 _ _ he,?_⟩,fun i s => (ok i).1 _⟩
  intro i e g he hg
  have legal (x) (hx : x ∉ f i) : (i,x) ∉ D := mt (rule i x).mpr hx
  dsimp only at he hg
  cases h : m i
  · rw [h] at he hg
    obtain ⟨l,pl,bl⟩ := (ok i).2.2.2 e g he hg
    refine ⟨l,pl.map (fun x => (i,x)) legal ?_,bl⟩
    intro x y e
    exact .inr ⟨rfl,by simpa only [h, Bool.false_eq_true, ↓reduceIte] using e⟩
  · rw [h] at he hg
    obtain ⟨l,pl,bl⟩ := (ok i).2.2.2 g e hg he
    refine ⟨l,pl.rev (fun x => (i,x)) legal ?_,bl⟩
    intro x y e
    exact .inr ⟨rfl,by simpa only [h, ↓reduceIte] using e⟩
end BitScale.Fraction

namespace BitScale.Fraction
open Finset
variable {A E : Type} [Fintype A] [Fintype E] [Nonempty A] [Nonempty E]
variable {N : ℕ}

theorem strongExtend {R : Box A E} {d : ℕ} (strong : Strong R d)
    (m : Fin N → Bool) (hn : 64 ≤ N) (alt : Alternates m) :
    Strong (extend m R) (d+1) := by
  classical
  intro D budget
  rw [Fintype.card_prod,Fintype.card_fin] at budget
  let f := fun i => univ.filter fun x => (i,x) ∈ D
  have mass : (∑ i, (f i).card) = D.card := fiberMass D
  obtain ⟨bad,few,threshold⟩ := manyRows f D.card mass budget
  obtain ⟨loss,sl,bound⟩ := slicing strong m D bad f (by simp [f]) threshold
  let deleted := fun s => univ.filter fun e : Fin (width N) × E => e.2 ∈ loss (slot s e.1) s
  refine ⟨deleted,?_,?_⟩
  · intro s
    have avg : (∑ i : Fin (width N), (f (slot s i)).card) ≤ D.card := by
      rw [←mass,←sum_image (f:=fun i => (f i).card) (sideSlot s N).injOn]
      exact sum_le_sum_of_subset (subset_univ _)
    have costs := sum_le_sum (s:=univ) (fun (i : Fin (width N)) _ => bound (slot s i) s)
    rw [←sum_mul,←sum_mul,←mul_sum] at costs
    have c := costs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ avg))
    have ratio : N ≤ 8*width N := by unfold width; omega
    have e : (deleted s).card = ∑ i : Fin (width N), (loss (slot s i) s).card :=
      filterSigma (fun i => loss (slot s i) s)
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,e,pow_succ]
    exact calc
      _ = (∑ i : Fin (width N), (loss (slot s i) s).card)*Fintype.card A*N := by ring
      _ ≤ _ := Nat.mul_le_mul c ratio
      _ = _ := by ring
  · rintro ⟨a,e⟩ ⟨b,g⟩ he hg
    have l : e ∉ loss (slot false a) false := fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
    have r : g ∉ loss (slot true b) true := fun h => hg (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨S,ne,many,links⟩ := middle N hn bad few a b
    obtain ⟨k,path,bound⟩ := traverse sl alt S ne _ _ links e g l r
    refine ⟨k,path,?_⟩
    rw [Fintype.card_prod,Fintype.card_fin,pow_succ]
    exact calc
      _ ≤ _ := Nat.mul_le_mul_right _ many
      _ = 8*((S.card+1)*Fintype.card A) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 8 bound
      _ = _ := by ring

inductive Reflected (N : ℕ) : ℕ → {A E : Type} → Box A E → Prop
| base : Reflected N 0 seed
| step {d : ℕ} {A E : Type} {R : Box A E} (m : Fin N → Bool)
    (alt : Alternates m) : Reflected N d R → Reflected N (d+1) (extend m R)

-- Build the canonical family with arbitrary alternating marks in each dimension.
theorem build (N : ℕ) (hn : 64 ≤ N) (marks : ℕ → Fin N → Bool)
    (alt : ∀ i, Alternates (marks i)) (d : ℕ) :
    ∃ (A E : Type) (_ : Fintype A) (_ : Fintype E) (_ : Nonempty A) (_ : Nonempty E)
      (R : Box A E), Fintype.card A = N^d ∧ Reflected N d R ∧ Strong R d := by
  induction d with
  | zero => exact ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,seed,
      by simp,.base,seedStrong⟩
  | succ d ih =>
    obtain ⟨A,E,fa,fe,na,ne,R,card,refl,str⟩ := ih
    letI : NeZero N := ⟨by omega⟩
    letI : NeZero (width N) := ⟨by unfold width; omega⟩
    exact ⟨Fin N × A,Fin (width N) × E,inferInstance,inferInstance,inferInstance,inferInstance,
      extend (marks d) R,by simp [card,pow_succ,mul_comm],.step _ (alt d) refl,
      strongExtend str _ hn (alt d)⟩

theorem surviving {R : Box A E} {d : ℕ} (strong : Strong R d)
    (D : Finset A) (budget : 4*32^d*D.card ≤ Fintype.card A) :
    ∃ x y k, Chain R.adj (fun a => a ∉ D) x y k ∧ Fintype.card A ≤ 8^d*k := by
  obtain ⟨bad,b,reach⟩ := strong D budget
  have avail (s) : ∃ x, x ∉ bad s := by
    by_contra! full
    have eq : (bad s).card = Fintype.card E := by rw [eq_univ_of_forall full, card_univ]
    have upper := b s
    rw [eq] at upper
    have h := Nat.mul_le_mul_right (Fintype.card E) budget
    have p := Nat.mul_pos (Fintype.card_pos (α:=A)) (Fintype.card_pos (α:=E))
    linarith
  obtain ⟨x,hx⟩ := avail false
  obtain ⟨y,hy⟩ := avail true
  obtain ⟨k,r,l⟩ := reach x y hx hy
  exact ⟨_,_,k,r,l⟩

#print axioms strongExtend
#print axioms build
#print axioms surviving
end BitScale.Fraction
