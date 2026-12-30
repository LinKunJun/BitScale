import WidthLP
namespace BitScale.Width
open KleinSwap Finset Matrix
variable {m n : ℕ}

def inc (p : List (Fin m)) (j : Fin m) : ℤ := (p.count j:ℤ)
def dot (x a : Row m) := ∑ j, x j * a j

theorem incReal (p : List (Fin m)) (x : Point m) :
    eval x (inc p) = (p.map x).sum := by
  induction p with
  | nil => simp [inc,eval]
  | cons i p ih =>
    unfold eval inc at *
    simp only [List.count_cons,Nat.cast_add,Int.cast_add,mul_add,sum_add_distrib,ih,
      List.map_cons,List.sum_cons]
    simp [apply_ite,mul_ite,add_comm]

theorem incInt (p : List (Fin m)) (x : Row m) :
    dot x (inc p) = (p.map x).sum := by
  induction p with
  | nil => simp [inc,dot]
  | cons i p ih =>
    unfold dot inc at *
    simp only [List.count_cons,Nat.cast_add,mul_add,sum_add_distrib,ih,List.map_cons,List.sum_cons]
    simp [apply_ite,mul_ite,add_comm]

abbrev Arcs (n : ℕ) := Edge (Fin n)
abbrev Paths (n : ℕ) := Fin n → Fin n → Route (Fin n)
abbrev Idx (n m : ℕ) := Fin m ⊕ (Fin n × Fin n × Fin n)
def recovery (e : Arcs n → Fin m) (P : Paths n) : Idx n m → Row m
| .inl j => unitRow j
| .inr (s,u,v) => fun i => inc ((P s u).map e) i - inc ((P s v).map e) i + unitRow (e (u,v)) i

def signedRow {ι : Type} (R : ι → Row m) (i : ι × Bool) : Row m :=
  if i.2 then R i.1 else -R i.1

theorem recoverReal (e : Arcs n → Fin m) (P : Paths n) (x : Point m) (s u v : Fin n) :
    eval x (recovery e P (.inr (s,u,v))) =
      cost (x ∘ e) (P s u) - cost (x ∘ e) (P s v) + (x ∘ e) (u,v) := by
  have z (p : Route (Fin n)) : ∑ i, x i * ((inc (p.map e) i):ℝ) = cost (x ∘ e) p := by
    simpa only [eval,cost,List.map_map] using incReal (p.map e) x
  simp only [eval,recovery,Int.cast_add,Int.cast_sub,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,z]
  simp [unitRow,apply_ite,mul_ite]

theorem recoverInt (e : Arcs n → Fin m) (P : Paths n) (x : Row m) (s u v : Fin n) :
    dot x (recovery e P (.inr (s,u,v))) =
      cost (x ∘ e) (P s u) - cost (x ∘ e) (P s v) + (x ∘ e) (u,v) := by
  have z (p : Route (Fin n)) : ∑ i, x i * (inc (p.map e) i) = cost (x ∘ e) p := by
    simpa only [dot,cost,List.map_map] using incInt (p.map e) x
  simp only [dot,recovery,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,z]
  simp [unitRow,mul_ite]

variable {G : Fin n → Fin n → Prop}
def Reach (G : Fin n → Fin n → Prop) (s u : Fin n) := ∃ p, Walk G s u p

theorem optimalViaTable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {w : Edge (Fin n) → R} {P : Paths n}
    (s : Fin n) (start : P s s = []) (valid : ∀ u, Reach G s u → Walk G s u (P s u))
    (adm : ∀ u v, Reach G s u → G u v →
      0 ≤ cost w (P s u) - cost w (P s v) + w (u,v))
    {t p} (hp : Walk G s t p) :
    Optimal G w s t p ↔ cost w p = cost w (P s t) := by
  have le (v u : Fin n) (q) (h : Walk G u v q) (hu : Reach G s u) :
      cost w (P s v) ≤ cost w (P s u) + cost w q := by
    induction h with
    | nil => simp [cost]
    | @step a b t p g _ ih =>
      obtain ⟨r,hr⟩ := hu
      have f := ih ⟨_,hr.join (.step g (.nil b))⟩
      have q : cost w ((a,b)::p) = w (a,b)+cost w p := by simp [cost]
      linarith only [adm a b ⟨_,hr⟩ g,f,q]
  have base (q) (h : Walk G s t q) : cost w (P s t) ≤ cost w q := by
    simpa [start,cost] using le _ _ q h ⟨[],.nil _⟩
  exact ⟨fun h => le_antisymm (h.2 _ (valid t ⟨_,hp⟩)) (base p hp),
    fun e => ⟨hp,fun q h => e.le.trans (base q h)⟩⟩

theorem weightedProfile (e : Arcs n → Fin m) (P : Paths n) (x : Point m)
    (pos : ∀ i, 0 < x i) (init : ∀ s, P s s = [])
    (table : ∀ s u, Reach G s u → Optimal G (x ∘ e) s u (P s u))
    (B : ℤ) (bd : MinorBound (signedRow (recovery e P)) B) :
    ∃ z : Row m, (∀ i, 1 ≤ z i ∧ z i ≤ B) ∧
      ∀ s t p, Optimal G (x ∘ e) s t p ↔ Optimal G (z ∘ e) s t p := by
  obtain ⟨z,size,keep⟩ := signRecovery (recovery e P) x bd
  have good (i : Fin m) : 1 ≤ z i ∧ z i ≤ B := by
    have h := keep (.inl i)
    simp [eval,recovery,unitRow,mul_ite,apply_ite] at h
    have a := (h.1.mp (pos i).le)
    have b := mt h.2.mpr (pos i).ne'
    exact ⟨by omega,(abs_le.mp (size i)).2⟩
  refine ⟨z,good,fun s t p => ?_⟩
  let w := x ∘ e
  let W := z ∘ e
  let d := fun u => cost w (P s u)
  let D := fun u => cost W (P s u)
  have step (u v) (hu : Reach G s u) (g : G u v) :
      0 ≤ d u - d v + w (u,v) ∧ 0 ≤ D u - D v + W (u,v) ∧
      (d u - d v + w (u,v) = 0 ↔ D u - D v + W (u,v) = 0) := by
    have path := (table s u hu).1.join (.step g (.nil v))
    have win := (table s v ⟨_,path⟩).2 _ path
    rw [cost_join] at win
    have eq : cost (x ∘ e) [(u,v)] = w (u,v) := by simp [w,cost]
    have le : 0 ≤ d u - d v + w (u,v) := by
      change cost w (P s v) ≤ d u + cost (x ∘ e) [(u,v)] at win
      unfold d
      linarith only [win,eq]
    have k := keep (.inr (s,u,v))
    change (0 ≤ eval x _ ↔ 0 ≤ dot z _) ∧ (eval x _ = 0 ↔ dot z _ = 0) at k
    rw [recoverReal,recoverInt] at k
    exact ⟨le,k.1.mp le,k.2⟩
  have process {u v q} (h : Walk G u v q) (hu : Reach G s u) :
      0 ≤ d u - d v + cost w q ∧ 0 ≤ D u - D v + cost W q ∧
      (d u - d v + cost w q = 0 ↔ D u - D v + cost W q = 0) := by
    induction h with
    | nil => simp [cost]
    | @step a b v q g _ ih =>
      obtain ⟨r,hr⟩ := hu
      obtain ⟨p₁,p₂,p₃⟩ := step a b ⟨_,hr⟩ g
      obtain ⟨q₁,q₂,q₃⟩ := ih ⟨_,hr.join (.step g (.nil b))⟩
      have f : cost w ((a,b)::q) = w (a,b)+cost w q := by simp [cost]
      have l : cost W ((a,b)::q) = W (a,b)+cost W q := by simp [cost]
      rw [f,l]
      refine ⟨by linarith,by omega,?_⟩
      constructor
      · intro zero
        have i := p₃.mp (by linarith)
        have j := q₃.mp (by linarith)
        omega
      · intro zero
        have i := p₃.mpr (by omega)
        have j := q₃.mpr (by omega)
        linarith
  by_cases hp : Walk G s t p
  · have valid := fun u hu => (table s u hu).1
    rw [optimalViaTable s (init s) valid (fun u v h g => (step u v h g).1) hp,
        optimalViaTable s (init s) valid (fun u v h g => (step u v h g).2.1) hp]
    have h := (process hp ⟨[],.nil _⟩).2.2
    have a : d s = 0 := by simp [d,init,cost]
    have b : D s = 0 := by simp [D,init,cost]
    rw [a,b] at h
    change cost w p = d t ↔ cost W p = D t
    constructor
    · intro j; have := h.mp (by linarith); omega
    · intro j; have := h.mpr (by omega); linarith
  · simp [Optimal,hp]
#print axioms weightedProfile
end BitScale.Width
