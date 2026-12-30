import GateDefs
namespace BitScale.Width
open Finset KleinSwap
variable {V : Type} [DecidableEq V] {G : V → V → Prop} {x y : V}
  {gates U B : Finset V} {p : Route V} {s : ℕ} {D : Finset (V × V)}

omit [DecidableEq V] in
theorem walkCut (h : Walk G x y p) (mem : x ∈ U)
    (adj : ∀ a ∈ U, ∀ b, G a b ∨ G b a → b ∈ U ∨ b ∈ B) :
    (∀ a ∈ p.map Prod.fst, a ∈ U) ∧ y ∈ U ∨
    ∃ z ∈ B, ∃ l r, Walk G x z l ∧ Walk G z y r ∧ p = l ++ r ∧
      ∀ a ∈ l.map Prod.fst, a ∈ U := by
  induction h with
  | nil => exact .inl ⟨by simp,mem⟩
  | @step x u y p xu h ih =>
    rcases adj x mem u (.inl xu) with inside|bd
    · rcases ih inside with ⟨hh,my⟩|⟨z,mz,l,r,hl,hr,eq,sub⟩
      · exact .inl ⟨by simp only [List.map_cons,List.forall_mem_cons];exact ⟨mem,hh⟩,my⟩
      · exact .inr ⟨z,mz,_,_,.step xu hl,hr,by rw [eq];rfl,by simp only [List.map_cons,List.forall_mem_cons];exact ⟨mem,sub⟩⟩
    · exact .inr ⟨u,bd,_,_,.step xu (.nil _),h,rfl,by simp [mem]⟩

omit [DecidableEq V] in
theorem portionBound {p : Route V} (nd : (p.map Prod.fst).Nodup)
    (sub : ∀ a ∈ p.map Prod.fst, a ∈ U) (size : U.card < s) : p.length + 1 ≤ s := by
  have le := nd.length_le_of_subset (l₂:=U.toList)
    (fun _ h => mem_toList.mpr (sub _ h))
  rw [List.length_map,length_toList] at le
  omega

theorem nextGate (C : GateCover G s gates D) (hx : x ∈ gates)
    (h : Walk G x y p) (nd : (p.map Prod.fst).Nodup) :
    p.length ≤ s ∨
      ∃ z ∈ gates, ∃ l r, Walk G x z l ∧ Walk G z y r ∧ p = l ++ r ∧
        (x,z) ∈ D ∧ r.length < p.length := by
  cases h with
  | nil => exact .inl (Nat.zero_le _)
  | @step _ u _ q xu hq =>
    by_cases hu : u ∈ gates
    · exact .inr ⟨u,hu,_,_,.step xu (.nil _),hq,rfl,C.direct _ _ xu hx hu,by simp⟩
    obtain ⟨U,B,mu,sz,ng,gate,edges,dict⟩ := C.localize u hu
    have xb := (edges u mu x (.inr xu)).resolve_left (fun m => ng x m hx)
    have ndq := (List.nodup_cons.mp nd).2
    rcases walkCut hq mu edges with ⟨all,_⟩|⟨z,mz,l,r,hl,hr,e,_⟩
    · exact .inl (portionBound ndq all sz)
    · exact .inr ⟨z,gate mz,_,_,.step xu hl,hr,by rw [e];rfl,dict _ xb _ mz,by simp [e]⟩

variable {P : V → V → Route V}

def IsSection (G : V → V → Prop) (P : V → V → Route V) (x y : V) (p : Route V) :=
  ∀ u v a b c, Walk G x u a → Walk G u v b → Walk G v y c →
    p = a ++ b ++ c → P u v = b

omit [DecidableEq V] in
theorem sectionTail {z : V} {l r : Route V} (hl : Walk G x z l)
    (h : IsSection G P x y (l ++ r)) : IsSection G P z y r := by
  intro u v a b c ha hb hc eq
  exact h _ _ _ _ _ (hl.join ha) hb hc (by simp only [eq,List.append_assoc])

theorem fromGate (C : GateCover G s gates D) (hx : x ∈ gates)
    (h : Walk G x y p) (nd : (p.map Prod.fst).Nodup) (sec : IsSection G P x y p) :
    ∃ (l : List (V × V)) (b : Route V), (∀ z ∈ l, z ∈ D) ∧
      p = l.flatMap (fun z => P z.1 z.2) ++ b ∧ b.length ≤ s := by
  have aux (k : ℕ) (x : V) (p : Route V) (xg : x ∈ gates)
      (walk : Walk G x y p) (simple : (p.map Prod.fst).Nodup)
      (can : IsSection G P x y p) (limit : p.length ≤ k) :
      ∃ (l : List (V × V)) (b : Route V), (∀ z ∈ l, z ∈ D) ∧
        p = l.flatMap (fun z => P z.1 z.2) ++ b ∧ b.length ≤ s := by
    induction k generalizing x p with
    | zero => exact ⟨[],p,by simp,rfl,by omega⟩
    | succ k ih =>
      rcases nextGate C xg walk simple with len|⟨z,zg,l,r,hl,hr,eq,mem,short⟩
      · exact ⟨[],p,by simp,rfl,len⟩
      subst p
      have pick := can _ _ _ _ _ (.nil x) hl hr rfl
      rw [List.map_append] at simple
      obtain ⟨list,b,entries,rep,last⟩ := ih z r zg hr simple.of_append_right (sectionTail hl can) (by omega)
      refine ⟨(x,z)::list,b,?_,?_,last⟩
      · simp only [List.forall_mem_cons];exact ⟨mem,entries⟩
      · simp only [pick,rep,List.flatMap_cons,List.append_assoc]
  exact aux p.length x p hx h nd sec le_rfl

theorem gatePath (C : GateCover G s gates D)
    (h : Walk G x y p) (nd : (p.map Prod.fst).Nodup) (sec : IsSection G P x y p) :
    ∃ (l : List (V × V)) (a b : Route V), (∀ z ∈ l, z ∈ D) ∧
      p = a ++ l.flatMap (fun z => P z.1 z.2) ++ b ∧ a.length+b.length ≤ 2*s := by
  by_cases hx : x ∈ gates
  · obtain ⟨l,b,mem,eq,sz⟩ := fromGate C hx h nd sec
    exact ⟨l,[],b,mem,eq,by simp; omega⟩
  obtain ⟨U,B,mx,sz,_,gate,adj,_⟩ := C.localize x hx
  rcases walkCut h mx adj with ⟨all,_⟩|⟨z,mz,a,r,ha,hr,eq,all⟩
  · have e := portionBound nd all sz
    exact ⟨[],[],p,by simp,rfl,by simp;omega⟩
  subst p
  rw [List.map_append] at nd
  have aLen := portionBound nd.of_append_left all sz
  obtain ⟨l,b,mem,rep,last⟩ := fromGate C (gate mz) hr nd.of_append_right (sectionTail ha sec)
  exact ⟨l,a,b,mem,by simp [rep],by omega⟩

theorem gatePaths {n s : ℕ} {G : Fin n → Fin n → Prop} {gates : Finset (Fin n)} {D : Finset (Arcs n)}
    (h : GateCover G s gates D) (_hs : 0 < s) (P : Paths n)
    (cons : ∀ x y u v a b c, Walk G x u a → Walk G u v b → Walk G v y c → P x y = a ++ b ++ c → P u v = b)
    {x y : Fin n} (hxy : Walk G x y (P x y)) (nd : (BitScale.vertices y (P x y)).Nodup) :
    ∃ (l : List (Arcs n)) (a b : Route (Fin n)), (∀ z ∈ l, z ∈ D) ∧
      P x y = a ++ l.flatMap (fun z => P z.1 z.2) ++ b ∧ a.length + b.length ≤ 2*s :=
  gatePath h hxy nd.of_append_left (cons x y)
#print axioms gatePaths
end BitScale.Width
