import OrderF
namespace BitScale.OrderF
open Minor Rotation
noncomputable section
variable {b p : ℕ} {G : Type} [LinearOrder G]

theorem cutList {α : Type} (f : α → G) (k : G)
    (l : List α) (sorted : l.Pairwise (fun x y => f x ≤ f y)) :
    l = l.filter (fun x => decide (f x < k)) ++
        l.filter (fun x => decide (f x = k)) ++ l.filter (fun x => decide (k < f x)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp sorted
    have before : k ≤ f a → l.filter (fun x => decide (f x < k)) = [] := by
      intro hk
      by_contra ne
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨m,u⟩ := List.mem_filter.mp hi
      exact (not_lt.mpr (hk.trans (h i m))) (of_decide_eq_true u)
    rcases lt_trichotomy (f a) k with g|g|g
    · simp only [List.filter_cons,decide_eq_true g,decide_eq_false g.ne,
        decide_eq_false (not_lt.mpr g.le),Bool.false_eq_true,↓reduceIte,List.cons_append]
      exact congrArg (List.cons a) (ih t)
    · have e := before g.ge
      simp only [List.filter_cons,decide_eq_false (not_lt.mpr g.ge),
        decide_eq_true g,decide_eq_false (not_lt.mpr g.le),Bool.false_eq_true,
        ↓reduceIte,e,List.nil_append,List.cons_append]
      simpa only [e,List.nil_append] using congrArg (List.cons a) (ih t)
    · have e := before g.le
      have none : l.filter (fun x => decide (f x = k)) = [] := by
        by_contra ne
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
        obtain ⟨m,u⟩ := List.mem_filter.mp hi
        exact (lt_of_lt_of_le g (h i m)).ne' (of_decide_eq_true u)
      simp only [List.filter_cons,decide_eq_false (not_lt.mpr g.le),
        decide_eq_true g,decide_eq_false g.ne',Bool.false_eq_true,↓reduceIte,
        e,none,List.nil_append]
      simpa only [e,none,List.nil_append] using congrArg (List.cons a) (ih t)

theorem all_perm (e f : Order b p) : (contents e).Perm (contents f) :=
  (List.perm_ext_iff_of_nodup (contents_nodup _) (contents_nodup _)).mpr
    (by intro a; simp [contents_all])

theorem pickFlag {α : Type} [DecidableEq α] (l : List α) (nd : l.Nodup)
    (r : α → ℕ) (f : α → Bool) (v : Bits)
    (h : ∀ a ∈ l, f a = v (l.idxOf a)) (s : Bool) :
    (l.filter (fun x => decide (f x = s))).map r = pick s (l.map r) v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨m,sub⟩ := List.nodup_cons.mp nd
    have g : f a = v 0 := by simpa using h a (by simp)
    have t (b) (hb : b ∈ l) : f b = shift v (l.idxOf b) := by
      have ne : a ≠ b := fun e => m (e.symm ▸ hb)
      rw [h b (by simp [hb]),List.idxOf_cons_ne _ ne]
      rfl
    simp only [List.filter_cons,List.map_cons,pick,decide_eq_true_eq,g]
    split <;> simp [ih sub (shift v) t]

variable (g : Blocks b p → G) (r : Blocks b p → ℕ) (hr : Function.Injective r)
    (v : G → Bits) (k : G)

theorem movedBlock :
    ((contents (moved g r hr v)).filter (fun x => decide (g x = k))).map r =
      stable ((groupList g r hr k).map r) (v k) := by
  let l := groupList g r hr k
  let f := flag g r hr v
  let ord' := moved g r hr v
  let w := (contents ord').filter (fun x => decide (g x = k))
  let p₀ := fun x => decide (f x = false)
  let p₁ := fun x => decide (f x = true)
  have la (x) (hx : x ∈ l) := (group_mem g r hr k x).mp hx
  have nd : l.Nodup := (contents_nodup _).filter _
  have eq (x) (hx : x ∈ l) : f x = v k (l.idxOf x) := by
    change v (g x) ((groupList g r hr (g x)).idxOf x) = _
    rw [la x hx]
  have sorted (s : Bool) :
      (l.filter (fun x => decide (f x = s))).Pairwise (fun x y => ord' x < ord' y) := by
    have t : l.Pairwise (fun x y => r x < r y) := List.pairwise_map.mp (group_sorted g r hr k)
    apply (t.filter _).imp_of_mem
    intro x y hx hy h
    obtain ⟨mx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨my,ey⟩ := List.mem_filter.mp hy
    exact (moved_lt g r hr v x y).mpr (.inr ⟨(la x mx).trans (la y my).symm,
      .inr ⟨(of_decide_eq_true ex).trans (of_decide_eq_true ey).symm,h⟩⟩)
  have whole : ((l.filter p₀) ++ (l.filter p₁)).Pairwise (fun x y => ord' x < ord' y) := by
    refine List.pairwise_append.mpr ⟨sorted false,sorted true,?_⟩
    intro x hx y hy
    obtain ⟨mx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨my,ey⟩ := List.mem_filter.mp hy
    refine (moved_lt g r hr v x y).mpr (.inr ⟨(la x mx).trans (la y my).symm,.inl ?_⟩)
    change f x < f y
    have a : f x = false := of_decide_eq_true ex
    have b : f y = true := of_decide_eq_true ey
    rw [a,b];decide
  have perm : (l.filter p₀ ++ l.filter p₁).Perm w := by
    have e : p₁ = fun x => !(p₀ x) := by funext x; simp [p₁,p₀]
    rw [e]
    exact (List.filter_append_perm p₀ l).trans ((all_perm (base g r hr) ord').filter _)
  have unique : l.filter p₀ ++ l.filter p₁ = w := perm.eq_of_pairwise
    (fun _ _ _ _ a b => (lt_asymm a b).elim) whole ((contents_sorted ord').filter _)
  change w.map r = stable (l.map r) (v k)
  rw [←unique,List.map_append]
  exact congrArg₂ List.append (pickFlag l nd r f (v k) eq false) (pickFlag l nd r f (v k) eq true)

end
end BitScale.OrderF
namespace BitScale.OrderF
open Minor Rotation
noncomputable section
variable {b p : ℕ} {G : Type} [LinearOrder G]
theorem rankLists (perm : Children b p) (g : Blocks b p → G) (v : G → Bits) (k : G) :
    let r := rank perm
    let hr := rank_inj perm
    let l := groupList g r hr k
    ∃ u u' w w' : List ℕ,
      ranks (parent perm (base g r hr)) = u ++ l.map r ++ w ∧
      ranks (parent perm (moved g r hr v)) = u' ++ stable (l.map r) (v k) ++ w' ∧
      (∀ d, count d u = count d u') ∧ (l.map r).Pairwise (· < ·) := by
  let r := rank perm
  let hr := rank_inj perm
  let old := base g r hr
  let new := moved g r hr v
  let pre := fun x => decide (g x < k)
  let post := fun x => decide (k < g x)
  have a : (contents old).Pairwise (fun x y => g x ≤ g y) := by
    apply (contents_sorted old).imp
    intro x y h
    rcases (base_lt g r hr x y).mp h with h|h
    · exact h.le
    · exact h.1.le
  have b : (contents new).Pairwise (fun x y => g x ≤ g y) := by
    apply (contents_sorted new).imp
    intro x y h
    rcases (moved_lt g r hr v x y).mp h with h|h
    · exact h.le
    · exact h.1.le
  refine ⟨((contents old).filter pre).map r,((contents new).filter pre).map r,
    ((contents old).filter post).map r,((contents new).filter post).map r,
    ?_,?_,fun d => List.Perm.countP_eq _ (((all_perm old new).filter pre).map r),
    group_sorted g r hr k⟩
  · apply (ranks_eq perm old).trans
    have h := congrArg (List.map r) (cutList g k (contents old) a)
    simp only [List.map_append] at h
    exact h
  · exact (ranks_eq perm new).trans (by
      have h := congrArg (List.map r) (cutList g k (contents new) b)
      simp only [List.map_append] at h
      rw [←movedBlock g r hr v k]
      exact h)
#print axioms rankLists
end
end BitScale.OrderF
