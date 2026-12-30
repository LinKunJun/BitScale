import SamplingAssemble
namespace BitScale.Sampling
open KleinSwap Projected Finset
set_option synthInstance.maxSize 2048
variable {A B C D X V : Type} [AddCommGroup X] {Y : X → Prop} {k S : ℕ}
variable (T : Packet A D B C X V Y)
variable [Fintype X] [Fintype {y // Y y}] [Fintype A] [Fintype D] [Fintype B] [Fintype C]

theorem priceCap : ∃ M : ℤ, 0 ≤ M ∧ ∀ u i x y, cost T.w (leg T u i x y).path ≤ M := by
  classical
  let f := fun z : Setting A D B C × X × {y // Y y} =>
     cost T.w (T.part z.1 z.2.1 z.2.2)
  let s := insert 0 (univ.image f)
  have h : (0:ℤ) ∈ s := mem_insert_self _ _
  refine ⟨s.max' ⟨0,h⟩,le_max' _ _ h,fun u i x y => ?_⟩
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem f
    (mem_univ (role u,point u i x y,stride u y))))

variable [NeZero S]
theorem makeTrips (rig : Rigid Y (2*(k+1))) (hk : 0 < k)
    (σ : Line (k+1) S → Fin (k+1) → Page A D B C X Y) :
    ∃ (G : Host (k+1) S V → Host (k+1) S V → Prop)
      (W : Edge (Host (k+1) S V) → ℤ) (q : Trip k S Y → Request (Host (k+1) S V)),
      (∀ a b, G a b → 0 < W (a,b)) ∧
      (∀ i j u v, T.G u v → G (put i j u) (put i j v)) ∧
      (∀ z, Wins G W (q z)) ∧ Function.Injective (fun z => ((q z).s,(q z).t)) ∧
      (∀ z, (q z).s ≠ (q z).t) ∧
      ∀ (z : Trip k S Y) (i : Fin (k+1)), LocalCopy T.G G (put i (height i z.1))
        (leg T (σ z.1 i) i.val z.2.1 z.2.2) (q z) := by
  classical
  letI : NeZero ((k+1)*S) := ⟨(Nat.mul_pos (Nat.succ_pos _) (NeZero.pos S)).ne'⟩
  let idx := Function.invFun (locate (R:=k+1) (S:=S))
  let f := fun a l i => σ (idx (a,l,i)).1 (idx (a,l,i)).2
  have atLine (l : Line (k+1) S) (i : Fin (k+1)) :
      f (intercept l) (slope l) i.val = σ l i := by
    have eq : idx (intercept l,slope l,i.val) = (l,i) :=
      Function.leftInverse_invFun locInj (l,i)
    unfold f;rw [eq]
  let F := layout T f
  obtain ⟨M,pm,cap⟩ := priceCap T
  choose P hp using (fun z : Trip k S Y => onLine T f rig M pm cap z)
  let R := fun z => (⟨origin T f z,dest T f z,P z⟩ : Request (Site V))
  let dn := shrink (V:=V) (R:=k+1) (S:=S)
  have fix (z) : InBox inc dn (R z) := (hp z).2.1
  refine ⟨induced inc F.graph,restrict inc (F.price M (k+1)),fun z => mapReq dn (R z),
    fun x y h => layoutPositive T f M pm (R:=k+1) _ _ h,
    fun i j u v e => .flat _ _ _ _ e,
    fun z => downWinner (hp z).1 (fix z),
    downInjective fix (tripInj T f rig hk),?_,?_⟩
  · intro z eq
    have e := congrArg inc eq
    change inc (dn (R z).s) = inc (dn (R z).t) at e
    rw [(fix z).1,(fix z).2.1] at e
    have l : 0 = k := congrArg Prod.fst e
    omega
  · intro z i
    have copy := downCopy ((hp z).2.2 i) (fix z)
    unfold dn at copy
    rw [putEq,atLine] at copy
    exact copy
#print axioms makeTrips
end BitScale.Sampling
