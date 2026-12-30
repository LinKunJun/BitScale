import NearPotential
namespace BitScale.Digits
open Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}
set_option maxHeartbeats 2000000
theorem personal (i : Idx b) (r : Fin 3) (a : Fin 4) (h : a=3 → r≠0) (q : Mode b)
    (g : q.2 = ir r) : Exact q (.inner i r) (.priv i a) := by
  have z := rowBounds i
  refine ⟨⟨?_,?_⟩,?_⟩
  · rcases rFour a with rfl|rfl|rfl|rfl <;> simp [charge,localPrice] <;> (try split_ifs) <;> omega
  · rintro u _ ⟨c,t⟩
    change u.2 = ir r at c
    refine ⟨⟨t,fun e => ?_⟩,?_⟩
    · rw [c];intro t;apply h e;exact Fin.ext (congrArg (fun z : Fin 6 => z.val) t)
    · simp [phi,raw,c,charge]
  · simp [phi,raw,g,charge]

theorem outside (i : Idx b) (r : Fin 3) (a : Fin 4) (h : a≠3) :
    Exact (outsideM (er r)) (.outer r) (.priv i a) := by
  have z := rowBounds i
  refine ⟨⟨?_,?_⟩,?_⟩
  · rcases rFour a with rfl|rfl|rfl|rfl <;> simp [charge,localPrice] <;> (try split_ifs) <;> omega
  · intro q _ t
    change q = outsideM (er r) at t
    subst q;simp [usable,outsideM,h,phi,raw,charge]
  · simp [phi,raw,charge,outsideM]

theorem reference (r : Fin 3) (s : Fin 2) (h : s=0 → r≠0) :
    Exact (outsideM (er r)) (.outer r) (.ref s : Point b) := by
  have z := rowBounds (⟨0,kp b⟩ : Idx b)
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [charge];split <;> omega
  · intro q _ t
    change q = outsideM (er r) at t
    subst q
    rcases rThree r with rfl|rfl|rfl <;> simp [usable,outsideM,er,phi,raw,charge] <;> simp_all
  · simp [phi,raw,charge]

theorem signal (i j : Idx b) (r : Fin 3) (u : Fin 5) :
    Exact (insideM i r) (.inner i r) (.sig (phys i j) u) := by
  have z := levelsNear i (phys i j)
  have p : 0 < charge (.inner i r) (.sig (phys i j) u) := by
    rcases rFive u with rfl|rfl|rfl|rfl|rfl <;> simp [charge,colPrice] <;> (try split_ifs) <;> omega
  refine ⟨⟨p,?_⟩,by simp [insideM,phi,raw,charge]⟩
  rintro ⟨k,s⟩ _ ⟨e,h⟩
  change s = ir r at e
  change k = none ∨ k = some i at h
  subst s
  rcases h with rfl|rfl
  · exact ⟨by simp [usable],by simpa [phi,raw] using p.le⟩
  · exact ⟨by simp [usable],by simp [phi,raw,charge]⟩

theorem cycleA (i : Idx b) : Exact (outsideM 0) (.priv i 0) (.priv i 1) := by
  refine ⟨⟨by change (0:ℤ) < 1;norm_num,?_⟩,by simp [outsideM,phi,raw,localPrice,charge]⟩
  intro q _ h
  have z := rowBounds i
  refine ⟨⟨h.1,by simp⟩,?_⟩
  simp [phi,raw,charge,localPrice];split_ifs <;> omega

theorem cycleC (i : Idx b) : Exact (outsideM 2) (.priv i 1) (.priv i 0) := by
  have z := rowBounds i
  refine ⟨⟨by simp [charge];omega,?_⟩,by simp [outsideM,phi,raw,localPrice,charge]⟩
  intro q _ h
  refine ⟨⟨h.1,by simp⟩,?_⟩
  simp [phi,raw,charge,localPrice];split_ifs <;> omega

theorem detourIn (i j : Idx b) : Exact (insideM i 1) (.priv i 3) (.sig (phys i j) 4) := by
  have z := levelsNear i (phys i j)
  have p : 0 < charge (.priv i 3) (.sig (phys i j) 4) := by simp [charge];omega
  refine ⟨⟨p,?_⟩,by norm_num [insideM,ir,phi,raw,localPrice,colPrice,charge];omega⟩
  rintro ⟨k,r⟩ _ ⟨e,h⟩
  have ne : r ≠ 0 := h rfl
  change k = none ∨ k = some i at e
  rcases e with rfl|rfl
  · exact ⟨by simp [usable],by simp [phi,raw,localPrice,charge];omega⟩
  · exact ⟨by simp [usable],by simp [phi,raw,localPrice,charge,colPrice,ne];omega⟩

theorem detourOut (i : Idx b) : Exact (outsideM 4) (.ref 0) (.priv i 2) := by
  have z := rowBounds i
  refine ⟨⟨by simp [charge];omega,?_⟩,by norm_num [outsideM,phi,raw,localPrice,charge];omega⟩
  rintro q _ ⟨a,g,t⟩
  have h : q.2=4 ∨ q.2=5 := by have := t rfl;omega
  refine ⟨⟨.inl a,by simp⟩,?_⟩
  rcases h with e|e <;> simp [phi,raw,charge,localPrice,e] <;> omega
#print axioms detourOut
end BitScale.Digits
