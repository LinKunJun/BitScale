import ArraySupport
namespace BitScale.Projected.Array
open Prices
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)
abbrev Code (I D G H : Type) :=
  (I × Channel) ⊕ (I × Priv) ⊕ (I × Signal) ⊕ (D × I × H) ⊕ (D × I × Bool) ⊕
  (D × Role × G × H × H) ⊕ (D × G × Channel) ⊕ (D × G × Bool) ⊕
  (D × I × H) ⊕ (D × I × Bool) ⊕ I ⊕ (D × I × Fin 6) ⊕ ((RowTag D × H) × Bool × G)
def decode : Code I D G H → Used T
  | .inl (i,r) => ⟨.inl (.inl (.inl (.root i r))),trivial⟩
  | .inr (.inl (i,u)) => ⟨.inl (.inl (.inl (.privateV i u))),trivial⟩
  | .inr (.inr (.inl (i,s))) => ⟨.inl (.inl (.inl (.signal i s))),trivial⟩
  | .inr (.inr (.inr (.inl (a,i,h)))) => ⟨.inl (.inl (.inl (.joint a i ((T.coords a).symm (pr T a i,h))))),by change pr T a i = _; simp [pr]⟩
  | .inr (.inr (.inr (.inr (.inl (a,i,b))))) => ⟨.inl (.inl (.inl (.final a i b))),trivial⟩
  | .inr (.inr (.inr (.inr (.inr (.inl z))))) => ⟨.inl (.inl (.inr z)),trivial⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (a,g,r))))))) => ⟨.inl (.inr (.outer a g r)),trivial⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a,g,b)))))))) => ⟨.inl (.inr (.ref a g b)),trivial⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a,i,h))))))))) => ⟨.inl (.inr (.meet a i ((T.coords a).symm (pr T a i,h)))),by change pr T a i = _; simp [pr]⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a,i,b)))))))))) => ⟨.inl (.inr (.last a i b)),trivial⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))) => ⟨.inl (.inr (.sink (.local0 i))),trivial⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a,i,k)))))))))))) => ⟨.inl (.inr (.sink (.link a i k))),trivial⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (z)))))))))))) => ⟨.inr z,trivial⟩
theorem covers : Function.Surjective (decode T) := by
  rintro ⟨(((_|_)|_)|_),h⟩
  · rename_i b; cases b with
    | root i r => exact ⟨.inl (i,r),rfl⟩
    | privateV i u => exact ⟨.inr (.inl (i,u)),rfl⟩
    | signal i s => exact ⟨.inr (.inr (.inl (i,s))),rfl⟩
    | joint a i j =>
      refine ⟨.inr (.inr (.inr (.inl (a,i,(T.coords a j).2)))),Subtype.ext ?_⟩
      change pr T a i = pr T a j at h
      simp [decode,h,show (pr T a j,(T.coords a j).2) = T.coords a j by rfl]
    | final a i b => exact ⟨.inr (.inr (.inr (.inr (.inl (a,i,b))))),rfl⟩
  · rename_i z; exact ⟨.inr (.inr (.inr (.inr (.inr (.inl z))))),rfl⟩
  · rename_i m; cases m with
    | outer a g r => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (a,g,r))))))),rfl⟩
    | ref a g b => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a,g,b)))))))),rfl⟩
    | meet a i j =>
      refine ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a,i,(T.coords a j).2))))))))),Subtype.ext ?_⟩
      change pr T a i = pr T a j at h
      simp [decode,h,show (pr T a j,(T.coords a j).2) = T.coords a j by rfl]
    | last a i b => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a,i,b)))))))))),rfl⟩
    | sink id => cases id with
      | local0 i => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))),rfl⟩
      | link a i k => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a,i,k)))))))))))),rfl⟩
  · rename_i z; exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (z)))))))))))),rfl⟩
theorem codeSize [Fintype I] [Fintype D] [Fintype G] [Fintype H] [Fintype (Used T)]
    (d : ℕ) (dd : Fintype.card D = d+1) (g : Fintype.card G = (Fintype.card H)^d)
    (i : Fintype.card I = (Fintype.card H)^(d+1)) :
    Fintype.card (Used T) ≤ 256*(d+1)*Fintype.card H^((d+1)+1) := by
  apply (Fintype.card_le_of_surjective _ (covers T)).trans
  have r : Fintype.card Role = 15 := by decide
  have c : Fintype.card Channel = 3 := by decide
  have s : Fintype.card Signal = 5 := by decide
  have t : Fintype.card Priv = 4 := by decide
  simp only [Code,RowTag,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,r,c,s,t,dd,g,i,pow_succ]
  generalize h : Fintype.card H = p
  have pp : 0 < p := h ▸ Fintype.card_pos
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pp.ne'
  generalize (q+1)^d = a
  simp only [Nat.succ_eq_add_one] at *
  ring_nf
  omega
#print axioms codeSize
end BitScale.Projected.Array
