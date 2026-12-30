import StripRows
namespace BitScale.Strip
open KleinSwap
variable {q : ℕ}
noncomputable section
abbrev Pt := ℝ × ℝ
def span (q : ℕ) : ℝ := 2*q+1
def wind (q : ℕ) (c : Bool) (p : Pt) : Pt :=
  ((2*p.1-span q)*p.2, (if c then (1:ℝ) else -1) * (span q - |2*p.1-span q|)*p.2)

theorem spanPos (q : ℕ) : 0 < span q := by unfold span;positivity

theorem windContinuous (q : ℕ) (c : Bool) : Continuous (wind q c) := by
  unfold wind
  exact ((continuous_const.mul continuous_fst |>.sub continuous_const).mul continuous_snd).prodMk
    ((continuous_const.mul (continuous_const.sub ((continuous_const.mul continuous_fst).sub
     continuous_const).abs)).mul continuous_snd)

theorem radius (c : Bool) (p : Pt) (hx : 0 ≤ p.1) (hx' : p.1 ≤ span q) (hy : 0 < p.2) :
    |(wind q c p).1| + |(wind q c p).2| = span q * p.2 := by
  have b : |2*p.1-span q| ≤ span q := abs_le.mpr ⟨by linarith,by linarith⟩
  simp only [wind,abs_mul,abs_of_pos hy,abs_of_nonneg (sub_nonneg.mpr b)]
  cases c <;> norm_num <;> ring

theorem windProject {c d : Bool} {p r : Pt}
    (hx : 0 ≤ p.1) (hx' : p.1 ≤ span q) (hy : 0 < p.2)
    (hz : 0 ≤ r.1) (hz' : r.1 ≤ span q) (hw : 0 < r.2)
    (eq : wind q c p = wind q d r) : p = r := by
  have h := radius c p hx hx' hy
  rw [eq, radius d r hz hz' hw] at h
  have ye := (mul_left_cancel₀ (spanPos q).ne' h).symm
  refine Prod.ext ?_ ye
  have t := (Prod.mk.inj eq).1
  rw [←ye] at t
  linarith [mul_right_cancel₀ hy.ne' t]

theorem windSide {c d : Bool} {p : Pt}
    (hx : 0 < p.1) (hx' : p.1 < span q) (hy : 0 < p.2)
    (eq : wind q c p = wind q d p) : c=d := by
  have b : |2*p.1-span q| < span q := abs_lt.mpr ⟨by linarith,by linarith⟩
  have h := (Prod.mk.inj eq).2
  have g := mul_right_cancel₀ (sub_pos.mpr b).ne' (mul_right_cancel₀ hy.ne' h)
  cases c <;> cases d <;> norm_num at *

theorem windSeam (c d : Bool) (p : Pt) (h : p.1 = 0 ∨ p.1 = span q) :
    wind q c p = wind q d p := by
  rcases h with h|h
  · simp [wind,h,abs_of_pos (spanPos q)]
  · simp [wind,h,show 2*span q - span q = span q by ring,abs_of_pos (spanPos q)]

def layout (x : Twin q) := wind q x.2.2 (xy (base x))
def curve (x y : Twin q) (c : Bool) (t : ℝ) :=
  wind q c (draw (base x) (base y) t)

theorem onStrip (x : Twin q) :
    0 ≤ (xy (base x)).1 ∧ (xy (base x)).1 ≤ span q ∧ 0 < (xy (base x)).2 := by
  simp only [xy,span]
  exact ⟨by positivity,by exact_mod_cast base_le x, by positivity⟩

theorem defaultColor (x : Twin q) : mono x.2.2 x := by
  unfold mono paint base
  rcases x with ⟨i,j,b⟩
  by_cases e : i.val = 0
  · have eq : i = ⟨0,by omega⟩ := Fin.ext e
    rw [eq]
    cases b <;> simp
  · have g : i.val ≤ 2*q := by omega
    simp [e,not_lt.mpr g]

theorem colorOK {x : Twin q} {c : Bool} (h : mono c x) :
    wind q c (xy (base x)) = layout x := by
  unfold layout
  by_cases z : (base x).1.val = 0
  · exact windSeam _ _ _ (.inl (by simp [xy,z]))
  by_cases endp : (base x).1.val = 2*q+1
  · exact windSeam _ _ _ (.inr (by simp [xy,endp,span]))
  have g := interiorPaint (base x) (by omega) (by have := base_le x;omega) c
  unfold mono at h
  rw [h] at g
  exact congrArg (fun b => wind q b (xy (base x))) g.symm

theorem layoutInjective : Function.Injective (layout (q:=q)) := by
  intro x y eq
  obtain ⟨a,b,c⟩ := onStrip x
  obtain ⟨d,e,f⟩ := onStrip y
  have be := xyInjective (windProject a b c d e f eq)
  have mx := defaultColor x
  have my := defaultColor y
  unfold mono at mx my
  rw [←be] at my
  have t : paint x.2.2 (base x) = paint y.2.2 (base x) := by
    by_cases z : (base x).1.val = 0 ∨ (base x).1.val=2*q+1
    · exact capPaint _ z _ _
    have lo : 0 < (xy (base x)).1 := by
      simp only [xy]; exact_mod_cast (show 0 < (base x).1.val by omega)
    have hi : (xy (base x)).1 < span q := by
      simp only [xy,span]; exact_mod_cast (show (base x).1.val < 2*q+1 by have := base_le x;omega)
    unfold layout at eq
    rw [← be] at eq
    exact congrArg (fun c => paint c (base x)) (windSide lo hi c eq)
  exact mx.symm.trans (t.trans my)
end
end BitScale.Strip

namespace BitScale.Strip
open KleinSwap
variable {q : ℕ} {x y a b : Twin q}
noncomputable section

def color (e : twinG q x y) : Bool := e.2.choose
theorem curveContinuous (c : Bool) : Continuous (curve x y c) := by
  apply (windContinuous q c).comp (f:=draw (base x) (base y))
  unfold draw
  exact (((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)).prodMk
    (((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const))

theorem curveEnds (e : twinG q x y) :
    curve x y (color e) 0 = layout x ∧ curve x y (color e) 1 = layout y := by
  have g := e.2.choose_spec
  unfold curve
  simp only [draw,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add]
  exact ⟨colorOK g.1,colorOK g.2⟩

theorem inner (e : twinG q x y) (t : ℝ) (tp : 0 < t) (tl : t < 1) :
    0 < (draw (base x) (base y) t).1 ∧
    (draw (base x) (base y) t).1 < span q ∧
    0 < (draw (base x) (base y) t).2 := by
  have z := interior e.1 t tp tl
  have b := (pointDesc e.1 t tp tl).1
  have l : ((base x).1.val:ℝ)+1 ≤ span q := by
    unfold span
    exact_mod_cast (show (base x).1.val+1 ≤ 2*q+1 by have := twinTopo e;have := base_le y;omega)
  exact ⟨z.1,by linarith only [l,b,tl],z.2.2.1⟩

theorem twinNoVertex (e : twinG q x y) (t : ℝ) (tp : 0 < t) (tl : t < 1)
    (v : Twin q) : curve x y (color e) t ≠ layout v := by
  intro hit
  obtain ⟨l,r,k⟩ := inner e t tp tl
  obtain ⟨i,j,h⟩ := onStrip v
  exact noVertex e.1 t tp tl _ (windProject l.le r.le k i j h hit)

theorem twinNoCross (e : twinG q x y) (f : twinG q a b)
    (t u : ℝ) (tp : 0 < t) (tl : t < 1) (up : 0 < u) (ul : u < 1)
    (eq : curve x y (color e) t = curve a b (color f) u) :
    x=a ∧ y=b ∧ t=u := by
  obtain ⟨l,r,k⟩ := inner e t tp tl
  obtain ⟨i,j,h⟩ := inner f u up ul
  have z := windProject l.le r.le k i.le j.le h eq
  obtain ⟨xx,yy,tu⟩ := noCross e.1 f.1 t u tp tl up ul z
  unfold curve at eq
  rw [←z] at eq
  have cl : color e = color f := windSide l r k eq
  have ev : paint (color e) (base x) = x := e.2.choose_spec.1
  have ew : paint (color e) (base y) = y := e.2.choose_spec.2
  rw [cl,xx] at ev
  rw [cl,yy] at ew
  exact ⟨ev.symm.trans f.2.choose_spec.1,ew.symm.trans f.2.choose_spec.2,tu⟩
#print axioms layoutInjective
#print axioms curveContinuous
#print axioms curveEnds
#print axioms twinNoVertex
#print axioms twinNoCross
end
end BitScale.Strip
