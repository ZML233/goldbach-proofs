import Conjectures.Erdos.P114.M2811
import Conjectures.Erdos.P114.M2820
open Set Complex Polynomial
open EHP.Certificates.IntervalOverlap
namespace EHP.Certificates.CubicHeightColumn
def cubeUpper (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : ℤ :=
  3*(c.den:ℤ)^2*t.square.hi - (H:ℤ)^2*(c.y.mul c.j).lo
def centerSpan (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : IntSpan :=
  (IntSpan.scale (H^2) (t.mul (c.y.mul c.s))).add
    (IntSpan.scale (2*c.den) ((t.mul t.square).mul c.x))
def cubeRadius (D : ℕ) (a : ℤ) : ℕ :=
  Nat.sqrt (4*a.toNat^3/(27*D^2))+1
def parameterWindow (c : CubicHeightColumn) (H : ℕ) (t : IntSpan) : Option IntSpan :=
  let a := c.cubeUpper H t
  let s := c.centerSpan H t
  let R : ℤ := cubeRadius c.den a
  if a < 0 then none else some ⟨-s.hi-R, -s.lo+R⟩
private theorem cubeRadius_bound (D : ℕ) (hd : 0<D) (a : ℤ) (ha : 0≤a) :
    4*(a:ℝ)^3 ≤ (27*(D:ℝ)^2)*(cubeRadius D a:ℝ)^2 := by
  have den : 0<27*D^2 := by positivity
  have bound : 4*a.toNat^3 < (cubeRadius D a)^2*(27*D^2) :=
    (Nat.div_lt_iff_lt_mul den).mp (Nat.lt_succ_sqrt' _)
  have realbound : (4:ℝ)*(a.toNat:ℝ)^3 ≤ (cubeRadius D a:ℝ)^2*(27*(D:ℝ)^2) := by
    exact_mod_cast bound.le
  have cast : (a.toNat:ℝ)=(a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
  simpa only [cast,mul_comm ((cubeRadius D a:ℝ)^2)] using realbound
theorem column_bounds (c : CubicHeightColumn) (H : ℕ) (t : IntSpan)
    (E J : ℂ) (r h : ℝ) (enc : CubicHeightEnclosure c E J r)
    (height : t.Contains ((H:ℝ)*h)) :
    3*(c.den:ℝ)^2*H^2*(h^2-E.im*J.im/3) ≤ (c.cubeUpper H t:ℝ) ∧
    (c.centerSpan H t).Contains
      ((c.den:ℝ)^2*H^3*(h*E.im*(E*star J).im+2*h^3*E.re)) := by
  have t₂ := IntSpan.square_mem height
  have prod := IntSpan.mul_mem enc.y enc.j
  constructor
  · have a := mul_le_mul_of_nonneg_left t₂.2 (show 0≤3*(c.den:ℝ)^2 by positivity)
    have b := mul_le_mul_of_nonneg_left prod.1 (show 0≤(H:ℝ)^2 by positivity)
    unfold cubeUpper
    push_cast
    linarith only [a,b]
  · have main := IntSpan.add_mem
      (IntSpan.scale_mem (H^2) (IntSpan.mul_mem height (IntSpan.mul_mem enc.y enc.s)))
      (IntSpan.scale_mem (2*c.den) (IntSpan.mul_mem (IntSpan.mul_mem height t₂) enc.x))
    unfold centerSpan
    convert main using 1; push_cast; ring
theorem parameterWindow_necessary (c : CubicHeightColumn) (hD : 0<c.den)
    (H : ℕ) (t : IntSpan) (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p) (θ h : ℝ) (E J : ℂ) (r : ℝ)
    (hE : ‖E‖=1) (coord : cubicLineTest p 1 θ h = cubicSliceTest E J r h)
    (enc : CubicHeightEnclosure c E J r) (height : t.Contains ((H:ℝ)*h))
    (keep : missingSlicePair p θ h ≠ 1) :
    (c.parameterWindow H t).any (active ((c.den:ℝ)^2*H^3*(E.im^2*r))) = true := by
  let T := (c.den:ℝ)^2*H^3*(E.im^2*r)
  let C := (c.den:ℝ)^2*H^3*(h*E.im*(E*star J).im+2*h^3*E.re)
  let U := 3*(c.den:ℝ)^2*H^2*(h^2-E.im*J.im/3)
  let A := c.cubeUpper H t
  let S := c.centerSpan H t
  let R := cubeRadius c.den A
  obtain ⟨upper,center⟩ := column_bounds c H t E J r h enc height
  have hfactor : 0 < 27*(c.den:ℝ)^2 := by positivity
  have raw := projected_bound_of_no_missing_pair p hp hn hc θ h E J r hE coord keep
  have inequality : 27*(c.den:ℝ)^2*(T+C)^2 ≤ 4*U^3 := by
    have hmul := mul_le_mul_of_nonneg_left raw (show 0≤27*(c.den:ℝ)^6*H^6 by positivity)
    dsimp only [T,C,U]
    convert hmul using 1 <;> ring
  have hU : 0 ≤ U := by
    by_contra! neg
    have neg₃ := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero neg.ne) neg
    nlinarith only [neg₃, inequality, mul_nonneg hfactor.le (sq_nonneg (T+C))]
  have hA : 0≤A := by exact_mod_cast (hU.trans upper : 0≤(A:ℝ))
  have cube := pow_le_pow_left₀ hU upper 3
  have hsq : (T+C)^2 ≤ (R:ℝ)^2 := by
    apply (mul_le_mul_iff_right₀ hfactor).mp
    exact inequality.trans ((mul_le_mul_of_nonneg_left cube (by norm_num)).trans
      (cubeRadius_bound c.den hD A hA))
  have radius : |T+C| ≤ (R:ℝ) :=
    (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (Nat.cast_nonneg R))
  have shiftLo : (S.lo:ℝ) ≤ C := center.1
  have shiftHi : C ≤ (S.hi:ℝ) := center.2
  change (if A < 0 then none else some (⟨-S.hi-(R:ℤ),-S.lo+(R:ℤ)⟩:IntSpan)).any (active T) = true
  rw [ite_eq_right (not_lt.mpr hA)]
  apply (active_iff ..).mpr
  unfold IntSpan.Contains
  push_cast
  obtain ⟨l,u⟩ := abs_le.mp radius
  constructor <;> linarith only [l,u,shiftLo,shiftHi]
def gridHeight (j : ℕ) : IntSpan := ⟨j,(j:ℤ)+1⟩
def windowRow (c : CubicHeightColumn) (H cap : ℕ) : List IntSpan :=
  signedWindows (fun j => c.parameterWindow H (gridHeight j))
    (fun j => c.parameterWindow H (gridHeight j).neg) cap
theorem lineDeficit_of_window_rows (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p) (N H cap : ℕ)
    (hN : 0<N) (hH : 0<H) (c : ℕ → CubicHeightColumn) (k mass : ℕ → ℕ)
    (checks : ∀ i<N, check (k i) (windowRow (c i) H cap) = true)
    (units : ∀ i<N, mass i + k i ≤ 2*cap)
    (geometry : ∀ i<N, ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/N)) (((i+1:ℕ):ℝ)*(Real.pi/N)),
      0 < (c i).den ∧ ∃ E J : ℂ, ∃ r : ℝ, ‖E‖=1 ∧ CubicHeightEnclosure (c i) E J r ∧
        ∀ h : ℝ, cubicLineTest p 1 θ h = cubicSliceTest E J r h) :
    (Real.pi/N) * ((1/(H:ℝ)) * ((∑ i ∈ Finset.range N, mass i : ℕ) : ℝ)) ≤
      lineDeficit p := by
  apply lineDeficit_ge_common_parameter_grid p hp (by omega) hc N cap hN (1/H)
    (by positivity) mass
  intro i hi θ hθ
  obtain ⟨den,E,J,r,normE,enc,coord⟩ := geometry i hi θ hθ
  refine ⟨fun j => (c i).parameterWindow H (gridHeight j),
    fun j => (c i).parameterWindow H (gridHeight j).neg,
    ((c i).den:ℝ)^2*H^3*(E.im^2*r), k i, checks i hi, units i hi, ?_⟩
  intro j hj h hh
  have pos : (0:ℝ)<H := by exact_mod_cast hH
  have grid (x : ℕ) : (H:ℝ)*((x:ℝ)*(1/H))=(x:ℝ) := by field_simp
  have lower := mul_le_mul_of_nonneg_left hh.1.le pos.le
  have upper := mul_le_mul_of_nonneg_left hh.2.le pos.le
  rw [grid] at lower upper
  have height : (gridHeight j).Contains ((H:ℝ)*h) := by
    simpa only [gridHeight,IntSpan.Contains,Int.cast_natCast,Int.cast_add,Int.cast_one,
      Nat.cast_add,Nat.cast_one] using And.intro lower upper
  have negHeight : (gridHeight j).neg.Contains ((H:ℝ)*(-h)) := by
    simpa only [mul_neg] using IntSpan.neg_mem height
  exact ⟨(c i).parameterWindow_necessary den H _ p hp hn hc θ h E J r normE (coord h) enc height,
    (c i).parameterWindow_necessary den H _ p hp hn hc θ (-h) E J r normE (coord (-h)) enc negHeight⟩
end EHP.Certificates.CubicHeightColumn
