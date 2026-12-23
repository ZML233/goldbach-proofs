import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.RowLattice
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.RightBound

section
/- Coordinates and local congruences from goldbach-proofs,
   OddtwinCuspGeometricUnfolding (Apache-2.0). Here the last digit
   is free. We count the two Weyl parameters and sum over row orbits. -/

open scoped Classical Polynomial
open Polynomial Finset CGU

noncomputable section
namespace FruitG1Affine.HighRows

variable {F : Type} [Field F]

section Digits

abbrev rf (a : F[X]) : RatFunc F := algebraMap F[X] (RatFunc F) a

lemma small_shift {x y : RatFunc F} (h : qsm (x - y)) : qsm x ↔ qsm y := by
  constructor
  · intro hx
    simpa only [sub_sub_cancel] using qsm_sub hx h
  · intro hy
    simpa only [sub_add_cancel] using qsm_add h hy

lemma small_neg (x : RatFunc F) : qsm (-x) ↔ qsm x :=
  ⟨fun h => by simpa only [neg_neg] using qsm_neg h, qsm_neg⟩

lemma small_pow {x : RatFunc F} (r : ℕ) :
    qsm (rf X ^ r * x) ↔ x = 0 ∨ x.intDegree < -(r : ℤ) := by
  by_cases hx : x = 0
  · simp [hx, qsm]
  have hp : rf (X : F[X]) ^ r ≠ 0 := pow_ne_zero _ ed_u_ne
  unfold qsm
  rw [RatFunc.intDegree_mul hp hx]
  have hd : (rf (X : F[X]) ^ r).intDegree = (r : ℤ) := by
    rw [rf, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rw [hd]
  simp only [mul_ne_zero hp hx, hx, false_or]
  omega

lemma small_scale {c : RatFunc F} (hc : c ≠ 0) (x : RatFunc F) (r : ℕ)
    (he : c.intDegree = (r : ℤ)) :
    qsm (c * x) ↔ qsm (rf X ^ r * x) := by
  rw [small_pow]
  by_cases hx : x = 0
  · simp [hx, qsm]
  unfold qsm
  rw [RatFunc.intDegree_mul hc hx, he]
  simp only [mul_ne_zero hc hx, hx, false_or]
  omega

lemma small_quot {c : RatFunc F} (hc : c ≠ 0) (x : RatFunc F) (r : ℕ)
    (he : c.intDegree = -(r : ℤ)) :
    qsm (x / c) ↔ qsm (rf X ^ r * x) := by
  rw [div_eq_inv_mul]
  exact small_scale (inv_ne_zero hc) x r (by rw [RatFunc.intDegree_inv, he, neg_neg])

lemma deg_tt (r : ℕ) : ((tt (F := F)) ^ r).intDegree = -(r : ℤ) := by
  rw [tt, inv_pow, RatFunc.intDegree_inv, ← map_pow, RatFunc.intDegree_polynomial,
    natDegree_X_pow]

lemma xx_eq (r : ℕ) (v : Fin r → F) : xx r v = rf (PP r 1 v) * tt ^ r := by
  simpa only [map_one, one_mul] using ed_y_eq r 1 v

lemma xx_small (r : ℕ) (v : Fin r → F) : qsm (xx r v) := by
  rw [xx_eq]
  exact (ed_sm_iff (PP r 1 v) r).mpr (PP_mem' r 1 v)

lemma polynomial_approx (x : RatFunc F) : ∃ a : F[X], qsm (x - rf a) := by
  refine ⟨x.num / x.denom, ?_⟩
  have hd := x.denom_ne_zero
  have hr := ed_rat_ne _ hd
  have he : x - rf (x.num / x.denom) = rf (x.num % x.denom) / rf x.denom := by
    have ha := congrArg (algebraMap F[X] (RatFunc F))
      (EuclideanDomain.mod_add_div x.num x.denom)
    rw [map_add, map_mul] at ha
    conv_lhs => lhs; rw [← x.num_div_denom]
    unfold rf
    field_simp
    linear_combination -ha
  rw [he]
  by_cases hb : x.num % x.denom = 0
  · left
    rw [hb, rf, map_zero, zero_div]
  right
  have ht := Polynomial.degree_mod_lt x.num hd
  rw [degree_eq_natDegree hd, degree_eq_natDegree hb] at ht
  rw [RatFunc.intDegree_div (ed_rat_ne _ hb) hr,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  exact sub_neg.mpr (by exact_mod_cast ht)

lemma pp_exists {a : F[X]} {r : ℕ} (ha : a ∈ degreeLT F r) :
    ∃ v : Fin r → F, PP r 1 v = a := by
  let v : Fin r → F := fun i => a.coeff (r - 1 - (i : ℕ))
  refine ⟨v, ?_⟩
  ext n
  by_cases hn : n < r
  · let i : Fin r := ⟨r-1-n, by omega⟩
    have ht : r - 1 - (i : ℕ) = n := by simp only [i]; omega
    have hh := qb_PP_coeff_at r v i
    rw [ht] at hh
    exact hh.trans (congrArg a.coeff ht)
  rw [qb_PP_coeff_ge r 1 v n (by omega)]
  symm
  exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp ha)
    (by exact_mod_cast le_of_not_gt hn))

lemma approx_exact (x : RatFunc F) (r : ℕ) (hx : qsm x) :
    ∃! v : Fin r → F, qsm (rf X ^ r * (x - xx r v)) := by
  obtain ⟨a, ha⟩ := polynomial_approx (rf X ^ r * x)
  have hp := ed_ut (F := F) r
  have hb : qbd ((tt (F := F)) ^ r) := Or.inr (by rw [deg_tt]; omega)
  have hc := qsm_mul_bd ha hb
  rw [sub_mul, mul_right_comm (rf X ^ r) x, hp, one_mul] at hc
  obtain ⟨v,hv⟩ := pp_exists ((ed_sm_iff a r).mp ((small_shift hc).mp hx))
  have hscale (w : Fin r → F) :
      rf X ^ r * (x - xx r w) = rf X ^ r * x - rf (PP r 1 w) := by
    rw [xx_eq, mul_sub, mul_left_comm (rf X ^ r), hp, mul_one]
  refine ⟨v, ?_, ?_⟩
  · change qsm (rf X ^ r * (x - xx r v))
    rw [hscale, hv]
    exact ha
  intro w hw
  rw [hscale] at hw
  have he := qsm_sub ha hw
  rw [sub_sub_sub_cancel_left, rf, rf, ← map_sub] at he
  have hwv : PP r 1 w = a := by
    apply sub_eq_zero.mp
    rcases he with he|he
    · apply IsFractionRing.injective F[X] (RatFunc F)
      rwa [map_zero]
    rw [RatFunc.intDegree_polynomial] at he
    omega
  funext i
  rw [← qb_PP_coeff_at r w i, hwv, ← hv, qb_PP_coeff_at]

lemma xx_append {a b : ℕ} (u : Fin a → F) (v : Fin b → F) :
    xx (a+b) (Fin.append u v) = xx a u + tt ^ a * xx b v := by
  unfold xx
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · simp
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Fin.append_right, Fin.val_natAdd, add_assoc, pow_add]
  ring

variable [Fintype F]

lemma count_exact (x : RatFunc F) (r : ℕ) :
    ∑ w : Fin r → F, (if qsm (rf X ^ r * (x - xx r w)) then 1 else 0 : ℕ) =
      if qsm x then 1 else 0 := by
  by_cases hx : qsm x
  · obtain ⟨v,hv,hu⟩ := approx_exact x r hx
    rw [Finset.sum_eq_single v, ite_eq_left hv, ite_eq_left hx]
    · intro b _ hb
      exact ite_eq_right (fun e => hb (hu _ e))
    · simp
  rw [ite_eq_right hx]
  apply Finset.sum_eq_zero
  intro w _
  apply ite_eq_right
  intro he
  have ht : qsm (x - xx r w) := by
    rcases (small_pow r).mp he with h|h
    · exact Or.inl h
    exact Or.inr (by omega)
  exact hx ((small_shift ht).mpr (xx_small r w))

lemma count_start (x : RatFunc F) (r k : ℕ) (hle : r ≤ k) :
    ∑ w : Fin k → F, (if qsm (rf X ^ r * (x - xx k w)) then 1 else 0 : ℕ) =
      if qsm x then (Fintype.card F)^(k-r) else 0 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := F) r b), Fintype.sum_prod_type]
  have hh (u : Fin r → F) (v : Fin b → F) :
      qsm (rf X ^ r * (x - xx (r+b) ((Fin.appendEquiv r b) (u,v)))) ↔
        qsm (rf X ^ r * (x - xx r u)) := by
    apply small_shift
    change qsm (rf X ^ r * (x - xx (r+b) (Fin.append u v)) - _)
    rw [xx_append, sub_add_eq_sub_sub, mul_sub, ← mul_assoc, ed_ut, one_mul,
      sub_right_comm, sub_self, zero_sub]
    exact qsm_neg (xx_small b v)
  simp_rw [hh]
  simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, count_exact, Nat.add_sub_cancel_left]
  split <;> simp

end Digits

section LocalCount

def nearOne (a : RatFunc F) : Prop := qsm (a - 1)

lemma near_props {a : RatFunc F} (ha : nearOne a) :
    a ≠ 0 ∧ qbd a ∧ qbd a⁻¹ := by
  have hu := qunit ha
  rw [add_sub_cancel] at hu
  refine ⟨hu.1, Or.inr ?_, hu.2⟩
  have he := RatFunc.intDegree_add_le (x := 1) (y := a - 1)
    (by rw [add_sub_cancel]; exact hu.1)
  rw [add_sub_cancel, RatFunc.intDegree_one] at he
  rcases ha with h|h
  · rw [sub_eq_zero.mp h, RatFunc.intDegree_one]
  exact he.trans (max_le le_rfl h.le)

lemma small_mul_unit {a : RatFunc F} (ha : nearOne a) (x : RatFunc F) :
    qsm (x * a) ↔ qsm x := by
  obtain ⟨hn,hb,hi⟩ := near_props ha
  exact ⟨fun h => by simpa only [mul_inv_cancel_right₀ hn] using qsm_mul_bd h hi,
    fun h => qsm_mul_bd h hb⟩

lemma inv_shift {a b c : RatFunc F} (ha : nearOne a) (hb : nearOne b)
    (hc : c ≠ 0) (he : qsm ((a - b) / c)) (d : RatFunc F) :
    qsm ((d - a⁻¹) / c) ↔ qsm ((d - b⁻¹) / c) := by
  obtain ⟨hna,_,hia⟩ := near_props ha
  obtain ⟨hnb,_,hib⟩ := near_props hb
  apply small_shift
  have ht : (d - a⁻¹) / c - (d - b⁻¹) / c = (a-b) / c * a⁻¹ * b⁻¹ := by
    field_simp
    ring
  rw [ht]
  exact qsm_mul_bd (qsm_mul_bd he hia) hib

def compatible (a b c d w : RatFunc F) : Prop :=
  nearOne (a - w*c) ∧ qsm (w*d-b)

lemma compat_det {a b c d w : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    (hu : nearOne (a - w*c)) :
    qsm (w*d-b) ↔ qsm ((d - (a - w*c)⁻¹) / c) := by
  have hn := (near_props hu).1
  have ht : ((d - (a - w*c)⁻¹) / c) * (a - w*c) = -(w*d-b) := by
    rw [div_mul_eq_mul_div, sub_mul, inv_mul_cancel₀ hn]
    apply (div_eq_iff hc).mpr
    linear_combination hd
  rw [← small_mul_unit hu ((d - (a - w*c)⁻¹) / c), ht, small_neg]

lemma compat_large {a b c d : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    (hb : qbd c⁻¹) (w : RatFunc F) :
    compatible a b c d w ↔ qsm (c * ((a-1)/c - w)) ∧ qsm ((d-1)/c) := by
  have hfirst : nearOne (a - w*c) ↔ qsm (c * ((a-1)/c - w)) := by
    rw [nearOne, mul_sub, mul_div_cancel₀ _ hc]
    rw [mul_comm c w, sub_right_comm]
  unfold compatible
  rw [← hfirst]
  apply and_congr_right
  intro hu
  rw [compat_det hd hc hu]
  have he : qsm ((a-w*c-1) / c) := by
    rw [div_eq_mul_inv]
    exact qsm_mul_bd hu hb
  have ho : nearOne (1 : RatFunc F) := by left; ring
  simpa only [inv_one] using inv_shift hu ho hc he d

def sigCell (a c d s : RatFunc F) : Prop :=
  qsm ((a-s)/c) ∧ qsm ((d-s⁻¹)/c)

lemma compat_small {a b c d : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    (hs : qsm c) {w : RatFunc F} (hw : qsm w) :
    compatible a b c d w ↔ nearOne a ∧ qsm ((d-a⁻¹)/c) := by
  have hfirst : nearOne (a - w*c) ↔ nearOne a := by
    apply small_shift
    rw [sub_sub_sub_cancel_right, sub_right_comm, sub_self, zero_sub]
    exact qsm_neg (qsm_mul_bd hw (qsm_bd hs))
  unfold compatible
  rw [← hfirst]
  apply and_congr_right
  intro hu
  have he : qsm ((a-w*c-a)/c) := by
    rw [sub_right_comm, sub_self, zero_sub, neg_div, mul_div_cancel_right₀ _ hc]
    exact qsm_neg hw
  exact (compat_det hd hc hu).trans (inv_shift hu (hfirst.mp hu) hc he d)

lemma sig_iff {a c d : RatFunc F} (hc : c ≠ 0) (hs : qsm c) {s : RatFunc F}
    (hu : nearOne s) :
    sigCell a c d s ↔ qsm ((a-s)/c) ∧ qsm ((d-a⁻¹)/c) := by
  apply and_congr_right
  intro h
  have ha : nearOne a := by
    have ht := qsm_mul_bd h (qsm_bd hs)
    rw [div_mul_cancel₀ _ hc] at ht
    simpa only [nearOne, sub_add_sub_cancel] using qsm_add ht hu
  exact (inv_shift ha hu hc h d).symm

variable [Fintype F]

def trials (a b c d : RatFunc F) (k : ℕ) : ℕ :=
  ∑ v : Fin k → F, if compatible a b c d (xx k v) then 1 else 0

lemma trials_le (a b c d : RatFunc F) (k : ℕ) :
    trials a b c d k ≤ Fintype.card F ^ k := by
  unfold trials
  calc
    _ ≤ ∑ _v : Fin k → F, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split <;> simp
    _ = _ := by simp

lemma trials_large {a b c d : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    {k i : ℕ} (hi : i ≤ k) (he : c.intDegree = (k:ℤ) - i) :
    trials a b c d k = (Fintype.card F)^i *
      (if sigCell a c d 1 then 1 else 0) := by
  have hb : qbd c⁻¹ := Or.inr (by rw [RatFunc.intDegree_inv, he]; omega)
  have het : c.intDegree = ((k-i:ℕ):ℤ) := by omega
  unfold trials
  simp_rw [compat_large hd hc hb, small_scale hc _ (k-i) het]
  unfold sigCell
  rw [inv_one]
  by_cases ht : qsm ((d - 1)/c)
  · simp only [ht, and_true]
    rw [count_start _ _ _ (by omega), Nat.sub_sub_self hi]
    split <;> simp
  simp [ht]

lemma trials_small {a b c d : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    {k i : ℕ} (hi : k < i) (he : c.intDegree = (k:ℤ) - i) :
    trials a b c d k = (Fintype.card F)^k *
      ∑ t : Fin (i-k) → F, (if sigCell a c d (1 + xx (i-k) t) then 1 else 0) := by
  have hs : qsm c := Or.inr (by omega)
  have het : c.intDegree = -((i-k:ℕ):ℤ) := by omega
  have hcell (t : Fin (i-k) → F) :
      sigCell a c d (1 + xx (i-k) t) ↔
      qsm (rf X ^ (i-k) * (a-1 - xx (i-k) t)) ∧ qsm ((d-a⁻¹)/c) := by
    have hu : nearOne (1 + xx (i-k) t) := by
      rw [nearOne, add_sub_cancel_left]
      exact xx_small _ _
    rw [sig_iff hc hs hu, small_quot hc _ _ het, sub_add_eq_sub_sub]
  unfold trials
  simp_rw [fun v => compat_small hd hc hs (xx_small k v), hcell]
  by_cases ht : qsm ((d-a⁻¹)/c)
  · simp only [ht, and_true, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, count_exact, nearOne]
  simp [ht]

/- For a nonzero lower left entry of degree k-i, a free tail of
   length min i k remains. The other digits index a single unit cell. -/
lemma trials_count {a b c d : RatFunc F} (hd : a*d - b*c = 1) (hc : c ≠ 0)
    {k i : ℕ} (he : c.intDegree = (k:ℤ) - i) :
    trials a b c d k = (Fintype.card F)^(min i k) *
      ∑ t : Fin (i-k) → F, (if sigCell a c d (1 + xx (i-k) t) then 1 else 0) := by
  rcases le_or_gt i k with hi|hi
  · rw [trials_large hd hc hi he, min_eq_left hi, Nat.sub_eq_zero_of_le hi]
    simp [xx]
  rw [min_eq_right hi.le, trials_small hd hc hi he]

end LocalCount

open FruitG1Affine.Cusp FruitG1Affine.RightBound

section TestMatrix

abbrev AtInf (F : Type) [Field F] := Matrix (Fin 2) (Fin 2) (RatFunc F)

def center (g : ℕ) (z : F) : AtInf F :=
  test (g+1) 1 (lastDigit g z)

/- Divide the conjugated polynomial matrix by its determinant root h.
   This keeps the two by two determinant equal to one. -/
def localMat (h : F[X]) (g : ℕ) (M : Mat F) (z z' : F) : AtInf F :=
  (rf h)⁻¹ • ((center g z)⁻¹ * M.map (algebraMap F[X] (RatFunc F)) * center g z')

def wheel (k : ℕ) (h : F[X]) (w : Fin k → F) : AtInf F :=
  WW k h.leadingCoeff w

def testCond (h : F[X]) (k : ℕ) (B : AtInf F) (w w' : Fin k → F) : Prop :=
  qK ((wheel k h w)⁻¹ * B * wheel k h w')

lemma qK_three (U : AtInf F) (hd : U.det = 1) :
    qK U ↔ qsm (U 0 1) ∧ nearOne (U 1 1) ∧ qsm (U 1 0) := by
  constructor
  · intro hu
    exact ⟨by simpa using hu 0 1, by simpa [nearOne] using hu 1 1, by simpa using hu 1 0⟩
  rintro ⟨hb,hd',hc⟩
  have ha : qsm (U 0 0 - 1) := by
    rw [← small_mul_unit hd' (U 0 0 - 1)]
    rw [Matrix.det_fin_two] at hd
    rw [show (U 0 0 - 1) * U 1 1 = U 0 1 * U 1 0 - (U 1 1 - 1) by linear_combination hd]
    exact qsm_sub (qsm_mul_bd hb (qsm_bd hc)) hd'
  intro i j
  fin_cases i <;> fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hc
  · simpa [nearOne] using hd'

def spin (h : F[X]) (k : ℕ) : RatFunc F := rf (C h.leadingCoeff) * tt ^ k

lemma spin_ne {h : F[X]} (hh : h ≠ 0) (k : ℕ) : spin h k ≠ 0 :=
  mul_ne_zero (ed_rat_ne _ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh)))
    (pow_ne_zero _ ef_tt_ne)

lemma spin_deg {h : F[X]} (hh : h ≠ 0) (k : ℕ) : (spin h k).intDegree = -(k : ℤ) := by
  rw [spin, RatFunc.intDegree_mul
    (ed_rat_ne _ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh))) (pow_ne_zero _ ef_tt_ne),
    RatFunc.intDegree_polynomial, natDegree_C, Nat.cast_zero, zero_add, deg_tt]

lemma wheel_formula (k : ℕ) (h : F[X]) (w : Fin k → F) :
    wheel k h w = !![xx k w, -spin h k; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wheel, WW, spin, rf, Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 1500000 in
lemma testCond_iff {h : F[X]} (hh : h ≠ 0) (k : ℕ) (B : AtInf F) (hb : B.det = 1)
    (w w' : Fin k → F) :
    testCond h k B w w' ↔
      qsm (spin h k * B 1 0) ∧ nearOne (B 0 0 - xx k w * B 1 0) ∧
        qsm (((xx k w * B 1 1 - B 0 1) - (B 0 0 - xx k w * B 1 0) * xx k w') / spin h k) := by
  have hn := spin_ne hh k
  have hdet (v : Fin k → F) : (wheel k h v).det = spin h k := by
    rw [wheel_formula, Matrix.det_fin_two_of]; ring
  have hu : ((wheel k h w)⁻¹ * B * wheel k h w').det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hb, Matrix.det_nonsing_inv, hdet, hdet]
    simp [hn]
  rw [testCond, qK_three _ hu, Matrix.inv_def, Ring.inverse_eq_inv', hdet,
    wheel_formula, wheel_formula]
  have e01 :
      ((spin h k)⁻¹ • (!![xx k w, -spin h k; 1, 0] : AtInf F).adjugate * B *
        !![xx k w', -spin h k; 1, 0]) 0 1 = -(spin h k * B 1 0) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.adjugate_fin_two]
    field_simp
  have e11 :
      ((spin h k)⁻¹ • (!![xx k w, -spin h k; 1, 0] : AtInf F).adjugate * B *
        !![xx k w', -spin h k; 1, 0]) 1 1 = B 0 0 - xx k w * B 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.adjugate_fin_two]
    field_simp
    ring
  have e10 :
      ((spin h k)⁻¹ • (!![xx k w, -spin h k; 1, 0] : AtInf F).adjugate * B *
        !![xx k w', -spin h k; 1, 0]) 1 0 =
        ((xx k w * B 1 1 - B 0 1) - (B 0 0 - xx k w * B 1 0) * xx k w') / spin h k := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.adjugate_fin_two]
    ring
  rw [e01, e11, e10, small_neg]

variable [Fintype F]

def multiplicity (h : F[X]) (k : ℕ) (B : AtInf F) : ℕ :=
  ∑ w : Fin k → F, ∑ w' : Fin k → F, if testCond h k B w w' then 1 else 0

def number (h : F[X]) (g k : ℕ) : Count F :=
  fun M z z' => multiplicity h k (localMat h g M z z')

/- The first Weyl parameter fixes the second whenever its numerator
   has strictly negative degree. This includes k = 0. -/
lemma solve_second {a : RatFunc F} (ha : nearOne a) (b : RatFunc F)
    {h : F[X]} (hh : h ≠ 0) (k : ℕ) :
    ∑ w' : Fin k → F, (if qsm ((b - a * xx k w') / spin h k) then 1 else 0 : ℕ) =
      if qsm b then 1 else 0 := by
  have he (w' : Fin k → F) :
      qsm ((b - a * xx k w') / spin h k) ↔ qsm (rf X ^ k * (b/a - xx k w')) := by
    rw [small_quot (spin_ne hh k) _ _ (spin_deg hh k),
      ← small_mul_unit ha (rf X ^ k * (b/a - xx k w')), mul_assoc, sub_mul,
      div_mul_cancel₀ _ (near_props ha).1, mul_comm (xx k w')]
  simp_rw [he]
  rw [count_exact, ← small_mul_unit ha (b/a), div_mul_cancel₀ _ (near_props ha).1]

lemma mult_eq {h : F[X]} (hh : h ≠ 0) (k : ℕ) (B : AtInf F) (hb : B.det = 1) :
    multiplicity h k B =
      if qsm (spin h k * B 1 0) then trials (B 0 0) (B 0 1) (B 1 0) (B 1 1) k else 0 := by
  unfold multiplicity trials
  simp_rw [testCond_iff hh k B hb]
  by_cases hc : qsm (spin h k * B 1 0)
  · rw [ite_eq_left hc]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases ha : nearOne (B 0 0 - xx k w * B 1 0)
    · simp only [compatible, hc, ha, true_and]
      exact solve_second ha _ hh _
    simp [compatible, ha]
  simp [hc]

end TestMatrix

section HeadConditions

lemma center_eq (g : ℕ) (z : F) :
    center g z = !![tt^(g+1), rf (C z) * tt^(g+1); 0, 1] := by
  have he : xx (g+1) (lastDigit g z) = rf (C z) * tt^(g+1) := by
    unfold xx
    rw [Finset.sum_eq_single (Fin.last g)]
    · simp [lastDigit, rf]
    · intro i _ hn
      have hi : i.val ≠ g := fun he => hn (Fin.ext he)
      simp [lastDigit, hi]
    simp
  unfold center test
  rw [he, map_one, map_one, one_mul]

lemma center_inv (g : ℕ) (z : F) :
    (center g z)⁻¹ = !![rf X ^ (g+1), -rf (C z); 0, 1] := by
  rw [center_eq, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.det_fin_two_of,
    mul_one, mul_zero, sub_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, tt, rf, RatFunc.X_ne_zero]
  rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), mul_one]

lemma local_det {h : F[X]} (hh : h ≠ 0) (g : ℕ) {M : Mat F} (hm : M.det = h^2)
    (z z' : F) : (localMat h g M z z').det = 1 := by
  have hn := ed_rat_ne _ hh
  have hp : (tt (F := F))^(g+1) ≠ 0 := pow_ne_zero _ ef_tt_ne
  rw [localMat, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hm, map_pow]
  simp only [center, ef_det_test, Fintype.card_fin, Ring.inverse_eq_inv', rf]
  field_simp

lemma local_10 (h : F[X]) (g : ℕ) (M : Mat F) (z z' : F) :
    localMat h g M z z' 1 0 = rf (M 1 0) * tt^(g+1) / rf h := by
  rw [localMat, center_inv, center_eq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  simp [rf, div_eq_mul_inv, mul_comm]

lemma local_00 (h : F[X]) (g : ℕ) (M : Mat F) (z z' : F) :
    localMat h g M z z' 0 0 =
      rf (M 0 0) / rf h - rf (C z) * localMat h g M z z' 1 0 := by
  rw [local_10, localMat, center_inv, center_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  simp [rf, div_eq_mul_inv]
  have ht := ed_ut (F := F) (g+1)
  simp at ht
  linear_combination ((algebraMap F[X] (RatFunc F) h)⁻¹ *
    algebraMap F[X] (RatFunc F) (M 0 0)) * ht

lemma local_11 (h : F[X]) (g : ℕ) (M : Mat F) (z z' : F) :
    localMat h g M z z' 1 1 =
      rf (M 1 1) / rf h + rf (C z') * localMat h g M z z' 1 0 := by
  rw [local_10, localMat, center_inv, center_eq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  simp [rf, div_eq_mul_inv]
  ring

lemma local_01_zero (h : F[X]) (g : ℕ) (M : Mat F) (z z' : F) (hc : M 1 0 = 0) :
    localMat h g M z z' 0 1 =
      rf X ^ (g+1) * (rf (M 0 1) / rf h) +
      rf (C z') * (rf (M 0 0) / rf h) - rf (C z) * (rf (M 1 1) / rf h) := by
  rw [localMat, center_inv, center_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  simp [hc, rf, div_eq_mul_inv]
  have ht := ed_ut (F := F) (g+1)
  simp at ht
  linear_combination ((algebraMap F[X] (RatFunc F) h)⁻¹ *
    algebraMap F[X] (RatFunc F) (M 0 0) * RatFunc.C z') * ht

lemma local_ne {h : F[X]} (hh : h ≠ 0) (g : ℕ) (M : Mat F) (z z' : F)
    (hc : M 1 0 ≠ 0) : localMat h g M z z' 1 0 ≠ 0 := by
  rw [local_10]
  exact div_ne_zero (mul_ne_zero (ed_rat_ne _ hc) (pow_ne_zero _ ef_tt_ne)) (ed_rat_ne _ hh)

lemma local_deg {h : F[X]} (hh : h ≠ 0) (g : ℕ) (M : Mat F) (z z' : F)
    (hc : M 1 0 ≠ 0) :
    (localMat h g M z z' 1 0).intDegree =
      ((M 1 0).natDegree : ℤ) - (g+1:ℕ) - h.natDegree := by
  have ha := ed_rat_ne _ hc
  have ht : (tt (F := F))^(g+1) ≠ 0 := pow_ne_zero _ ef_tt_ne
  rw [local_10, RatFunc.intDegree_div (mul_ne_zero ha ht) (ed_rat_ne _ hh),
    RatFunc.intDegree_mul ha ht, RatFunc.intDegree_polynomial, deg_tt,
    RatFunc.intDegree_polynomial]
  ring

set_option maxHeartbeats 1300000 in
lemma local_heads {h : F[X]} (hh : h ≠ 0) (g : ℕ) (M : Mat F) (z z' : F)
    (hc : M 1 0 ≠ 0) (s : RatFunc F) :
    sigCell (localMat h g M z z' 0 0) (localMat h g M z z' 1 0)
      (localMat h g M z z' 1 1) s ↔
    RightBound.head g (M 0 0) (M 1 0) (rf h * s) z ∧
    RightBound.head g (M 1 1) (M 1 0) (rf h / s) (-z') := by
  have hhn := ed_rat_ne _ hh
  have hcn := ed_rat_ne _ hc
  have hxn := ed_u_ne (F := F)
  rw [sigCell, local_00, local_11, local_10, RightBound.head, RightBound.head, map_neg, map_neg]
  constructor <;> intro e
  · constructor
    · convert e.1 using 1
      unfold rf tt
      rw [inv_pow]
      field_simp
      ring
    · convert e.2 using 1
      unfold rf tt
      rw [inv_pow, div_eq_mul_inv _ s]
      field_simp
      ring
  · constructor
    · convert e.1 using 1
      unfold rf tt
      rw [inv_pow]
      field_simp
      ring
    · convert e.2 using 1
      unfold rf tt
      rw [inv_pow, div_eq_mul_inv _ s]
      field_simp
      ring

variable [Fintype F]

lemma bottom {h : F[X]} (hh : h ≠ 0) (g k : ℕ) {M : Mat F} (hm : M.det = h^2)
    (z z' : F) (hn : number h g k M z z' ≠ 0) :
    (M 1 0).natDegree < h.natDegree + k + (g+1) := by
  by_cases hc : M 1 0 = 0
  · rw [hc, natDegree_zero]; omega
  rw [number, mult_eq hh _ _ (local_det hh g hm z z')] at hn
  have hsm : qsm (spin h k * localMat h g M z z' 1 0) := by
    by_contra he
    exact hn (ite_eq_right he)
  rcases hsm with he|he
  · exact absurd he (mul_ne_zero (spin_ne hh k) (local_ne hh g M z z' hc))
  rw [RatFunc.intDegree_mul (spin_ne hh k) (local_ne hh g M z z' hc),
      spin_deg hh, local_deg hh g M z z' hc] at he
  omega

lemma pieces {L h : F[X]} (hh : h ≠ 0) (g k : ℕ) (c : F[X]) (i : ℕ)
    (hc : c ≠ 0) (_hl : L ∣ c) (hi : 0 < i)
    (he : i + c.natDegree = h.natDegree + k + (g+1)) :
    ∃ A B : (Fin (i-k) → F) → RatFunc F,
    ∀ M, valid h L M → M 1 0 = c → ∀ z z',
      number h g k M z z' = (Fintype.card F)^(min i k) *
        ((Finset.univ : Finset (Fin (i-k) → F)).filter (fun t =>
          RightBound.head g (M 0 0) c (A t) z ∧ RightBound.head g (M 1 1) c (B t) (-z'))).card := by
  refine ⟨fun t => rf h * (1 + xx (i-k) t), fun t => rf h / (1 + xx (i-k) t), ?_⟩
  intro M hm hmc z z'
  subst c
  have hd := local_det hh g hm.1 z z'
  have hn := local_ne hh g M z z' hc
  have ht : (localMat h g M z z' 1 0).intDegree = (k : ℤ) - i := by
    rw [local_deg hh g M z z' hc]
    omega
  have hb : qsm (spin h k * localMat h g M z z' 1 0) := by
    right
    rw [RatFunc.intDegree_mul (spin_ne hh k) hn, spin_deg hh, ht]
    omega
  rw [number, mult_eq hh _ _ hd, ite_eq_left hb]
  rw [Matrix.det_fin_two] at hd
  rw [trials_count hd hn ht, Finset.card_filter]
  simp_rw [local_heads hh g M z z' hc]

end HeadConditions

section FiniteSupport

lemma bd_add {x y : RatFunc F} (hx : qbd x) (hy : qbd y) : qbd (x + y) := by
  by_cases h : x+y = 0
  · exact Or.inl h
  rcases hx with h0|hx
  · rwa [h0, zero_add]
  rcases hy with h0|hy
  · rw [h0, add_zero]
    exact Or.inr hx
  exact Or.inr ((RatFunc.intDegree_add_le h).trans (max_le hx hy))

lemma bd_sub {x y : RatFunc F} (hx : qbd x) (hy : qbd y) : qbd (x-y) := by
  rw [sub_eq_add_neg]
  apply bd_add hx
  rcases hy with he|he
  · left; rw [he,neg_zero]
  right; rwa [RatFunc.intDegree_neg]

lemma bd_mul {x y : RatFunc F} (hx : qbd x) (hy : qbd y) : qbd (x*y) := by
  by_cases h1 : x = 0
  · left; rw [h1, zero_mul]
  by_cases h2 : y = 0
  · left; rw [h2, mul_zero]
  exact Or.inr (by
    rw [RatFunc.intDegree_mul h1 h2]
    exact add_nonpos (hx.resolve_left h1) (hy.resolve_left h2))

lemma bd_const (a : F) : qbd (rf (C a)) := by
  right
  rw [rf, RatFunc.intDegree_polynomial, natDegree_C, Nat.cast_zero]

lemma bd_polynomial {a h : F[X]} (hh : h ≠ 0) {k : ℕ}
    (hb : qbd (spin h k * (rf a / rf h))) : a.natDegree ≤ h.natDegree + k := by
  by_cases ha : a = 0
  · simp [ha]
  have hn := div_ne_zero (ed_rat_ne _ ha) (ed_rat_ne _ hh)
  have ht := hb.resolve_left (mul_ne_zero (spin_ne hh k) hn)
  rw [RatFunc.intDegree_mul (spin_ne hh k) hn, spin_deg hh,
    RatFunc.intDegree_div (ed_rat_ne _ ha) (ed_rat_ne _ hh),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at ht
  omega

lemma near_diagonal {h : F[X]} (hh : h ≠ 0) {k : ℕ} {B : AtInf F} (hb : B.det = 1)
    {w w' : Fin k → F} (hu : testCond h k B w w') :
    nearOne (B 0 0 - xx k w * B 1 0) ∧ nearOne (B 1 1 + xx k w' * B 1 0) := by
  refine ⟨((testCond_iff hh k B hb w w').mp hu).2.1, ?_⟩
  have hv := hu 0 0
  have hn := spin_ne hh k
  have e : (wheel k h w).det = spin h k := by rw [wheel_formula, Matrix.det_fin_two_of]; ring
  have he : ((wheel k h w)⁻¹ * B * wheel k h w') 0 0 = B 1 1 + xx k w' * B 1 0 := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', e, wheel_formula, wheel_formula]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.adjugate_fin_two, hn, mul_comm, add_comm]
  rw [Matrix.sub_apply, Matrix.one_apply_eq, he] at hv
  exact hv

variable [Fintype F]

lemma get_test {h : F[X]} {k : ℕ} {B : AtInf F} (hn : multiplicity h k B ≠ 0) :
    ∃ w w', testCond h k B w w' := by
  by_contra! hbad
  exact hn (by simp [multiplicity,hbad])

lemma diag_bound {h : F[X]} (hh : h ≠ 0) {g k : ℕ} {M : Mat F}
    (hm : M.det = h^2) {z z' : F} (hn : number h g k M z z' ≠ 0) :
    (M 0 0).natDegree ≤ h.natDegree + k ∧ (M 1 1).natDegree ≤ h.natDegree + k := by
  let B := localMat h g M z z'
  obtain ⟨u,v,ht⟩ := get_test (h := h) (k := k) (B := B) hn
  have hd : B.det = 1 := local_det hh g hm z z'
  have hbound : qbd (spin h k) := Or.inr (by rw [spin_deg hh]; omega)
  have hc := qsm_bd ((testCond_iff hh k B hd u v).mp ht).1
  obtain ⟨ha,hb⟩ := near_diagonal hh hd ht
  have h1 := bd_mul hbound (near_props ha).2.1
  have h2 := bd_mul hbound (near_props hb).2.1
  have he : B 0 0 = rf (M 0 0) / rf h - rf (C z) * B 1 0 := local_00 _ _ _ _ _
  have hf : B 1 1 = rf (M 1 1) / rf h + rf (C z') * B 1 0 := local_11 _ _ _ _ _
  constructor
  · apply bd_polynomial hh (k := k)
    convert bd_add h1 (bd_mul (bd_add (bd_const z) (qsm_bd (xx_small k u))) hc) using 1
    rw [he]; ring
  apply bd_polynomial hh (k := k)
  convert bd_sub h2 (bd_mul (bd_add (bd_const z') (qsm_bd (xx_small k v))) hc) using 1
  rw [hf]; ring

set_option maxHeartbeats 1300000 in
lemma zero_est {h : F[X]} (hh : h ≠ 0) {g k : ℕ} {M : Mat F}
    (hm : M.det = h^2) (hc : M 1 0 = 0) (z z' : F) (hn : number h g k M z z' ≠ 0) :
    (M 0 1).natDegree ≤ h.natDegree ∧ number h g k M z z' ≤ Fintype.card F ^ k := by
  let B := localMat h g M z z'
  have hd : B.det = 1 := local_det hh g hm z z'
  have he : B 1 0 = 0 := by
    change localMat h g M z z' 1 0 = 0
    rw [local_10, hc, rf, map_zero, zero_mul, zero_div]
  have hv : qsm (spin h k * B 1 0) := Or.inl (by rw [he,mul_zero])
  have hj : number h g k M z z' = trials (B 0 0) (B 0 1) (B 1 0) (B 1 1) k := by
    change multiplicity h k B = _
    rw [mult_eq hh _ _ hd, ite_eq_left hv]
  refine ⟨?_, hj.trans_le (trials_le _ _ _ _ _)⟩
  obtain ⟨u,v,ht⟩ := get_test (h := h) (k := k) (B := B) hn
  obtain ⟨ha,hb⟩ := near_diagonal hh hd ht
  rw [he, mul_zero, sub_zero] at ha
  rw [he, mul_zero, add_zero] at hb
  have h0 := (testCond_iff hh k B hd u v).mp ht
  have hr := qsm_mul_bd h0.2.2 (show qbd (spin h k) from Or.inr (by rw [spin_deg hh]; omega))
  rw [div_mul_cancel₀ _ (spin_ne hh k), he, mul_zero, sub_zero] at hr
  have h1 := (near_props ha).2.1
  have h2 := (near_props hb).2.1
  have hub : qbd (B 0 1) := by
    convert bd_sub (bd_sub (bd_mul (qsm_bd (xx_small k u)) h2)
      (bd_mul h1 (qsm_bd (xx_small k v)))) (qsm_bd hr) using 1
    ring
  have h00 : B 0 0 = rf (M 0 0) / rf h := by
    rw [show B 0 0 = _ from local_00 h g M z z']
    change _ - _ * B 1 0 = _
    rw [he, mul_zero, sub_zero]
  have h11 : B 1 1 = rf (M 1 1) / rf h := by
    rw [show B 1 1 = _ from local_11 h g M z z']
    change _ + _ * B 1 0 = _
    rw [he, mul_zero, add_zero]
  have hu : qbd (rf X ^ (g+1) * (rf (M 0 1) / rf h)) := by
    convert bd_sub (bd_add hub (bd_mul (bd_const z) h2)) (bd_mul (bd_const z') h1) using 1
    rw [show B 0 1 = _ from local_01_zero h g M z z' hc, h00, h11]
    ring
  by_cases hzero : M 0 1 = 0
  · simp [hzero]
  have hxn := pow_ne_zero (g+1) (ed_u_ne (F := F))
  have hbn := div_ne_zero (ed_rat_ne _ hzero) (ed_rat_ne _ hh)
  have hdg := hu.resolve_left (mul_ne_zero hxn hbn)
  rw [RatFunc.intDegree_mul hxn hbn, RatFunc.intDegree_div (ed_rat_ne _ hzero)
    (ed_rat_ne _ hh), ← map_pow, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_X_pow] at hdg
  omega

set_option maxHeartbeats 1300000 in
lemma finite_support {h : F[X]} (hh : h ≠ 0) (L : F[X]) (g k : ℕ) :
    {M : Mat F | valid h L M ∧ ∃ z z', number h g k M z z' ≠ 0}.Finite := by
  let n := 2 * (h.natDegree + k + g + 1) + 1
  have hdeg (M : Mat F) (hm : valid h L M) (z z' : F) (hn : number h g k M z z' ≠ 0)
      (i j : Fin 2) : (M i j).natDegree < n := by
    obtain ⟨ha,hd⟩ := diag_bound hh hm.1 hn
    have hb := bottom hh g k hm.1 z z' hn
    dsimp only [n]
    fin_cases i <;> fin_cases j
    · change (M 0 0).natDegree < _
      omega
    · change (M 0 1).natDegree < _
      by_cases hc : M 1 0 = 0
      · have ht := (zero_est hh hm.1 hc z z' hn).1
        omega
      by_cases he : M 0 1 = 0
      · rw [he, natDegree_zero]; omega
      have ht := hm.1
      rw [Matrix.det_fin_two, sub_eq_iff_eq_add] at ht
      have eq : M 0 1 * M 1 0 = M 0 0 * M 1 1 - h ^ 2 := by linear_combination -ht
      have hj := natDegree_sub_le (M 0 0 * M 1 1) (h ^ 2)
      rw [← eq, natDegree_mul he hc, natDegree_pow] at hj
      have hmul := natDegree_mul_le (p := M 0 0) (q := M 1 1)
      omega
    · change (M 1 0).natDegree < _
      omega
    · change (M 1 1).natDegree < _
      omega
  let enc : Mat F → Fin 2 → Fin 2 → Fin n → F := fun M i j => toV n (M i j)
  refine Set.Finite.of_injOn (f := enc) (fun _ _ => Set.mem_univ _) ?_ (Set.finite_univ)
  rintro M ⟨hm,z,z',hn⟩ N ⟨hm',v,v',hn'⟩ he
  apply Matrix.ext
  intro i j
  have mem (p : F[X]) (hp : p.natDegree < n) : p ∈ degreeLT F n :=
    mem_degreeLT.mpr (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp))
  have eq : toV n (M i j) = toV n (N i j) := congrFun (congrFun he i) j
  exact (mkV_toV n _ (mem _ (hdeg M hm z z' hn i j))).symm.trans
    ((congrArg (mkV n) eq).trans (mkV_toV n _ (mem _ (hdeg N hm' v v' hn' i j))))

end FiniteSupport

open FruitG1Affine.RowLattice OddTwin OddTwin.Char3ReflectionEngine

section Orbits

variable [Fintype F] {h L : F[X]}

def productMat (h : F[X]) (e e' : Rt h) (u : Mat F) : Mat F :=
  (herm h e).adjugate * u * herm h e'

abbrev indexAt {h : F[X]} {k : ℕ} (z : F) (w : Fin k → F) (e : Rt h) : RightIndex h k :=
  ((z,w),e)

set_option maxHeartbeats 1500000 in
lemma transform (hh : h ≠ 0) (g k : ℕ) (z z' : F) (w w' : Fin k → F) (e e' : Rt h)
    (u : Mat F) :
    qK ((rightMatrix h g k (indexAt z w e))⁻¹ * u.map (algebraMap F[X] (RatFunc F)) *
      rightMatrix h g k (indexAt z' w' e')) ↔
    testCond h k (localMat h g (productMat h e e' u) z z') w w' := by
  have hdet : (Bt h e).det = rf h := by
    rw [← herm_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, herm_det hh]
  have he : (productMat h e e' u).map (algebraMap F[X] (RatFunc F)) =
      (Bt h e).adjugate * (u.map (algebraMap F[X] (RatFunc F))) * Bt h e' := by
    rw [productMat, Matrix.map_mul, Matrix.map_mul, ← herm_map, ← herm_map]
    rw [show (herm h e).adjugate.map (algebraMap F[X] (RatFunc F)) =
      ((herm h e).map (algebraMap F[X] (RatFunc F))).adjugate from
        RingHom.map_adjugate (algebraMap F[X] (RatFunc F)) (herm h e)]
  change qK ((Bt h e * (center g z * wheel k h w))⁻¹ * u.map (algebraMap F[X] (RatFunc F)) *
    (Bt h e' * (center g z' * wheel k h w'))) ↔ _
  rw [testCond, localMat, he, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_def (Bt h e), Ring.inverse_eq_inv', hdet]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

abbrev paired (L h : F[X]) (g k : ℕ) (z z' : F) (w w' : Fin k → F) :=
  Σ e : Rt h × Rt h, Sg L (rightMatrix h g k (indexAt z w e.1))
    (rightMatrix h g k (indexAt z' w' e.2))

variable {g k : ℕ} {z z' : F} {w w' : Fin k → F}

def label (x : paired L h g k z z' w w') : Mat F :=
  productMat h x.1.1 x.1.2 x.2.val

lemma label_test (hh : h ≠ 0) (x : paired L h g k z z' w w') :
    testCond h k (localMat h g (label x) z z') w w' :=
  (transform hh g k z z' w w' x.1.1 x.1.2 x.2.val).mp x.2.property.2.2

lemma label_mem (hh : h ≠ 0) (x : paired L h g k z z' w w') :
    valid h L (label x) ∧ ∃ a b, number h g k (label x) a b ≠ 0 := by
  have horb : (x.1.1,x.1.2,x.2.val) ∈ orbit L h (label x) :=
    ⟨x.2.property.1,x.2.property.2.1,rfl⟩
  refine ⟨orbit_spec hh horb,z,z',?_⟩
  unfold number multiplicity
  apply Nat.ne_of_gt
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨w,mem_univ _,?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨w',mem_univ _,?_⟩
  rw [ite_eq_left (label_test hh x)]
  exact Nat.one_pos

abbrev ticket (L h : F[X]) (g k : ℕ) (z z' : F) (w w' : Fin k → F) (M : Mat F) :=
  {x : paired L h g k z z' w w' // label x = M}

/- Once the test at infinity holds, the fiber of the matrix label is
   precisely the finite orbit in the row lattice calculation. -/
def ticketEquiv (hh : h ≠ 0) (L : F[X]) {M : Mat F}
    (ht : testCond h k (localMat h g M z z') w w') :
    ticket L h g k z z' w w' M ≃ orbit L h M where
  toFun x := ⟨(x.val.1.1,x.val.1.2,x.val.2.val),
    x.val.2.property.1,x.val.2.property.2.1,x.property⟩
  invFun t := ⟨⟨(t.val.1,t.val.2.1),⟨t.val.2.2,t.property.1,t.property.2.1,
    (transform hh g k z z' w w' _ _ _).mpr (by
      rw [show productMat h t.val.1 t.val.2.1 t.val.2.2 = M from t.property.2.2]
      exact ht)⟩⟩,t.property.2.2⟩
  left_inv x := by rcases x with ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,_⟩; rfl
  right_inv t := rfl

lemma ticket_info (hh : h ≠ 0) (L : F[X]) (g k : ℕ) (z z' : F)
    (w w' : Fin k → F) (M : Mat F) :
    Finite (ticket L h g k z z' w w' M) ∧
    Nat.card (ticket L h g k z z' w w' M) = Nat.card (orbit L h M) *
      (if testCond h k (localMat h g M z z') w w' then 1 else 0) := by
  by_cases ht : testCond h k (localMat h g M z z') w w'
  · let : Finite (orbit L h M) := (orbit_finite hh L M).to_subtype
    rw [ite_eq_left ht, mul_one]
    exact ⟨Finite.of_equiv _ (ticketEquiv hh L ht).symm,
      Nat.card_congr (ticketEquiv hh L ht)⟩
  have : IsEmpty (ticket L h g k z z' w w' M) := ⟨fun t => ht (by
    rw [← t.property]
    exact label_test hh t.val)⟩
  exact ⟨inferInstance, by simp [ht]⟩

set_option maxHeartbeats 2000000 in
lemma card_pair (hh : h ≠ 0) (g k : ℕ) (z z' : F) (w w' : Fin k → F)
    (S : Finset (Mat F))
    (hcover : ∀ M, valid h L M → ∀ a b, number h g k M a b ≠ 0 → M ∈ S) :
    ∑ e : Rt h, ∑ e' : Rt h,
      (Nat.card (Sg L (rightMatrix h g k (indexAt z w e))
        (rightMatrix h g k (indexAt z' w' e'))) : ℂ) =
    ∑ M ∈ S, (Nat.card (orbit L h M) : ℂ) *
      ((if testCond h k (localMat h g M z z') w w' then 1 else 0 : ℕ) : ℂ) := by
  have hr (x : paired L h g k z z' w w') : label x ∈ S := by
    obtain ⟨hm,a,b,he⟩ := label_mem hh x
    exact hcover _ hm a b he
  let eqv := Equiv.sigmaSubtypeFiberEquiv
    (label : paired L h g k z z' w w' → Mat F) (fun M => M ∈ S) hr
  let : ∀ M : ↥S, Finite (ticket L h g k z z' w w' M.val) :=
    fun M => (ticket_info hh L g k z z' w w' M.val).1
  have : Finite (paired L h g k z z' w w') := Finite.of_equiv _ eqv
  have : ∀ e : Rt h × Rt h, Finite (Sg L (rightMatrix h g k (indexAt z w e.1))
      (rightMatrix h g k (indexAt z' w' e.2))) :=
    fun e => Finite.of_injective
      (Sigma.mk e : _ → paired L h g k z z' w w') (sigma_mk_injective)
  have he := Nat.card_congr eqv.symm
  change Nat.card (paired L h g k z z' w w') =
    Nat.card (Σ M : ↥S, ticket L h g k z z' w w' M.val) at he
  unfold paired at he
  rw [Nat.card_sigma, Nat.card_sigma, Fintype.sum_prod_type] at he
  simp_rw [fun M => (ticket_info hh L g k z z' w w' M).2] at he
  rw [Finset.sum_coe_sort (s := S) (f := fun M => Nat.card (orbit L h M) *
    (if testCond h k (localMat h g M z z') w w' then 1 else 0))] at he
  exact_mod_cast he

end Orbits

section Gram

variable [Fintype F]

lemma interleave {α β : Type} [Fintype α] [Fintype β] (f : α × β → α × β → ℂ) :
    (∑ x, ∑ y, f x y) = ∑ a, ∑ a', ∑ b, ∑ b', f (a,b) (a',b') := by
  simp_rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

set_option maxHeartbeats 2000000 in
lemma gram_eq (ψ : AddChar F ℂ) {L h : F[X]} (hh : h ≠ 0)
    (g k : ℕ) (S : Finset (Mat F))
    (horbit : ∀ M : Mat F, M.det = h^2 → L ∣ M 1 0 → ∀ u : ℂ,
      (Nat.card (orbit L h M) : ℂ) * u = ∑ D ∈ monicDivisors h,
        if ∀ i j, D ∣ M i j then (Fintype.card F : ℂ)^D.natDegree * u else 0)
    (hm : ∀ M ∈ S, valid h L M)
    (hcover : ∀ M, valid h L M → ∀ a b, number h g k M a b ≠ 0 → M ∈ S) :
    rightGram ψ L h g k =
      ∑ M ∈ S, ∑ D ∈ monicDivisors h,
        if ∀ i j, D ∣ M i j then
          (Fintype.card F : ℂ)^D.natDegree * term ψ (number h g k) M else 0 := by
  let A (x y : F × (Fin k → F)) (e e' : Rt h) : ℂ :=
    (Nat.card (Sg L (rightMatrix h g k (x,e)) (rightMatrix h g k (y,e'))) : ℂ)
  let W (M : Mat F) (x y : F × (Fin k → F)) : ℕ :=
    if testCond h k (localMat h g M x.1 y.1) x.2 y.2 then 1 else 0
  have hpair (x y : F × (Fin k → F)) :
      (∑ e, ∑ e', A x y e e' * ψ x.1 * ψ (-y.1)) =
      ∑ M ∈ S, (Nat.card (orbit L h M) : ℂ) * (W M x y * ψ x.1 * ψ (-y.1)) := by
    simp only [← Finset.sum_mul]
    rw [show (∑ e, ∑ e', A x y e e') =
       ∑ M ∈ S, (Nat.card (orbit L h M) : ℂ) * W M x y from
       card_pair hh g k x.1 y.1 x.2 y.2 S hcover]
    simp only [Finset.sum_mul, mul_assoc]
  have hterm (M : Mat F) :
      (∑ x, ∑ y, (W M x y : ℂ) * ψ x.1 * ψ (-y.1)) = term ψ (number h g k) M := by
    rw [interleave]
    simp only [term, number, multiplicity, Nat.cast_sum, Finset.sum_mul, W]
  rw [rightGram, interleave]
  change (∑ x, ∑ y, ∑ e, ∑ e', A x y e e' * ψ x.1 * ψ (-y.1)) = _
  simp_rw [hpair]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun M hM => ?_)
  simp only [← Finset.mul_sum, hterm]
  exact horbit M (hm M hM).1 (hm M hM).2 _

end Gram

end FruitG1Affine.HighRows
end
end

section
open scoped Classical Polynomial
open Polynomial Finset CGU
open FruitG1Affine.Cusp FruitG1Affine.RightBound FruitG1Affine.RowLattice
open OddTwin OddTwin.Char3ReflectionEngine

noncomputable section
namespace FruitG1Affine.HighRows

variable {F : Type} [Field F] [Fintype F]

theorem expansion (ψ : AddChar F ℂ) {L h : F[X]} (hl : L.Monic) (hh : h ≠ 0)
    (hc : IsCoprime L h) (g k : ℕ) :
    ∃ (N : Count F) (S : Finset (Mat F)), Expansion ψ L h g k N S := by
  let S := (finite_support hh L g k).toFinset
  have hm (M : Mat F) (he : M ∈ S) : valid h L M :=
    ((finite_support hh L g k).mem_toFinset.mp he).1
  have hcover (M : Mat F) (hv : valid h L M) (z z' : F) (hn : number h g k M z z' ≠ 0) :
      M ∈ S :=
    (finite_support hh L g k).mem_toFinset.mpr ⟨hv,z,z',hn⟩
  refine ⟨number h g k, S, hm, hcover, ?_, ?_, ?_, pieces hh g k⟩
  · exact gram_eq ψ hh g k S (fun _ => orbit_weight hh hl hc) hm hcover
  · exact fun M he => bottom hh g k (hm M he).1
  · exact fun M he => zero_est hh (hm M he).1

end FruitG1Affine.HighRows
end
end
