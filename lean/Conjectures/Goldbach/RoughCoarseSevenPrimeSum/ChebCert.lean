import Mathlib

namespace RoughCoarseSeven

open MeasureTheory intervalIntegral

def den : ℤ := 9213523243191220719150
def deltaNum : ℤ := 6582952005840035281
def deltaDen : ℤ := 294832743782119063012800

def bs : List ℤ :=
  [1023724804799024524350,
   -4202063467723483009269,
   33922724865614110268312,
   -383236086900729358289016,
   4946543063102747160133632,
   -63120747616789747552051200,
   722719353605558033514332160,
   -6936721344263390951954350080,
   52561606491039581668733091840,
   -292266959663776953889644871680,
   1056652476865709262563495116800,
   -1861721030668154414992824729600]

def cheb12 (u : ℝ) : ℝ :=
  2048 * u ^ 12 - 6144 * u ^ 10 + 6912 * u ^ 8 - 3584 * u ^ 6 + 840 * u ^ 4 - 72 * u ^ 2 + 1

private theorem cheb12_cos (θ : ℝ) : cheb12 (Real.cos θ) = Real.cos (12 * θ) := by
  have h1 : 12 * θ = 2 * (2 * (3 * θ)) := by ring
  rw [h1, Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul]
  unfold cheb12
  ring

private theorem cheb12_le_one {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) : cheb12 u ≤ 1 := by
  have hc : Real.cos (Real.arccos u) = u := Real.cos_arccos h1 h2
  rw [← hc, cheb12_cos]
  exact Real.cos_le_one _

noncomputable def evalFact : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | m, c :: cs, x => (c : ℝ) * x ^ m / (m.factorial : ℝ) + evalFact (m + 1) cs x

noncomputable def polyQ (x : ℝ) : ℝ := (100 / (den : ℝ)) * evalFact 0 bs x

theorem evalFact_continuous (m : ℕ) (cs : List ℤ) : Continuous (evalFact m cs) := by
  induction cs generalizing m with
  | nil => exact continuous_const
  | cons c cs ih =>
    change Continuous (fun x : ℝ => (c : ℝ) * x ^ m / (m.factorial : ℝ) + evalFact (m + 1) cs x)
    exact ((continuous_const.mul (continuous_pow m)).div_const _).add (ih (m + 1))

theorem polyQ_continuous : Continuous polyQ :=
  continuous_const.mul (evalFact_continuous 0 bs)

private theorem poly_identity (x : ℝ) :
    (deltaDen : ℝ) * (9 + 37 * x) * evalFact 0 bs x =
      (den : ℝ) * ((deltaDen : ℝ) + (deltaNum : ℝ) * (1 - cheb12 (2 * x - 1))) := by
  simp only [evalFact, bs, cheb12, den, deltaNum, deltaDen, Nat.factorial]
  push_cast
  ring

theorem inv_le_polyQ {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    100 / (9 + 37 * x) ≤ polyQ x := by
  have hd : 0 < (den : ℝ) := by norm_num [den]
  have hdd : 0 < (deltaDen : ℝ) := by norm_num [deltaDen]
  have hdn : 0 ≤ (deltaNum : ℝ) := by norm_num [deltaNum]
  have hpos : 0 < 9 + 37 * x := by linarith
  have hc : cheb12 (2 * x - 1) ≤ 1 := cheb12_le_one (by linarith) (by linarith)
  have hrhs : (den : ℝ) * (deltaDen : ℝ) ≤
      (den : ℝ) * ((deltaDen : ℝ) + (deltaNum : ℝ) * (1 - cheb12 (2 * x - 1))) := by
    have : 0 ≤ (deltaNum : ℝ) * (1 - cheb12 (2 * x - 1)) := mul_nonneg hdn (by linarith)
    nlinarith
  have hmul : (den : ℝ) ≤ (9 + 37 * x) * evalFact 0 bs x := by
    have := poly_identity x
    nlinarith
  unfold polyQ
  rw [div_le_iff₀ hpos]
  calc
    (100 : ℝ) = 100 / (den : ℝ) * (den : ℝ) := by field_simp [hd.ne']
    _ ≤ 100 / (den : ℝ) * ((9 + 37 * x) * evalFact 0 bs x) := by
      exact mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 100 / (den : ℝ) * evalFact 0 bs x * (9 + 37 * x) := by ring

theorem polyQ_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ polyQ x :=
  le_trans (div_nonneg (by norm_num) (by linarith)) (inv_le_polyQ hx0 hx1)

def scaleAdd (a : ℤ) : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => (a * x) :: scaleAdd a xs []
  | x :: xs, y :: ys => (a * x + y) :: scaleAdd a xs ys

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, cs => scaleAdd a cs (0 :: polyMul as cs)

def convPowList : ℕ → List ℤ → List ℤ
  | 0, _ => [1]
  | 1, cs => cs
  | n + 2, cs => polyMul cs (convPowList (n + 1) cs)

def cs7 : List ℤ := convPowList 7 bs

private theorem evalFact_scaleAdd (a : ℤ) (m : ℕ) (xs ys : List ℤ) (s : ℝ) :
    evalFact m (scaleAdd a xs ys) s = (a : ℝ) * evalFact m xs s + evalFact m ys s := by
  induction xs generalizing m ys with
  | nil => simp [scaleAdd, evalFact]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [scaleAdd, evalFact, Int.cast_mul, ih, add_zero]
      ring
    | cons y ys =>
      simp only [scaleAdd, evalFact, Int.cast_add, Int.cast_mul, ih]
      ring

private theorem beta_fact_integral (j k : ℕ) (s : ℝ) :
    ∫ x in (0 : ℝ)..s, (x ^ j / (j.factorial : ℝ)) * ((s - x) ^ k / (k.factorial : ℝ)) =
      s ^ (j + k + 1) / ((j + k + 1).factorial : ℝ) := by
  induction j generalizing k with
  | zero =>
    have h1 : (fun x : ℝ => (x ^ 0 / ((0 : ℕ).factorial : ℝ)) * ((s - x) ^ k / (k.factorial : ℝ))) =
        fun x : ℝ => ((k.factorial : ℝ)⁻¹) * (s - x) ^ k := by
      ext x; simp [div_eq_mul_inv, mul_comm]
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun u => u ^ k)]
    simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
    rw [zero_add, Nat.factorial_succ]
    push_cast
    field_simp
  | succ j ih =>
    let u : ℝ → ℝ := fun x => x ^ (j + 1) / ((j + 1).factorial : ℝ)
    let u' : ℝ → ℝ := fun x => x ^ j / (j.factorial : ℝ)
    let v : ℝ → ℝ := fun x => -((s - x) ^ (k + 1) / ((k + 1).factorial : ℝ))
    let v' : ℝ → ℝ := fun x => (s - x) ^ k / (k.factorial : ℝ)
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) s, HasDerivAt u (u' x) x := by
      intro x _
      have h := (hasDerivAt_pow (j + 1) x).div_const (((j + 1).factorial : ℝ))
      convert h using 1
      simp only [u', Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hf : ((j.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      push_cast at hj hf ⊢
      field_simp [hj, hf]
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) s, HasDerivAt v (v' x) x := by
      intro x _
      have hsub : HasDerivAt (fun t : ℝ => s - t) (-1) x := by
        have h := (hasDerivAt_const x s).sub (hasDerivAt_id x)
        simpa [Pi.sub_def] using h
      have hpow := (hsub.pow (k + 1)).div_const (((k + 1).factorial : ℝ))
      convert hpow.neg using 1
      simp only [v', Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hf : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      push_cast at hk hf ⊢
      field_simp [hk, hf]
    have hiu : IntervalIntegrable u' volume 0 s :=
      ((continuous_pow j).div_const _).intervalIntegrable 0 s
    have hiv : IntervalIntegrable v' volume 0 s :=
      (((continuous_const.sub continuous_id).pow k).div_const _).intervalIntegrable 0 s
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hiu hiv
    have hb : u s * v s - u 0 * v 0 = 0 := by
      simp [u, v]
    rw [hb, zero_sub] at hparts
    change ∫ x in (0 : ℝ)..s, u x * v' x = _
    rw [hparts]
    have hneg : ∫ x in (0 : ℝ)..s, u' x * v x =
        -(∫ x in (0 : ℝ)..s, u' x * ((s - x) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext x; simp [v]
    rw [hneg, neg_neg, ih (k + 1)]
    rw [show j + (k + 1) + 1 = j + 1 + k + 1 by omega]

private theorem integral_term_evalFact (j m : ℕ) (cs : List ℤ) (s : ℝ) :
    ∫ x in (0 : ℝ)..s, (x ^ j / (j.factorial : ℝ)) * evalFact m cs (s - x) =
      evalFact (j + m + 1) cs s := by
  induction cs generalizing m with
  | nil => simp [evalFact]
  | cons c cs ih =>
    have hc1 : IntervalIntegrable
        (fun x : ℝ => (x ^ j / (j.factorial : ℝ)) * ((c : ℝ) * (s - x) ^ m / (m.factorial : ℝ)))
        volume 0 s :=
      (((continuous_pow j).div_const _).mul
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow m)).div_const _)).intervalIntegrable 0 s
    have hc2 : IntervalIntegrable
        (fun x : ℝ => (x ^ j / (j.factorial : ℝ)) * evalFact (m + 1) cs (s - x))
        volume 0 s :=
      (((continuous_pow j).div_const _).mul
        ((evalFact_continuous (m + 1) cs).comp (continuous_const.sub continuous_id))).intervalIntegrable 0 s
    have hsplit : (fun x : ℝ => (x ^ j / (j.factorial : ℝ)) * evalFact m (c :: cs) (s - x)) =
        fun x : ℝ => (x ^ j / (j.factorial : ℝ)) * ((c : ℝ) * (s - x) ^ m / (m.factorial : ℝ)) +
          (x ^ j / (j.factorial : ℝ)) * evalFact (m + 1) cs (s - x) := by
      ext x; simp [evalFact, mul_add]
    rw [hsplit, intervalIntegral.integral_add hc1 hc2, ih (m + 1)]
    have hhead : ∫ x in (0 : ℝ)..s, (x ^ j / (j.factorial : ℝ)) * ((c : ℝ) * (s - x) ^ m / (m.factorial : ℝ)) =
        (c : ℝ) * (s ^ (j + m + 1) / ((j + m + 1).factorial : ℝ)) := by
      have hrw : (fun x : ℝ => (x ^ j / (j.factorial : ℝ)) * ((c : ℝ) * (s - x) ^ m / (m.factorial : ℝ))) =
          fun x : ℝ => (c : ℝ) * ((x ^ j / (j.factorial : ℝ)) * ((s - x) ^ m / (m.factorial : ℝ))) := by
        ext x; ring
      rw [hrw, intervalIntegral.integral_const_mul, beta_fact_integral]
    rw [hhead, evalFact, show j + (m + 1) + 1 = j + m + 1 + 1 by omega]
    ring

private theorem integral_evalFact_mul_aux (j m : ℕ) (as cs : List ℤ) (s : ℝ) :
    ∫ x in (0 : ℝ)..s, evalFact j as x * evalFact m cs (s - x) =
      evalFact (j + m + 1) (polyMul as cs) s := by
  induction as generalizing j with
  | nil => simp [evalFact, polyMul]
  | cons a as ih =>
    have hc1 : IntervalIntegrable
        (fun x : ℝ => ((a : ℝ) * x ^ j / (j.factorial : ℝ)) * evalFact m cs (s - x))
        volume 0 s :=
      ((((continuous_const.mul (continuous_pow j)).div_const _)).mul
        ((evalFact_continuous m cs).comp (continuous_const.sub continuous_id))).intervalIntegrable 0 s
    have hc2 : IntervalIntegrable
        (fun x : ℝ => evalFact (j + 1) as x * evalFact m cs (s - x))
        volume 0 s :=
      ((evalFact_continuous (j + 1) as).mul
        ((evalFact_continuous m cs).comp (continuous_const.sub continuous_id))).intervalIntegrable 0 s
    have hsplit : (fun x : ℝ => evalFact j (a :: as) x * evalFact m cs (s - x)) =
        fun x : ℝ => ((a : ℝ) * x ^ j / (j.factorial : ℝ)) * evalFact m cs (s - x) +
          evalFact (j + 1) as x * evalFact m cs (s - x) := by
      ext x; simp [evalFact, add_mul]
    rw [hsplit, intervalIntegral.integral_add hc1 hc2, ih (j + 1)]
    have hhead : ∫ x in (0 : ℝ)..s, ((a : ℝ) * x ^ j / (j.factorial : ℝ)) * evalFact m cs (s - x) =
        (a : ℝ) * evalFact (j + m + 1) cs s := by
      have hrw : (fun x : ℝ => ((a : ℝ) * x ^ j / (j.factorial : ℝ)) * evalFact m cs (s - x)) =
          fun x : ℝ => (a : ℝ) * ((x ^ j / (j.factorial : ℝ)) * evalFact m cs (s - x)) := by
        ext x; ring
      rw [hrw, intervalIntegral.integral_const_mul, integral_term_evalFact]
    rw [hhead, polyMul, evalFact_scaleAdd]
    simp only [evalFact, Int.cast_zero, zero_mul, zero_div, zero_add]
    rw [show j + 1 + m + 1 = j + m + 1 + 1 by omega]

theorem integral_evalFact_mul (m : ℕ) (as cs : List ℤ) (s : ℝ) :
    ∫ x in (0 : ℝ)..s, evalFact 0 as x * evalFact m cs (s - x) =
      evalFact (m + 1) (polyMul as cs) s := by
  simpa only [zero_add] using integral_evalFact_mul_aux 0 m as cs s

def factSumAux : ℕ → ℤ → List ℤ → ℤ
  | _, _, [] => 0
  | m, w, c :: cs => c * w + factSumAux (m - 1) (w * (m : ℤ)) cs

private theorem evalFact_append (m : ℕ) (xs ys : List ℤ) (x : ℝ) :
    evalFact m (xs ++ ys) x = evalFact m xs x + evalFact (m + xs.length) ys x := by
  induction xs generalizing m with
  | nil => simp [evalFact]
  | cons a xs ih =>
    simp only [List.cons_append, evalFact, ih, List.length_cons]
    rw [show m + 1 + xs.length = m + (xs.length + 1) by omega]
    ring

private theorem factSumAux_eq (top : ℕ) (rs : List ℤ) (m : ℕ) (w : ℤ)
    (hlen : rs.length ≤ m + 1)
    (hw : (w : ℝ) * (m.factorial : ℝ) = (top.factorial : ℝ)) :
    (factSumAux m w rs : ℝ) =
      (top.factorial : ℝ) * evalFact (m + 1 - rs.length) rs.reverse 1 := by
  induction rs generalizing m w with
  | nil => simp [factSumAux, evalFact]
  | cons c rs ih =>
    by_cases hm : m = 0
    · subst hm
      have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst hrs
      simp only [factSumAux, Int.cast_mul, List.reverse_cons, List.reverse_nil,
        List.nil_append, evalFact, one_pow, mul_one, List.length_singleton,
        Nat.add_sub_cancel, Nat.factorial_zero, Nat.cast_one, div_one, add_zero]
      simp only [Nat.factorial_zero, Nat.cast_one, mul_one] at hw
      rw [← hw, mul_comm]
    · have hfac : (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
        exact_mod_cast Nat.mul_factorial_pred hm
      have hw' : ((w * (m : ℤ) : ℤ) : ℝ) * ((m - 1).factorial : ℝ) = (top.factorial : ℝ) := by
        push_cast
        rw [mul_assoc, hfac, hw]
      have hlen' : rs.length ≤ (m - 1) + 1 := by simp only [List.length_cons] at hlen; omega
      have hih := ih (m - 1) (w * (m : ℤ)) hlen' hw'
      simp only [factSumAux, Int.cast_add, Int.cast_mul, hih, List.reverse_cons,
        evalFact_append, List.length_cons, List.length_reverse]
      have hidx1 : m + 1 - (rs.length + 1) = (m - 1) + 1 - rs.length := by omega
      have hidx2 : (m - 1) + 1 - rs.length + rs.length = m := by omega
      rw [hidx1, hidx2]
      simp only [evalFact, one_pow, mul_one, add_zero]
      rw [mul_add, ← hw]
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hmf]
      ring

theorem evalFact_cs7_eq :
    evalFact 6 cs7 1 = (factSumAux 83 1 cs7.reverse : ℝ) / ((83 : ℕ).factorial : ℝ) := by
  have hlen : cs7.reverse.length ≤ 83 + 1 := by decide
  have h := factSumAux_eq 83 cs7.reverse 83 1 hlen (by norm_num)
  have hrev : cs7.reverse.reverse = cs7 := List.reverse_reverse cs7
  have hclen : cs7.reverse.length = 78 := by decide
  rw [hrev, hclen] at h
  have h83 : ((83 : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 83)
  rw [eq_div_iff h83]
  simpa [mul_comm] using h.symm

def lhsCert : ℤ := 4 * 678273257 * 37 ^ 6 * factSumAux 83 1 cs7.reverse
def rhsCert : ℤ := 7 * 2 * 5040 * den ^ 7 * ((83 : ℕ).factorial : ℤ) * 1562

set_option maxRecDepth 8000 in
theorem cert_int_le : lhsCert ≤ rhsCert := by decide

theorem cert_real_le :
    (4 / 7 : ℝ) * ((678273257 / 100000000 : ℝ) / 2) *
      (((37 / 100 : ℝ) ^ 6 * ((100 / (den : ℝ)) ^ 7 * evalFact 6 cs7 1)) /
        ((7 : ℕ).factorial : ℝ)) ≤ 0.001562 := by
  rw [evalFact_cs7_eq]
  have hd : 0 < (den : ℝ) := by norm_num [den]
  have hf83 : 0 < ((83 : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 83)
  have h7 : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [h7]
  have hle : (lhsCert : ℝ) ≤ (rhsCert : ℝ) := by exact_mod_cast cert_int_le
  simp only [lhsCert, rhsCert, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat] at hle
  have hrew2 : (4 / 7 : ℝ) * ((678273257 / 100000000 : ℝ) / 2) *
      (((37 / 100 : ℝ) ^ 6 * ((100 / (den : ℝ)) ^ 7 *
        ((factSumAux 83 1 cs7.reverse : ℝ) / ((83 : ℕ).factorial : ℝ)))) / 5040) =
      (4 * 678273257 * 37 ^ 6 * (factSumAux 83 1 cs7.reverse : ℝ)) /
        (7 * 2 * 5040 * (den : ℝ) ^ 7 * ((83 : ℕ).factorial : ℝ) * 1000000) := by
    field_simp [hd.ne', hf83.ne']
    ring
  rw [hrew2, show (0.001562 : ℝ) = 1562 / 1000000 by norm_num]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ 1000000 by norm_num)]

end RoughCoarseSeven
