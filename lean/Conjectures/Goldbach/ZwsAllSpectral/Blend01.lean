import Conjectures.Goldbach.ZwsAllSpectral.Seed
import Conjectures.Goldbach.ZwsAll.BetaSharp
import Conjectures.Goldbach.ZwsAll.Batch10
import Conjectures.Goldbach.ZwsAll.Batch04
import Mathlib
import Conjectures.Goldbach.ZwsAll.Batch02

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatSpec -/
section
noncomputable section
namespace ChenLoghat
open Real Finset
open scoped Classical
def raw (N n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n * shape ((n:ℝ)/N)
def fee {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℝ :=
  if q=1 then 0.073 else if χ.Even then -0.433 else -0.309
def PrimitiveBound : Prop :=
  ∀ {q N : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
    SmoothingLimit.smoothlimit_grh → χ.IsPrimitive → 21 ≤ log N →
    ‖(∑ n ∈ range N, (raw N n : ℂ) * χ n) -
      (if q=1 then Complex.ofReal ((N:ℝ)/6) else 0)‖ ≤ √N * (0.4583*log q + fee χ)
end ChenLoghat
end
end

/- LoghatStar -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
set_option maxHeartbeats 1200000 in
def starWeight (N : ℕ) (E : Finset ℕ) (n : ℕ) : ℝ :=
  if n.minFac ∈ E then 0 else raw N n
set_option maxHeartbeats 1200000 in
theorem starWeight_pow (N : ℕ) (E : Finset ℕ) (hp : p.Prime)
    {k : ℕ} (hk : k ≠ 0) :
    ChenLoghat.starWeight N E (p^k) = if p ∈ E then 0 else raw N (p^k) := by
  rw [ChenLoghat.starWeight, Nat.pow_minFac hk, hp.minFac_eq]
set_option maxHeartbeats 1200000 in
theorem induced_star
    (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ E) (χ : DirichletCharacter ℂ d) :
    transform N (ChenLoghat.starWeight N E) χ =
      transform N (ChenLoghat.starWeight N E) χ.primitiveCharacter := by
  unfold transform
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime d
  · have hh : χ.primitiveCharacter n = χ n := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    rw [hh]
  suffices ChenLoghat.starWeight N E n = 0 by rw [this]; simp
  by_cases hp : IsPrimePow n
  · obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
    have hd : p ∣ d := by
      by_contra hn
      exact h ((hprime.coprime_iff_not_dvd.mpr hn).pow_left k)
    rw [ChenLoghat.starWeight_pow N E hprime hk.ne',ite_eq_left (he p hprime hd)]
  · simp [ChenLoghat.starWeight,raw,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
end ChenLoghat
end
end

/- LoghatChain -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows.Quadratic
open Real Finset
open ArithmeticFunction hiding log
open scoped Classical
variable {N n m p : ℕ}
lemma shape_cap (x : ℝ) : shape x ≤ 1 := by
  by_cases hz : shape x = 0
  · rw [hz]
    norm_num
  have ha := (shape_support hz).1
  have hb : 1/2 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hc := (div_le_iff₀ a_pos).mp ratio_le
  have hd : a ≤ 0.55 := by unfold a; linarith only [log_three_lt_d9]
  refine (mul_le_of_le_one_right (div_nonneg scale_pos.le (sqrt_nonneg x))
    (hat_le_one (log x - log xi))).trans ?_
  exact (div_le_one (by linarith : 0 < √x)).mpr (by linarith)
lemma raw_ge_zero (N n : ℕ) : 0 ≤ raw N n :=
  mul_nonneg vonMangoldt_nonneg (shape_nonneg _)
lemma raw_le_von (N n : ℕ) : raw N n ≤ vonMangoldt n :=
  mul_le_of_le_one_right vonMangoldt_nonneg (shape_cap _)
namespace Chain
def pieces (N p : ℕ) := (range N).filter (fun n => n.minFac = p ∧ raw N n ≠ 0)
lemma info (hn : 0 < N) (ht : n ∈ pieces N p) :
    n < N ∧ n.minFac = p ∧ IsPrimePow n ∧ N < 4*n ∧ 4*n < 3*N := by
  obtain ⟨hg,hm,he⟩ := mem_filter.mp ht
  have ha : IsPrimePow n := by
    by_contra h
    exact he (by simp [raw,vonMangoldt_eq_zero_iff.mpr h])
  have hb := shape_support (x:=(n:ℝ)/N) (fun h => he (by simp [raw,h]))
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)] at hb
  refine ⟨mem_range.mp hg,hm,ha,?_,?_⟩
  · exact_mod_cast (show (N:ℝ) < 4*n by linarith)
  · exact_mod_cast (show (4:ℝ)*n < 3*N by linarith)
lemma split_at_two (hn : 0 < N) (hp : p.Prime)
    (ht : n ∈ pieces N p) (hu : m ∈ pieces N p) (hlt : n < m) :
    p = 2 ∧ 2*n ≤ N ∧ N < 2*m := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := info hn ht
  obtain ⟨h₄,h₅,h₆,_,h₇⟩ := info hn hu
  have hf := h₂.minFac_pow_factorization_eq
  have hg := h₆.minFac_pow_factorization_eq
  rw [h₁] at hf
  rw [h₅] at hg
  have hmul : p*n ≤ m := calc
    p*n = p^(n.factorization p+1) := by rw [pow_succ,hf,mul_comm]
    _ ≤ p^m.factorization p := by
      apply pow_le_pow_right₀ hp.one_lt.le
      by_contra! h
      have := pow_le_pow_right₀ hp.one_lt.le (show m.factorization p ≤ n.factorization p by omega)
      rw [hf,hg] at this
      omega
    _ = m := hg
  have hsmall : p < 3 := by
    by_contra! ha
    have hh := (Nat.mul_le_mul_right n ha).trans hmul
    omega
  have he : p = 2 := by have := hp.two_le; omega
  rw [he] at hmul
  exact ⟨he,by omega,by omega⟩
lemma count (hn : 0 < N) (hp : p.Prime) :
    (pieces N p).card ≤ (if p = 2 then 2 else 1) := by
  let b : ℕ → ℕ := fun n => if p = 2 ∧ N < 2*n then 1 else 0
  rw [← card_range (if p = 2 then 2 else 1)]
  refine card_le_card_of_injOn b ?_ ?_
  · intro n _
    change b n ∈ range _
    rw [mem_range]
    unfold b
    split_ifs <;> omega
  have hstrict {u v : ℕ} (hu : u ∈ pieces N p) (hv : v ∈ pieces N p) (h : u < v) :
      b u < b v := by
    obtain ⟨he,h₁,h₂⟩ := split_at_two hn hp hu hv h
    simp [b,he,h₂,not_lt.mpr h₁]
  intro n hn' m hm' he
  rcases lt_trichotomy n m with h | h | h
  · exact ((hstrict hn' hm' h).ne he).elim
  · exact h
  · exact ((hstrict hm' hn' h).ne he.symm).elim
lemma cost (hn : 0 < N) (hp : p.Prime) :
    (∑ n ∈ range N, if n.minFac = p then raw N n else 0) ≤
      log p + (if p = 2 then log 2 else 0) := by
  calc
    _ = ∑ n ∈ pieces N p, raw N n := by
      rw [pieces,sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases h : raw N n = 0 <;> simp [h]
    _ ≤ ∑ _n ∈ pieces N p, log p := by
      apply sum_le_sum
      intro n ht
      obtain ⟨_,he,hm,_⟩ := info hn ht
      apply (raw_le_von N n).trans
      rw [vonMangoldt_apply,ite_eq_left hm,he]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hb := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (count hn hp))
        (log_natCast_nonneg p)
      by_cases h : p = 2 <;> simp [h] at hb ⊢ <;> linarith
lemma transform_cost {f : ℕ} (hn : 0 < N) (E : Finset ℕ) (he : ∀ p ∈ E, Nat.Prime p)
    (χ : DirichletCharacter ℂ f) :
    ‖transform N (ChenLoghat.starWeight N E) χ - transform N (raw N) χ‖ ≤
      (∑ p ∈ E, log p) + log 2 := by
  calc
    _ ≤ ∑ p ∈ E, ∑ n ∈ range N, if n.minFac = p then raw N n else 0 := by
      unfold transform
      rw [← sum_sub_distrib,sum_comm (s:=E)]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun n _ => ?_
      rw [sum_ite_eq,ChenLoghat.starWeight]
      by_cases h : n.minFac ∈ E
      · rw [ite_eq_left h,ite_eq_left h,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,norm_mul,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (raw_ge_zero N n)]
        exact mul_le_of_le_one_right (raw_ge_zero N n) (χ.norm_le_one _)
      · simp [h]
    _ ≤ ∑ p ∈ E, (log p + (if p = 2 then log 2 else 0)) :=
      sum_le_sum fun p h => cost hn (he p h)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq']
      split <;> linarith only [log_two_gt_d9]
end Chain
end ChenLoghat
end
end

/- LoghatPeak -/
section
noncomputable section
namespace ChenLoghat
open Real
lemma hat_sqrt {x : ℝ} (hx : 0 < x) :
    hat (log x - log xi) ≤ √x / √xi := by
  have hξ := xi_pos
  have ha := a_pos
  rcases le_total xi x with h | h
  · exact (hat_le_one _).trans
      ((one_le_div (Real.sqrt_pos.mpr hξ)).mpr (Real.sqrt_le_sqrt h))
  have hl : log x - log xi ≤ 0 := sub_nonpos.mpr (Real.log_le_log hx h)
  have hs := Real.log_le_sub_one_of_pos (show 0 < √x / √xi by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt hx.le,Real.log_sqrt hξ.le] at hs
  rw [hat,abs_of_nonpos hl]
  refine max_le (by positivity) ?_
  have ht : -(log x - log xi) ≤ -(log x - log xi) / a :=
    (le_div_iff₀ ha).mpr (mul_le_of_le_one_right (neg_nonneg.mpr hl) a_lt.le)
  linarith only [hl,hs,ht]
lemma shape_peak (x : ℝ) : shape x ≤ scale / √xi := by
  have hξ := xi_pos
  have hs := scale_pos
  by_cases he : shape x = 0
  · rw [he]
    positivity
  have hx : 0 < x := lt_trans (by norm_num) (shape_support he).1
  refine (mul_le_mul_of_nonneg_left (hat_sqrt hx) (by positivity : 0 ≤ scale / √x)).trans ?_
  exact le_of_eq (by field_simp)
lemma shape_le_697 (x : ℝ) : shape x ≤ 0.697 := by
  have hξ := xi_pos
  apply (shape_peak x).trans
  rw [div_le_iff₀ (by positivity)]
  have ha : a ≤ 0.549307 := by unfold a; linarith only [log_three_lt_d9]
  linarith only [ha,(div_le_iff₀ a_pos).mp ratio_le,xi_sqrt_bounds.1]
end ChenLoghat
end
end

/- LoghatSieve -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
set_option maxHeartbeats 1200000 in
def hS (N : ℕ) (z : ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ rows .first N z, if d ∣ N-p then ChenLoghat.weight N p else 0
set_option maxHeartbeats 1200000 in
lemma hS_nonneg (N : ℕ) (z : ℝ) (d : ℕ) : 0 ≤ hS N z d := by
  apply sum_nonneg
  intro p hp
  split
  · exact ChenLoghat.weight_nonneg N p
  · exact le_rfl
set_option maxHeartbeats 1200000 in
lemma hS_inactive (hd : ¬N.Coprime d) : hS N z d = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨ht,_,hc,_⟩ := mem_rows.mp hp
  rw [ite_eq_right]
  intro h
  apply hd
  change Nat.gcd N d = 1
  have he := Nat.dvd_sub (Nat.gcd_dvd_left N d) ((Nat.gcd_dvd_right N d).trans h)
  rw [Nat.sub_sub_self ht.le] at he
  apply Nat.eq_one_of_dvd_one
  rw [← hc.gcd_eq_one]
  exact Nat.dvd_gcd he (Nat.gcd_dvd_left N d)
end ChenLoghat
end
end

/- WideKernel -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Rows.Ordered
def kernel (b x : ℝ) := shape (1-x) * (1 - Cell.correction x / b)
theorem kernel_support {b x : ℝ} (hx : kernel b x ≠ 0) : 1/4 < x ∧ x < 3/4 := by
  have hs : shape (1-x) ≠ 0 := fun h => hx (by simp [kernel,h])
  obtain ⟨h₁,h₂⟩ := shape_support hs
  constructor <;> linarith
theorem correction_bounds {b x : ℝ} (hb : 25/12 ≤ b) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 1 - Cell.correction x / b ∧ 1 - Cell.correction x / b ≤ 1 := by
  have hb' : 0 < b := by linarith
  have hc : 0 ≤ Cell.correction x := by unfold Cell.correction; positivity
  refine ⟨sub_nonneg.mpr ((div_le_one hb').mpr ?_),
    sub_le_self _ (div_nonneg hc hb'.le)⟩
  unfold Cell.correction
  linarith [pow_le_one₀ hx hx' (n:=2),pow_le_one₀ hx hx' (n:=3),pow_le_one₀ hx hx' (n:=4)]
theorem kernel_nonneg {b : ℝ} (hb : 25/12 ≤ b) (x : ℝ) : 0 ≤ kernel b x := by
  by_cases he : kernel b x = 0
  · exact he.ge
  obtain ⟨h₁,h₂⟩ := kernel_support he
  exact mul_nonneg (shape_nonneg _)
    (correction_bounds hb (by linarith : 0 ≤ x) (by linarith)).1
theorem weight_le {N t : ℕ} {b : ℝ} (hb : 0 < b) (hl : log N ≤ b)
    (ht : t < N) (hp : t.Prime) :
    weight N t ≤ b * kernel b ((↑(N-t : ℕ) : ℝ) / N) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have htp : 0 < (t:ℝ) := by exact_mod_cast hp.pos
  let x : ℝ := (↑(N-t : ℕ) : ℝ) / N
  have h0 : 0 ≤ x := by unfold x; positivity
  have h1 : x < 1 := (div_lt_one hn).mpr (by
    exact_mod_cast (show N-t < N by have := hp.pos; omega))
  have he : 1-x = (t:ℝ)/N := by
    unfold x
    rw [Nat.cast_sub ht.le]
    field_simp
    ring
  have hlog := Cell.log_four h0 h1
  rw [he, log_div htp.ne' hn.ne'] at hlog
  have hh := mul_le_mul_of_nonneg_right
    (show log t ≤ b - Cell.correction x by linarith) (shape_nonneg (1-x))
  change log t * shape ((t:ℝ)/N) ≤ b * kernel b x
  rw [← he,kernel]
  exact hh.trans_eq (by field_simp)
theorem shape_continuous : Continuous shape := by
  have hh : shape = (fun x => scale / √(max (1/4) x) * hat (log (max (1/4) x)-log xi)) := by
    ext x
    by_cases h : 1/4 ≤ x
    · simp only [shape,max_eq_right h]
    have hx : shape x = 0 := by
      by_contra hn
      exact h (shape_support hn).1.le
    have hz : shape (1/4) = 0 := by
      by_contra hn
      exact (lt_irrefl _ (shape_support hn).1)
    rw [hx,max_eq_left (not_le.mp h).le]
    exact hz.symm
  rw [hh]
  have ht (x : ℝ) : 0 < max (1/4) x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact (continuous_const.div ((continuous_const.max continuous_id).sqrt)
    (fun x => (Real.sqrt_pos.mpr (ht x)).ne')).mul
    (hat_continuous.comp (((continuous_const.max continuous_id).log
      (fun x => (ht x).ne')).sub continuous_const))
theorem kernel_continuous (b : ℝ) : Continuous (kernel b) :=
  (shape_continuous.comp (continuous_const.sub continuous_id)).mul
    (by unfold Cell.correction; fun_prop)
end ChenLoghat.WindowWide
end
end

/- MatrixLocal -/
section
namespace Conjectures.Goldbach.ZwsMatrixAux
theorem kernel {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a)
    (b : ZMod N) (x y : ℝ) :
    (∑ χ : DirichletCharacter ℂ N,
      χ (-1) * ((x : ℂ) * star (χ a)) * star ((y : ℂ) * star (χ b))) =
    if a = -b then (N.totient : ℂ) * x * y else 0 := by
  classical
  have hs (χ : DirichletCharacter ℂ N) : star (χ a) = χ a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  calc
    _ = (∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ (-b)) * x * y := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hy : star (y : ℂ) = (y : ℂ) := Complex.conj_ofReal y
      rw [star_mul, star_star, hy, hs, ← neg_one_mul b, map_mul]
      ring
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
      split <;> simp
end Conjectures.Goldbach.ZwsMatrixAux
theorem Conjectures.Goldbach.ZwsMatrix : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let R := fun N : ℕ => ((I N).filter (fun p => p.Prime ∧ P (N-p))).card
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∀ (N : ℕ) [NeZero N],
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re = (N.totient : ℝ)*R N) := by
  classical
  intro P I R J D N hN W
  have main : (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)) =
      (N.totient : ℂ) * (R N : ℂ) := by
    change _ = (N.totient : ℂ) * (((I N).filter (fun p => p.Prime ∧ P (N-p))).card : ℂ)
    rw [← Finset.sum_boole, Finset.mul_sum]
    dsimp only [W]
    simp only [star_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpr, h1, h2, hc⟩ := Finset.mem_filter.mp hp
    have hlt := Finset.mem_range.mp hpr
    have hpos := NeZero.pos N
    have hr : N-p ∈ I N := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), by omega, by omega,
        (Nat.coprime_self_sub_left hlt.le).mpr hc⟩
    have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    rw [Finset.sum_comm]
    trans ∑ m ∈ I N, if m = N-p then (N.totient : ℂ) * J m * D p else 0
    · refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hmr, _, _, hmc⟩ := Finset.mem_filter.mp hm
      have hu := (ZMod.isUnit_iff_coprime m N).mpr hmc
      have he : ((m : ZMod N) = -(p : ZMod N)) ↔ m = N-p := by
        have ht : ((N-p : ℕ) : ZMod N) = -(p : ZMod N) := by
          rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub]
        rw [← ht]
        constructor
        · intro h
          simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hmr),
            ZMod.val_natCast_of_lt hrlt] using congrArg ZMod.val h
        · exact fun h => congrArg Nat.cast h
      rw [Conjectures.Goldbach.ZwsMatrixAux.kernel hu (p : ZMod N) (J m) (D p), if_congr he rfl rfl]
    · rw [Finset.sum_ite_eq', ite_eq_left hr]
      by_cases hp' : p.Prime <;> by_cases hP : P (N-p) <;> simp [J, D, hp', hP]
  rw [main]
  simp
end

/- MidLocal -/
section
namespace ChenMiddle
def size : ℕ := 100000
def stripe (d k : ℕ) : ℕ := ((1 <<< (d * k)) - 1) / ((1 <<< d) - 1)
def bits (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => f p ||| bits f ps
def erase (d : ℕ) : ℕ := stripe d (size / d + 1) <<< (2 * d)
def mask : ℕ :=
  ((1 <<< (size + 1)) - 1) ^^^ (3 ||| bits (fun d => erase (d + 2)) (List.range 315))
def target (l u : ℕ) : ℕ := stripe 2 ((u - l) / 2 + 1) <<< l
def cover (l u : ℕ) (ps : List ℕ) : Bool :=
  ps.all (fun p => decide (u ≤ 4 * p ∧ 2 * p < l) && mask.testBit p) &&
  ((bits (fun p => mask <<< p) ps &&& target l u) == target l u)
def check : ℕ → List (ℕ × List ℕ) → Bool
  | l, [] => decide (size < l)
  | l, (u, ps) :: xs =>
    decide (u % 2 = 0) && cover l u ps && check (u + 2) xs
def ranges : List (ℕ × List ℕ) :=
  [(98, [29, 31, 41]),
    (112, [29, 31, 47]),
    (116, [43]),
    (120, [47]),
    (124, [41, 43]),
    (140, [37, 47, 61]),
    (158, [41, 43, 61]),
    (180, [67, 59, 47]),
    (204, [89, 73, 53, 61, 67]),
    (230, [79, 59, 61, 83]),
    (348, [107, 103, 97, 89, 101, 109, 113]),
    (392, [109, 113, 163, 107, 127]),
    (590, [167, 151, 149, 157, 163, 173, 181, 191, 193]),
    (888, [227, 223, 229, 233, 241, 251, 257, 271, 263]),
    (1334, [443, 349, 337, 431, 373, 359, 379, 347, 353, 419, 367, 409, 439]),
    (2004, [509, 541, 577, 617, 613, 521, 601, 593, 643, 569, 523, 503, 607]),
    (3008, [997, 839, 983, 811, 821, 853, 919, 941, 883, 947, 757, 929, 769, 809]),
    (4514, [1471, 1439, 1487, 1483, 1459, 1493, 1447, 1301, 1319, 1213, 1451, 1399, 1489, 1181, 1153, 1187]),
    (6774, [2251, 2243, 2069, 2143, 2029, 1877, 2161, 2099, 2053, 2141, 1907, 2017, 1783, 2027, 1801, 1823, 1933]),
    (10164, [3319, 3323, 3041, 3067, 3299, 2713, 3001, 3347, 2953, 3119, 3271, 3023, 2749, 2777, 3019, 3167, 3181, 2789, 2579, 2659]),
    (15248, [4783, 4799, 3907, 4871, 4637, 4639, 4561, 4583, 4349, 4801, 4751, 4729, 3823, 4673, 4657, 4931, 4999, 4019, 3929, 4261, 3847]),
    (22874, [7043, 6781, 6569, 6619, 6607, 7151, 6043, 6827, 7523, 6133, 7549, 6551, 7589, 7321, 6857, 6079, 5801, 6163, 7177, 5879, 6917, 6229, 5843]),
    (34314, [11087, 11071, 9649, 10193, 9011, 8713, 10169, 9787, 11251, 10007, 9463, 10223, 9059, 11329, 9161, 8929, 10559, 9343, 11317, 9029, 8693, 8731, 9907, 8783]),
    (51474, [16931, 16927, 13513, 16349, 16067, 14629, 16231, 16253, 13687, 16229, 16069, 13553, 17053, 13877, 15749, 15091, 14753, 13267, 15901, 16217, 14479, 12923, 15823, 13619, 14407, 15971, 13003, 12899]),
    (77214, [25577, 25183, 24671, 19609, 25171, 24239, 24683, 20707, 20149, 20717, 25643, 25411, 22483, 20369, 21187, 23741, 19381, 24509, 23063, 25357, 22727, 20533, 20771, 20359, 23251, 21683, 22877, 22807, 19793, 19543, 19319]),
    (100000, [38299, 37607, 38281, 37853, 38459, 38317, 34841, 37663, 31081, 35447, 37447, 36251, 26479, 25169, 37123, 25913, 27527, 38149, 28859, 25117, 29851, 35111, 37517, 37633, 25943, 37159, 26021, 29173, 25031, 25087])]
theorem certificate : check 88 ranges = true := by decide +kernel
private theorem stripe_succ {d : ℕ} (hd : 0 < d) (k : ℕ) :
    stripe d (k + 1) = 2^d * stripe d k + 1 := by
  have hpos := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
  have formula (j : ℕ) :
      stripe d j = ∑ i ∈ Finset.range j, (2 ^ d : ℕ)^i := by
    simp only [stripe, Nat.shiftLeft_eq, Nat.one_mul, pow_mul]
    rw [← geom_sum_mul_of_one_le hpos.le j]
    exact Nat.mul_div_cancel _ (by omega)
  rw [formula, formula, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero]
private theorem stripe_bit {d j k : ℕ} (hd : 0 < d) (hj : j < k) :
    (stripe d k).testBit (d * j) = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [stripe_succ hd, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega : d ≠ 0))]
    cases j with
    | zero => simp [hd]
    | succ j =>
      rw [Nat.mul_succ, ite_eq_right (by omega), Nat.add_sub_cancel]
      exact ih (by omega)
private theorem mem_bits (f : ℕ → ℕ) (v : List ℕ) (n : ℕ) :
    (bits f v).testBit n = true ↔ ∃ p ∈ v, (f p).testBit n = true := by
  induction v with
  | nil => simp [bits]
  | cons a v ih =>
    simp [bits, Nat.testBit_or, ih, or_and_right, exists_or]
private theorem erase_multiple {p n : ℕ} (hp : 0 < p) (hn : n ≤ size)
    (hd : p ∣ n) (hlt : p < n) : (erase p).testBit n = true := by
  have hm := Nat.mul_div_cancel' hd
  have hg : 2 ≤ n / p := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p (by omega : n / p ≤ 1)
    rw [hm, Nat.mul_one] at hh
    omega
  have hs := Nat.mul_le_mul_left p hg
  rw [hm, Nat.mul_comm p 2] at hs
  have hsub : n - 2 * p = p * (n / p - 2) := by
    rw [Nat.mul_sub, hm, Nat.mul_comm p 2]
  rw [erase, Nat.testBit_shiftLeft, decide_eq_true hs, Bool.true_and, hsub]
  exact stripe_bit hp (by have := Nat.div_le_div_right (c := p) hn; omega)
private theorem prime_of_mask {n : ℕ} (hn : n ≤ size) (hb : mask.testBit n = true) :
    n.Prime := by
  have hu : ((1 <<< (size + 1)) - 1 : ℕ).testBit n = true := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [mask, Nat.testBit_xor, hu, Nat.testBit_or] at hb
  simp only [Bool.true_xor, Bool.not_eq_true', Bool.or_eq_false_iff] at hb
  obtain ⟨hsmall, hclear⟩ := hb
  have hmin : 2 ≤ n := by
    change (2^2 - 1 : ℕ).testBit n = false at hsmall
    rw [Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at hsmall
    omega
  by_contra hc
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hl := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  have hp2 := hp.two_le
  have hle : n.minFac ≤ 316 := by
    unfold size at hn
    by_contra! h
    nlinarith
  have hm : n.minFac < n := by nlinarith
  have hstrike := erase_multiple hp.pos hn (Nat.minFac_dvd n) hm
  have hhit : (bits (fun d => erase (d + 2)) (List.range 315)).testBit n = true := by
    apply (mem_bits _ _ _).mpr
    refine ⟨n.minFac - 2, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hp2]
    exact hstrike
  rw [hclear] at hhit
  contradiction
private theorem covers {l u N : ℕ} {ps : List ℕ} (hc : cover l u ps = true)
    (hl : l ≤ N) (hu : N ≤ u) (hN : N ≤ size) (he : N % 2 = 0) (hel : l % 2 = 0) :
    ∃ p : ℕ, N ≤ 4 * p ∧ 2 * p < N ∧ p.Prime ∧ (N-p).Prime := by
  have ht : (target l u).testBit N = true := by
    rw [target, Nat.testBit_shiftLeft, decide_eq_true hl, Bool.true_and,
      show N - l = 2 * ((N - l) / 2) by omega]
    exact stripe_bit (by decide) (by omega)
  simp only [cover, Bool.and_eq_true, beq_iff_eq] at hc
  have hk := congrArg (fun n : ℕ => n.testBit N) hc.2
  simp only [Nat.testBit_and, ht, Bool.and_true] at hk
  obtain ⟨p, hp, hv⟩ := (mem_bits _ _ _).mp hk
  have hw := List.all_eq_true.mp hc.1 p hp
  rw [Bool.and_eq_true, decide_eq_true_eq] at hw
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨p, by omega, by omega, prime_of_mask (by omega) hw.2, prime_of_mask (by omega) hv.2⟩
private theorem traverse {l N : ℕ} (xs : List (ℕ × List ℕ))
    (hc : check l xs = true) (hl : l ≤ N) (hu : N ≤ size)
    (he : N % 2 = 0) (hel : l % 2 = 0) :
    ∃ p : ℕ, N ≤ 4 * p ∧ 2 * p < N ∧ p.Prime ∧ (N-p).Prime := by
  induction xs generalizing l with
  | nil =>
    simp only [check, decide_eq_true_eq] at hc
    omega
  | cons a xs ih =>
    obtain ⟨u, ps⟩ := a
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases le_or_gt N u with h | h
    · exact covers hc.1.2 hl h hu he hel
    · exact ih hc.2 (by omega) (by omega)
theorem central_primes {N : ℕ} (hl : 88 ≤ N) (hu : N ≤ 100000) (he : Even N) :
    ∃ p : ℕ, N ≤ 4 * p ∧ 2 * p < N ∧ p.Prime ∧ (N-p).Prime :=
  traverse ranges certificate hl hu (Nat.even_iff.mp he) rfl
abbrev pair (m : ℕ) : Prop := m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r
def tiny (N p : ℕ) : Bool :=
  decide (N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ p.Coprime N ∧ p.Prime) &&
  (decide (N-p).Prime || (List.range N).any (fun q =>
    decide (q.Prime ∧ ((N-p)/q).Prime ∧ N-p = q * ((N-p)/q))))
theorem tiny_certificate :
    (List.range 40).all (fun i =>
      (List.range (8 + 2*i)).any (tiny (8 + 2*i))) = true := by decide +kernel
private theorem initial {N : ℕ} (hl : 8 ≤ N) (hu : N < 88) (he : Even N) :
    ∃ p : ℕ, p < N ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ p.Coprime N ∧ p.Prime ∧ pair (N-p) := by
  have he' := Nat.even_iff.mp he
  have hh := List.all_eq_true.mp tiny_certificate ((N-8)/2) (List.mem_range.mpr (by omega))
  rw [show 8 + 2 * ((N-8)/2) = N by omega] at hh
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp hh
  simp only [tiny, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true] at hq
  exact ⟨p, List.mem_range.mp hp, hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2,
    hq.2.imp_right (fun ⟨q, _, h⟩ => ⟨q, (N-p)/q, h⟩)⟩
noncomputable section
open scoped Classical
def middle (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ p.Coprime N)
def count (N : ℕ) : ℕ :=
  ((middle N).filter (fun p => p.Prime ∧ pair (N - p))).card
theorem finite_count {N : ℕ} (hl : 8 ≤ N) (hu : N ≤ 100000) (he : Even N) :
    0 < count N := by
  apply Finset.card_pos.mpr
  rcases lt_or_ge N 88 with h | h
  · obtain ⟨p, hp, h₁, h₂, h₃, hp', hq⟩ := initial hl h he
    exact ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, h₁, h₂, h₃⟩, hp', hq⟩⟩
  · obtain ⟨p, h₁, h₂, hp, hq⟩ := central_primes h hu he
    have hc := (Nat.coprime_primes hp hq).mpr (by omega)
    have hcp := (Nat.coprime_sub_self_right (by omega : p ≤ N)).mp hc
    exact ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h₁, by omega, hcp⟩, hp, Or.inl hq⟩⟩
def spectral (N : ℕ) [NeZero N] : ℝ :=
  let J := fun m : ℕ => if pair m then (1 : ℝ) else 0
  let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
  let W := fun (f : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
    ∑ m ∈ middle N, (f m : ℂ) * star (χ m)
  (∑ χ : DirichletCharacter ℂ N, χ (-1) * W J χ * star (W D χ)).re
theorem spectral_eq (N : ℕ) [NeZero N] :
    spectral N = (N.totient : ℝ) * (count N : ℝ) :=
  Conjectures.Goldbach.ZwsMatrix N
theorem spectral_pos_iff (N : ℕ) [NeZero N] : 0 < spectral N ↔ 0 < count N := by
  have hp : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  rw [spectral_eq, mul_pos_iff_of_pos_left hp, Nat.cast_pos]
theorem finite_spectral {N : ℕ} [NeZero N] (hl : 8 ≤ N) (hu : N ≤ 100000)
    (he : Even N) : 0 < spectral N :=
  (spectral_pos_iff N).mpr (finite_count hl hu he)
def AllSpectral : Prop := ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N → 0 < spectral N
def Positive : Prop := ∀ (N : ℕ) [NeZero N], 100000 < N → Even N → 0 < spectral N
def Effective : Prop := ∀ N : ℕ, 100000 < N → Even N →
  (N : ℝ) / (74 * Real.log N ^ 2) < (count N : ℝ)
theorem all_iff_positive : AllSpectral ↔ Positive := by
  constructor
  · intro h N _ hN he
    exact h N (by omega) he
  · intro h N _ hN he
    rcases le_or_gt N 100000 with h₁ | h₁
    · exact finite_spectral hN h₁ he
    · exact h N h₁ he
theorem positive_iff_count :
    Positive ↔ ∀ N : ℕ, 100000 < N → Even N → 0 < count N := by
  constructor
  · intro h N hN he
    let : NeZero N := ⟨by omega⟩
    exact (spectral_pos_iff N).mp (h N hN he)
  · intro h N _ hN he
    exact (spectral_pos_iff N).mpr (h N hN he)
theorem positive_of_effective (h : Effective) : Positive := by
  apply positive_iff_count.mpr
  intro N hN he
  have hp : (0 : ℝ) < count N := lt_of_le_of_lt (by positivity) (h N hN he)
  exact_mod_cast hp
theorem all_of_effective (h : Effective) : AllSpectral :=
  all_iff_positive.mpr (positive_of_effective h)
end
end ChenMiddle
end

/- LoghatNet -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
variable {I J : List ℕ} {c y : ℝ}
set_option maxHeartbeats 1200000 in
def hDebit (N : ℕ) (z y : ℝ) : ℝ :=
  (∑ q ∈ band N z y, hS N z q)/2 + (∑ q ∈ band N z y, hS N z (sq q))/2 +
  ∑ q ∈ outer N y, hS N z (sq q)
set_option maxHeartbeats 1200000 in
def hTriple (N : ℕ) (z y : ℝ) :=
  ∑ n ∈ rows .first N z, ChenLoghat.weight N n * triples y (N-n)/2
set_option maxHeartbeats 1200000 in
private def wins (N : ℕ) :=
  (ChenMiddle.middle N).filter fun n => n.Prime ∧ ChenMiddle.pair (N-n)
set_option maxHeartbeats 1200000 in
private lemma wins_mem (ht : n ∈ rows .first N z)
    (hw : ChenLoghat.weight N n ≠ 0) (hg : good (N-n)) : n ∈ wins N := by
  obtain ⟨hl,hp,hc,_⟩ := mem_rows.mp ht
  obtain ⟨h₁,h₂⟩ := weight_support hw
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,h₁.le,h₂.le,hc⟩,hp,?_⟩
  rcases good_imp hg with h|⟨p,q,hp,hq,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,q,hp,hq,h⟩
set_option maxHeartbeats 1200000 in
lemma sum_rows (N : ℕ) (z : ℝ) (s : Finset ℕ) (d : ℕ → ℕ) :
    (∑ q ∈ s, hS N z (d q)) =
    ∑ t ∈ rows .first N z, ChenLoghat.weight N t * hits s d (N-t) := by
  unfold hS hits
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_boole,mul_sum]
  simp
set_option maxHeartbeats 1200000 in
lemma debit_exact (N : ℕ) (z y : ℝ) : hDebit N z y =
    ∑ n ∈ rows .first N z,
      ChenLoghat.weight N n * (ordinary .first N z y (N-n):ℝ) / 2 := by
  have h := sum_rows N z (band N z y) id
  simp only [id_eq] at h
  rw [hDebit,h,sum_rows,sum_rows]
  simp only [ordinary,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,sum_div,←sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  ring
set_option maxHeartbeats 1200000 in
theorem net_count (hc : 1 ≤ z ∧ z ≤ y ∧ (N:ℝ) ≤ z*y^3) :
    hS N z 1 - hDebit N z y - hTriple N z y ≤
      (ChenMiddle.count N:ℝ) * (0.697*log N) := by
  have hL := log_natCast_nonneg N
  let r := rows .first N z
  calc
    _ ≤ ∑ n ∈ r, if n ∈ wins N then 0.697*log N else 0 := by
      rw [hS,debit_exact,hTriple,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_le_sum fun n h => ?_
      simp only [one_dvd,ite_true]
      have hw := ChenLoghat.weight_nonneg N n
      by_cases hu : n ∈ wins N
      · rw [ite_eq_left hu]
        have hc' : ChenLoghat.weight N n ≤ 0.697*log N := by
          obtain ⟨ht,hp,_⟩ := mem_rows.mp h
          rw [ChenLoghat.weight,mul_comm]
          exact mul_le_mul (shape_le_697 _) (log_le_log (by exact_mod_cast hp.pos)
            (Nat.cast_le.mpr ht.le)) (log_natCast_nonneg _) (by norm_num)
        apply le_trans _ hc'
        exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
      rw [ite_eq_right hu]
      by_cases h0 : ChenLoghat.weight N n = 0
      · simp [h0]
      have hh : 2 ≤ ordinary .first N z y (N-n) + extra .first y (N-n) := by
        by_contra! hbad
        exact hu (wins_mem h h0 (positive_row hc h hbad))
      simp only [extra,loss,reduceCtorEq,false_and,ite_false,add_zero] at hh
      have hh' : (2:ℝ) ≤ (ordinary .first N z y (N-n):ℝ) +
          (triples y (N-n):ℝ) := by exact_mod_cast hh
      linarith only [mul_le_mul_of_nonneg_left hh' hw]
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      have hs : r.filter (· ∈ wins N) ⊆ wins N := fun _ h => (mem_filter.mp h).2
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
set_option maxHeartbeats 1200000 in
theorem of_net {δ v : ℝ} (hn : 0 < N) (hL : 0 < log N)
    (hc : 1 ≤ z ∧ z ≤ y ∧ (N:ℝ) ≤ z*y^3)
    (hnet : δ * B .first N z ≤ hS N z 1 - hDebit N z y - hTriple N z y)
    (hd : 0 ≤ δ) (hv : v ≤ V N z)
    (hcost : 6*0.697 < 74*log N*(δ*v)) :
    (N:ℝ)/(74*log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := hnet.trans (net_count hc)
  rw [B] at h
  have hp : (0:ℝ) < N := by positivity
  rw [div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hcost hp,
    mul_le_mul_of_nonneg_right h hL.le,
    mul_le_mul_of_nonneg_right hv (mul_nonneg (mul_nonneg hp.le hL.le) hd)]
end ChenLoghat
end
end

/- LoghatSmaller -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
variable {I J : List ℕ} {c y : ℝ}
namespace Smaller
set_option maxHeartbeats 1200000 in
lemma peak_value : scale / √xi ≤ 0.6964 := by
  have hξ := xi_pos
  rw [div_le_iff₀ (by positivity)]
  have ha : a ≤ 0.549307 := by unfold a; linarith only [log_three_lt_d9]
  linarith only [ha,(div_le_iff₀ a_pos).mp ratio_le,xi_sqrt_bounds.1]
set_option maxHeartbeats 1200000 in
lemma xi_offset : log xi ≤ -0.836 := by
  rw [log_xi,a,show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  norm_num
  linarith only [log_three_lt_d9,log_two_gt_d9]
set_option maxHeartbeats 1200000 in
lemma peak_product {x L : ℝ} (hx : 0 < x) (hl : 2 ≤ L) (hh : 0 ≤ L + log x) :
    (L + log x) * shape x ≤ (L - 0.836) * 0.6964 := by
  have hx0 := xi_pos
  have hz := scale_pos
  have ha := a_pos
  rcases le_total x xi with ht|ht
  · have hu := (log_le_log hx ht).trans xi_offset
    exact mul_le_mul (by linarith only [hu]) ((shape_peak x).trans peak_value)
      (shape_nonneg _) (by linarith only [hl])
  let d := log x - log xi
  have hd : 0 ≤ d := sub_nonneg.mpr (log_le_log hx0 ht)
  have he : (L + log x) * hat d ≤ L - 0.836 := by
    unfold hat
    rw [abs_of_nonneg hd,mul_max_of_nonneg _ _ hh]
    apply max_le
    · rw [mul_zero]; linarith only [hl]
    rw [mul_sub,mul_one,←mul_div_assoc]
    have hn : d ≤ (L + log x) * d / a := by
      rw [le_div_iff₀ ha,mul_comm d]
      by_cases hc : L + log x < a
      · have hh' : -0.84 ≤ log xi := by
          rw [log_xi,ChenLoghat.a,show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
          norm_num
          linarith only [log_three_gt_d9, log_two_lt_d9]
        linarith only [hc,a_lt,hl,hh',log_le_log hx0 ht]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hc) hd
    unfold d at hn
    linarith only [hn,xi_offset]
  have hs : scale / √x ≤ 0.6964 :=
    (div_le_div_of_nonneg_left hz.le (Real.sqrt_pos.mpr hx0) (Real.sqrt_le_sqrt ht)).trans peak_value
  rw [shape,mul_left_comm,mul_comm (scale / √x)]
  exact mul_le_mul he hs (by positivity) (by linarith only [hl])
set_option maxHeartbeats 1200000 in
lemma tight_weight (hn : 0 < N) (hp : 0 < p) (hl : 2 ≤ log N) :
    ChenLoghat.weight N p ≤ (log N - 0.836) * 0.6964 := by
  have he : log N + log ((p:ℝ) / N) = log p := by
    rw [Real.log_div (by positivity) (by positivity)]; ring
  have hh := peak_product (x:=(p:ℝ)/N) (by positivity) hl (by rw [he];exact log_natCast_nonneg _)
  rw [he] at hh
  exact hh
set_option maxHeartbeats 1200000 in
private def wins (N : ℕ) :=
  (ChenMiddle.middle N).filter fun n => n.Prime ∧ ChenMiddle.pair (N-n)
set_option maxHeartbeats 1200000 in
private lemma wins_mem (ht : n ∈ rows .first N z)
    (hw : ChenLoghat.weight N n ≠ 0) (hg : good (N-n)) : n ∈ wins N := by
  obtain ⟨hl,hp,hc,_⟩ := mem_rows.mp ht
  obtain ⟨h₁,h₂⟩ := weight_support hw
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,h₁.le,h₂.le,hc⟩,hp,?_⟩
  rcases good_imp hg with h|⟨p,q,hp,hq,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,q,hp,hq,h⟩
set_option maxHeartbeats 1200000 in
theorem net_count {κ : ℝ} (hl : 2 ≤ log N) (hk : 0 ≤ κ)
    (hmax : (log N - 0.836) * 0.6964 ≤ κ*log N) (hc : 1 ≤ z ∧ z ≤ y ∧ (N:ℝ) ≤ z*y^3) :
    hS N z 1 - hDebit N z y - hTriple N z y ≤
      (ChenMiddle.count N:ℝ) * (κ*log N) := by
  have hL := log_natCast_nonneg N
  let r := rows .first N z
  calc
    _ ≤ ∑ n ∈ r, if n ∈ wins N then κ*log N else 0 := by
      rw [hS,debit_exact,hTriple,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_le_sum fun n h => ?_
      simp only [one_dvd,ite_true]
      have hw := ChenLoghat.weight_nonneg N n
      by_cases hu : n ∈ wins N
      · rw [ite_eq_left hu]
        have hc' : ChenLoghat.weight N n ≤ κ*log N := by
          obtain ⟨ht,hp,_⟩ := mem_rows.mp h
          exact (tight_weight (lt_of_lt_of_le hp.pos ht.le) hp.pos hl).trans hmax
        apply le_trans _ hc'
        exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
      rw [ite_eq_right hu]
      by_cases h0 : ChenLoghat.weight N n = 0
      · simp [h0]
      have hh : 2 ≤ ordinary .first N z y (N-n) + extra .first y (N-n) := by
        by_contra! hbad
        exact hu (wins_mem h h0 (positive_row hc h hbad))
      simp only [extra,loss,reduceCtorEq,false_and,ite_false,add_zero] at hh
      have hh' : (2:ℝ) ≤ (ordinary .first N z y (N-n):ℝ) +
          (triples y (N-n):ℝ) := by exact_mod_cast hh
      linarith only [mul_le_mul_of_nonneg_left hh' hw]
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      have hs : r.filter (· ∈ wins N) ⊆ wins N := fun _ h => (mem_filter.mp h).2
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
set_option maxHeartbeats 1200000 in
theorem of_net {δ v κ : ℝ} (hn : 0 < N) (hl : 2 ≤ log N) (hk : 0 ≤ κ)
    (hmax : (log N - 0.836) * 0.6964 ≤ κ*log N)
    (hc : 1 ≤ z ∧ z ≤ y ∧ (N:ℝ) ≤ z*y^3)
    (hnet : δ * B .first N z ≤ hS N z 1 - hDebit N z y - hTriple N z y)
    (hd : 0 ≤ δ) (hv : v ≤ V N z)
    (hcost : 6*κ < 74*log N*(δ*v)) :
    (N:ℝ)/(74*log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 0 < log N := by linarith only [hl]
  have h := hnet.trans (net_count hl hk hmax hc)
  rw [B] at h
  have hp : (0:ℝ) < N := by positivity
  rw [div_lt_iff₀ (by positivity)]
  by_contra! hfalse
  linarith only [mul_le_mul_of_nonneg_right hfalse hk, mul_lt_mul_of_pos_right hcost hp,
    mul_le_mul_of_nonneg_right h hL.le,
    mul_le_mul_of_nonneg_right hv (mul_nonneg (mul_nonneg hp.le hL.le) hd)]
end Smaller
end ChenLoghat
end
end

/- LoghatBlend -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
namespace Blend
open SpectralChen SpectralChen.Intervals
variable {y : ℝ} {G : ℕ → ℝ} {s t : ℕ}
set_option maxHeartbeats 1200000 in
structure Gate (G : ℕ → ℝ) (y : ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ G p
  bound : ∀ p, G p ≤ 1
  vanishes : ∀ p : ℕ, (p:ℝ) ≤ y → G p = 0
set_option maxHeartbeats 1200000 in
def pairCharge (G : ℕ → ℝ) : List ℕ → ℝ
  | [p,q,r] => G p * G q + G p * G r + G q * G r
  | _ => 0
set_option maxHeartbeats 1200000 in
def triangle (G : ℕ → ℝ) (m : ℕ) :=
  if Squarefree m then pairCharge G m.primeFactorsList else 0
set_option maxHeartbeats 1200000 in
def fee (G : ℕ → ℝ) (p m : ℕ) : ℝ :=
  (if p ∣ m then 1 - G p else 0) + (if sq p ∣ m then 1 + G p else 0)
set_option maxHeartbeats 1200000 in
def cost (N : ℕ) (z : ℝ) (G : ℕ → ℝ) (m : ℕ) :=
  ∑ p ∈ outer N z, fee G p m
namespace Gate
variable (g : Gate G y)
include g
set_option maxHeartbeats 1200000 in
lemma fee_nonneg (p m : ℕ) : 0 ≤ fee G p m := by
  exact add_nonneg (ite_nonneg (sub_nonneg.mpr (g.bound p)) le_rfl)
    (ite_nonneg (add_nonneg zero_le_one (g.nonneg p)) le_rfl)
set_option maxHeartbeats 1200000 in
lemma triangle_nonneg (m : ℕ) : 0 ≤ triangle G m := by
  unfold triangle
  refine ite_nonneg ?_ le_rfl
  unfold pairCharge
  split
  · exact add_nonneg (add_nonneg (mul_nonneg (g.nonneg _) (g.nonneg _))
      (mul_nonneg (g.nonneg _) (g.nonneg _))) (mul_nonneg (g.nonneg _) (g.nonneg _))
  · exact le_rfl
set_option maxHeartbeats 1200000 in
lemma cost_nonneg (N : ℕ) (z : ℝ) (m : ℕ) : 0 ≤ cost N z G m :=
  sum_nonneg fun _ _ => g.fee_nonneg _ _
set_option maxHeartbeats 1200000 in
lemma pair_bound (p q r : ℕ) :
    2 ≤ (1-G p) + (1-G q) + (1-G r) + pairCharge G [p,q,r] := by
  have hd := mul_nonneg (mul_nonneg (g.nonneg p) (g.nonneg q)) (g.nonneg r)
  have hc := mul_nonneg (mul_nonneg (sub_nonneg.mpr (g.bound p))
    (sub_nonneg.mpr (g.bound q))) (sub_nonneg.mpr (g.bound r))
  rw [pairCharge]
  linarith only [hd,hc]
set_option maxHeartbeats 1200000 in
lemma repeated_cost (h : t ∈ rows .first N z) (hs : ¬ Squarefree (N-t)) :
    2 ≤ cost N z G (N-t) := by
  obtain ⟨ht,hp,_,_,_,hr⟩ := mem_rows.mp h
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨q,hq,hd⟩ := hs
  have hq' : q ∣ N-t := dvd_trans (dvd_mul_right q q) hd
  have hm := hq.mem_primeFactors hq' (by omega : N-t ≠ 0)
  have hx := hp.pos
  have ho : q ∈ outer N z := mem_filter.mpr ⟨mem_range.mpr
    (lt_of_le_of_lt (Nat.le_of_mem_primeFactors hm) (by omega)), hq, hr q hm⟩
  have hh : sq q ∣ N-t := by simpa [SpectralChen.Intervals.Rows.sq,pow_two] using hd
  apply le_trans _ (single_le_sum (f:=fun p => fee G p (N-t))
    (fun p _ => g.fee_nonneg _ _) ho)
  rw [fee,ite_eq_left hq',ite_eq_left hh]
  linarith
set_option maxHeartbeats 1200000 in
lemma medium_cost (h : t ∈ rows .first N z) (hs : Squarefree (N-t)) :
    (medium y (N-t).primeFactorsList:ℝ) ≤ cost N z G (N-t) := by
  rw [← count_medium h hs,hits,←sum_boole]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun p => fee G p (N-t))
    (filter_subset (fun p : ℕ => (p:ℝ) ≤ y) (outer N z)) (fun p _ _ => g.fee_nonneg p _))
  refine sum_le_sum fun p hp => ?_
  have h₀ := g.vanishes p (mem_filter.mp hp).2
  simp only [id_eq,fee,h₀,sub_zero,add_zero]
  exact le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl)
set_option maxHeartbeats 1200000 in
lemma factor_fee (h : t ∈ rows .first N z) (hm : p ∈ (N-t).primeFactorsList) :
    p ∈ outer N z ∧ 1 - G p ≤ fee G p (N-t) := by
  obtain ⟨ht,hp,_,_,_,hr⟩ := mem_rows.mp h
  have h₁ := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hm
  have hx := hp.pos
  refine ⟨mem_filter.mpr ⟨mem_range.mpr
    (lt_of_le_of_lt (Nat.le_of_mem_primeFactors h₁) (by omega)),
    Nat.prime_of_mem_primeFactors h₁,hr p h₁⟩,?_⟩
  rw [fee,ite_eq_left (Nat.dvd_of_mem_primeFactors h₁)]
  exact le_add_of_nonneg_right (ite_nonneg (add_nonneg zero_le_one (g.nonneg _)) le_rfl)
set_option maxHeartbeats 1200000 in
lemma three_cost (h : t ∈ rows .first N z) (hs : Squarefree (N-t))
    (hl : (N-t).primeFactorsList.length = 3) :
    2 ≤ cost N z G (N-t) + triangle G (N-t) := by
  rw [triangle,ite_eq_left hs]
  have hj := hs.nodup_primeFactorsList
  have hf : ∀ p ∈ (N-t).primeFactorsList,
      p ∈ outer N z ∧ 1 - G p ≤ fee G p (N-t) := fun _ hp => g.factor_fee h hp
  generalize (N-t).primeFactorsList = l at hl hj hf ⊢
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c : ℕ, l = [a,b,c] := by
    cases l with
    | nil => simp at hl
    | cons a l =>
      cases l with
      | nil => simp at hl
      | cons b l =>
        cases l with
        | nil => simp at hl
        | cons c l =>
          have hz : l = [] := by simpa using hl
          exact ⟨a,b,c,by rw [hz]⟩
  refine (g.pair_bound a b c).trans (add_le_add ?_ le_rfl)
  have hsub : ({a,b,c}:Finset ℕ) ⊆ outer N z := by
    intro p hp
    exact (hf p (by simpa using hp)).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => g.fee_nonneg p (N-t)))
  simp only [List.nodup_cons,List.mem_cons,not_or] at hj
  have ha : a ∉ ({b,c}:Finset ℕ) := by simp [hj.1.1,hj.1.2]
  rw [sum_insert ha,sum_insert (by simpa using hj.2.1 : b ∉ ({c}:Finset ℕ)),sum_singleton]
  linarith only [(hf a (by simp)).2,(hf b (by simp)).2,(hf c (by simp)).2]
set_option maxHeartbeats 1200000 in
theorem row (hc : 1 ≤ z ∧ z ≤ y ∧ 3*(N:ℝ)/4 ≤ z*y^3)
    (h : t ∈ rows .first N z) (hw : ChenLoghat.weight N t ≠ 0) (hb : ¬good (N-t)) :
    2 ≤ cost N z G (N-t) + triangle G (N-t) := by
  by_cases hs : Squarefree (N-t)
  · by_cases h3 : (N-t).primeFactorsList.length = 3
    · exact g.three_cost h hs h3
    obtain ⟨ht,_,_,_,hx,hr⟩ := mem_rows.mp h
    have hm := hx (by decide)
    have hh : 4 ≤ (N-t).primeFactorsList.length := by
      by_contra! hn
      exact hb ⟨(partner_iff_length hm).mpr (by omega),hs⟩
    have hu : ((N-t:ℕ):ℝ) < z*y^3 := by
      apply lt_of_lt_of_le _ hc.2.2
      rw [Nat.cast_sub ht.le]
      linarith only [show (N:ℝ) < 4*t by exact_mod_cast (weight_support hw).1]
    have h4 := four_factors hc.1 hc.2.1 hm hu
      (fun p hp => (hr p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)).le) hh
    exact le_add_of_le_of_nonneg ((show (2:ℝ) ≤ medium y (N-t).primeFactorsList by
      exact_mod_cast h4).trans (g.medium_cost h hs)) (g.triangle_nonneg _)
  exact le_add_of_le_of_nonneg (g.repeated_cost h hs) (g.triangle_nonneg _)
end Gate
end Blend
end ChenLoghat
end
end

/- LoghatBlendNet -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
variable {I J : List ℕ} {c y : ℝ}
namespace Blend
set_option maxHeartbeats 1200000 in
def debit (N : ℕ) (z : ℝ) (G : ℕ → ℝ) : ℝ :=
  ∑ q ∈ outer N z, ((1-G q) * hS N z q + (1+G q) * hS N z (sq q))/2
set_option maxHeartbeats 1200000 in
def charge (N : ℕ) (z : ℝ) (G : ℕ → ℝ) :=
  ∑ n ∈ rows .first N z, ChenLoghat.weight N n * triangle G (N-n)/2
set_option maxHeartbeats 1200000 in
lemma debit_exact (N : ℕ) (z : ℝ) (G : ℕ → ℝ) :
    debit N z G =
    ∑ n ∈ rows .first N z, ChenLoghat.weight N n * cost N z G (N-n) / 2 := by
  unfold debit hS cost
  simp only [mul_sum,← sum_add_distrib,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun q _ => ?_
  unfold fee
  split_ifs <;> ring
set_option maxHeartbeats 1200000 in
private def wins (N : ℕ) :=
  (ChenMiddle.middle N).filter fun n => n.Prime ∧ ChenMiddle.pair (N-n)
set_option maxHeartbeats 1200000 in
private lemma wins_mem (ht : n ∈ rows .first N z)
    (hw : ChenLoghat.weight N n ≠ 0) (hg : good (N-n)) : n ∈ wins N := by
  obtain ⟨hl,hp,hc,_⟩ := mem_rows.mp ht
  obtain ⟨h₁,h₂⟩ := weight_support hw
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,h₁.le,h₂.le,hc⟩,hp,?_⟩
  rcases good_imp hg with h|⟨p,q,hp,hq,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,q,hp,hq,h⟩
variable {G : ℕ → ℝ}
set_option maxHeartbeats 1200000 in
theorem net_count (g : Gate G y) {κ : ℝ} (hl : 2 ≤ log N) (hk : 0 ≤ κ)
    (hmax : (log N - 0.836) * 0.6964 ≤ κ*log N) (hc : 1 ≤ z ∧ z ≤ y ∧ 3*(N:ℝ)/4 ≤ z*y^3) :
    hS N z 1 - debit N z G - charge N z G ≤
      (ChenMiddle.count N:ℝ) * (κ*log N) := by
  have hL := log_natCast_nonneg N
  let r := rows .first N z
  calc
    _ ≤ ∑ n ∈ r, if n ∈ wins N then κ*log N else 0 := by
      rw [hS,debit_exact,charge,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_le_sum fun n h => ?_
      simp only [one_dvd,ite_true]
      have hw := ChenLoghat.weight_nonneg N n
      have hc₀ := g.cost_nonneg N z (N-n)
      have ht₀ := g.triangle_nonneg (N-n)
      by_cases hu : n ∈ wins N
      · rw [ite_eq_left hu]
        have hc' : ChenLoghat.weight N n ≤ κ*log N := by
          obtain ⟨ht,hp,_⟩ := mem_rows.mp h
          exact (Smaller.tight_weight (lt_of_lt_of_le hp.pos ht.le) hp.pos hl).trans hmax
        apply le_trans _ hc'
        exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
      rw [ite_eq_right hu]
      by_cases h0 : ChenLoghat.weight N n = 0
      · simp [h0]
      have hh := g.row hc h h0 (fun hg => hu (wins_mem h h0 hg))
      linarith only [mul_le_mul_of_nonneg_left hh hw]
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      have hs : r.filter (· ∈ wins N) ⊆ wins N := fun _ h => (mem_filter.mp h).2
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
set_option maxHeartbeats 1200000 in
theorem of_net (g : Gate G y) {δ v κ : ℝ} (hn : 0 < N) (hl : 2 ≤ log N) (hk : 0 ≤ κ)
    (hmax : (log N - 0.836) * 0.6964 ≤ κ*log N)
    (hc : 1 ≤ z ∧ z ≤ y ∧ 3*(N:ℝ)/4 ≤ z*y^3)
    (hnet : δ * B .first N z ≤ hS N z 1 - debit N z G - charge N z G)
    (hd : 0 ≤ δ) (hv : v ≤ V N z)
    (hcost : 6*κ < 74*log N*(δ*v)) :
    (N:ℝ)/(74*log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 0 < log N := by linarith only [hl]
  have h := hnet.trans (net_count g hl hk hmax hc)
  rw [B] at h
  have hp : (0:ℝ) < N := by positivity
  rw [div_lt_iff₀ (by positivity)]
  by_contra! hfalse
  linarith only [mul_le_mul_of_nonneg_right hfalse hk, mul_lt_mul_of_pos_right hcost hp,
    mul_le_mul_of_nonneg_right h hL.le,
    mul_le_mul_of_nonneg_right hv (mul_nonneg (mul_nonneg hp.le hL.le) hd)]
end Blend
end ChenLoghat
end
end

/- LoghatBlendRamp -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
namespace Blend
open SpectralChen.Intervals.Rows.Ordered
variable {c : Cell} {Z v : ℝ} {r s t : ℕ}
set_option maxHeartbeats 1200000 in
def ramp (c : Cell) (p : ℕ) : ℝ :=
  max 0 (min 1 ((log p - c.Y + c.h) / c.h))
set_option maxHeartbeats 1200000 in
def shortPrimes (N : ℕ) (Z v : ℝ) : Finset ℕ :=
  (outer N (exp Z)).filter fun q : ℕ => log q ≤ v ∧ ¬ q ∣ N
set_option maxHeartbeats 1200000 in
lemma ramp_gate (c : Cell) (hc : 0 ≤ c.Y-c.h) : Gate (ramp c) (exp (c.Y-c.h)) where
  nonneg _ := le_max_left _ _
  bound _ := max_le zero_le_one (min_le_left _ _)
  vanishes p h := by
    unfold ramp
    apply max_eq_left
    apply le_trans (min_le_right _ _)
    apply div_nonpos_of_nonpos_of_nonneg _ c.hpos.le
    by_cases hp : 0 < p
    · linarith only [(log_le_iff_le_exp (by positivity : 0 < (p:ℝ))).mpr h]
    have h0 : p = 0 := by omega
    rw [h0,Nat.cast_zero,log_zero]
    linarith only [hc]
set_option maxHeartbeats 1200000 in
lemma ramp_live (h : ramp c q ≠ 0) :
    c.Y-c.h < log q := by
  by_contra! hn
  exact h (max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith only [hn]) c.hpos.le)))
set_option maxHeartbeats 1200000 in
lemma long_ramp (hp : q.Prime) (hl : c.Y-c.h < log q) (hu : log q ≤ c.U) :
    q ∈ c.long ∧ c.G (log q) = ramp c q := by
  have hh : log q < c.U+c.h := by linarith only [c.hpos,hu]
  have hv := (log_lt_iff_lt_exp (by exact_mod_cast hp.pos : 0 < (q:ℝ))).mp hh
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv.le)),hp,hl,hh⟩,?_⟩
  unfold ramp Cell.G
  rw [←min_assoc, min_eq_left ((min_le_left _ _).trans (show 1 ≤ (c.U - log q + c.h)/c.h from
    (le_div_iff₀ c.hpos).mpr (by linarith only [hu])))]
set_option maxHeartbeats 1200000 in
structure Region (c : Cell) (N : ℕ) (Z v : ℝ) : Prop where
  upper : log N ≤ c.b
  horizontal : c.Z ≤ Z - c.h + 0.287
  vertical : c.b - 0.287 - 2*(c.Y-c.h) ≤ v
  start : 0 ≤ c.Y-c.h
set_option maxHeartbeats 1200000 in
lemma log_cut (ht : t ∈ rows .first N z)
    (hw : ChenLoghat.weight N t ≠ 0) :
    log (↑(N-t:ℕ) : ℝ) ≤ log N - 0.287 := by
  obtain ⟨hl,hp,_⟩ := mem_rows.mp ht
  have hp' : 0 < (N:ℝ) := by exact_mod_cast hp.pos.trans hl
  have hh : (↑(N-t:ℕ):ℝ) ≤ 3*N/4 := by
    rw [Nat.cast_sub hl.le]
    linarith only [show (N:ℝ) < 4*t by exact_mod_cast (weight_support hw).1]
  have hn : (0:ℝ) < ↑(N-t:ℕ) := by exact_mod_cast (show 0 < N-t by omega)
  apply (log_le_log hn hh).trans
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) hp'.ne',
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  norm_num
  linarith only [Real.log_three_lt_d9,Real.log_two_gt_d9]
set_option maxHeartbeats 1200000 in
lemma Region.orders (h : Region c N Z v) (ht : t ∈ rows .first N (exp Z))
    (hw : ChenLoghat.weight N t ≠ 0) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (he : N-t = q*r*s) (hr₁ : ramp c r ≠ 0) (hs₁ : ramp c s ≠ 0) :
    q ∈ shortPrimes N Z v ∧ (r ∈ c.long ∧ c.G (log r) = ramp c r) ∧
      (s ∈ c.long ∧ c.G (log s) = ramp c s) := by
  obtain ⟨hlt, hp, hc, _, _, hz⟩ := mem_rows.mp ht
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast hs.pos
  have hdiv : q ∣ N-t := by rw [he,mul_assoc]; exact dvd_mul_right _ _
  have hcop := ((Nat.coprime_self_sub_left hlt.le).mpr hc).of_dvd_left hdiv
  have hn : ¬ q ∣ N := fun h => hq.ne_one (hcop.eq_one_of_dvd h)
  have hqz := hz q (hq.mem_primeFactors hdiv (by omega))
  have hZ := (lt_log_iff_exp_lt hq0).mpr hqz
  have hR := ramp_live hr₁
  have hS := ramp_live hs₁
  have hub : log q + log r + log s ≤ c.b - 0.287 := by
    rw [← log_mul hq0.ne' hr0.ne', ← log_mul (by positivity) hs0.ne']
    have h₀ := log_cut ht hw
    rw [he,Nat.cast_mul,Nat.cast_mul] at h₀
    linarith only [h₀,h.upper]
  have hqN : q < N := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdiv)
    (by have := hp.pos;omega)
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqN,hq,hqz⟩,
    by linarith only [hub,hR,hS,h.vertical],hn⟩,long_ramp hr hR ?_,long_ramp hs hS ?_⟩
  all_goals unfold Cell.U; linarith only [hub,hR,hS,hZ,h.horizontal]
end Blend
end ChenLoghat
end
end

/- LoghatBlendOrders -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
namespace Blend
open SpectralChen.Intervals.Rows.Ordered
variable {c : Cell} {Z v : ℝ} {r s t : ℕ}
set_option maxHeartbeats 1200000 in
def flow1 (c : Cell) (q : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ r ∈ c.long, ∑ s ∈ c.long, c.G (log r) * c.G (log s) * F (q*r*s)
set_option maxHeartbeats 1200000 in
def flow (c : Cell) (S : Finset ℕ) (F : ℕ → ℝ) :=
  ∑ q ∈ S, flow1 c q F
set_option maxHeartbeats 1200000 in
def select (n : ℕ) (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = n then F m else 0
set_option maxHeartbeats 1200000 in
lemma product_nonneg (c : Cell) {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) (q r s : ℕ) :
    0 ≤ c.G (log r) * c.G (log s) * F (q*r*s) :=
  mul_nonneg (mul_nonneg (c.G_bounds _).1 (c.G_bounds _).1) (hF _)
set_option maxHeartbeats 1200000 in
lemma flow1_nonneg (c : Cell) {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) (q : ℕ) :
    0 ≤ flow1 c q F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => product_nonneg c hF _ _ _
set_option maxHeartbeats 1200000 in
lemma select_nonneg {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) (n m : ℕ) :
    0 ≤ select n F m := ite_nonneg (hF _) le_rfl
set_option maxHeartbeats 1200000 in
lemma two_terms {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) (hm : r ∈ c.long) (hn : s ∈ c.long)
    (hrs : r ≠ s) (q : ℕ) :
    2 * (c.G (log r) * c.G (log s)) * F (q*r*s) ≤ flow1 c q F := by
  let f : ℕ → ℕ → ℝ := fun r s => c.G (log r) * c.G (log s) * F (q*r*s)
  have hp : ∀ u v, 0 ≤ f u v := product_nonneg c hF q
  have hsub : ({r,s} : Finset ℕ) ⊆ c.long := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have h1 : f r s ≤ ∑ u ∈ c.long, f r u := single_le_sum (fun u _ => hp r u) hn
  have h2 : f s r ≤ ∑ u ∈ c.long, f s u := single_le_sum (fun u _ => hp s u) hm
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun t => ∑ u ∈ c.long, f t u)
    hsub (fun t _ _ => sum_nonneg fun u _ => hp t u))
  rw [sum_pair hrs]
  refine le_trans ?_ (add_le_add h1 h2)
  unfold f
  rw [show q*s*r = q*r*s by ac_rfl]
  exact le_of_eq (by ring)
variable {K : ℕ → ℕ → ℝ}
set_option maxHeartbeats 1200000 in
def column (c : Cell) (S : Finset ℕ) (K : ℕ → ℕ → ℝ) (n q : ℕ) :=
  if q ∈ S then flow1 c q (select n (K q)) else 0
set_option maxHeartbeats 1200000 in
lemma column_nonneg {S : Finset ℕ} (hK : ∀ q ∈ S, ∀ m, 0 ≤ K q m) (n q : ℕ) :
    0 ≤ column c S K n q := by
  unfold column
  split
  · rename_i hq
    exact flow1_nonneg _ (select_nonneg (hK q hq) _) _
  exact le_rfl
set_option maxHeartbeats 1200000 in
lemma Region.two (h : Region c N Z v) (ht : t ∈ rows .first N (exp Z))
    (hw : ChenLoghat.weight N t ≠ 0) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (he : N-t = q*r*s) (hrs : r ≠ s)
    (hK : ∀ q ∈ shortPrimes N Z v, ∀ m, 0 ≤ K q m)
    (hF : ∀ q ∈ shortPrimes N Z v, ChenLoghat.weight N t / 4 ≤ K q (N-t)) :
    ChenLoghat.weight N t * (ramp c r * ramp c s) / 2 ≤
      column c (shortPrimes N Z v) K (N-t) q := by
  by_cases hr₁ : ramp c r = 0
  · rw [hr₁,zero_mul,mul_zero,zero_div]
    exact column_nonneg hK _ _
  by_cases hs₁ : ramp c s = 0
  · rw [hs₁,mul_zero,mul_zero,zero_div]
    exact column_nonneg hK _ _
  obtain ⟨hm,⟨hr₂,hr₃⟩,hs₂,hs₃⟩ := h.orders ht hw hq hr hs he hr₁ hs₁
  rw [column,ite_eq_left hm]
  apply le_trans _ (two_terms (select_nonneg (hK q hm) (N-t)) hr₂ hs₂ hrs q)
  rw [hr₃,hs₃,←he,select,ite_eq_left rfl]
  have g := ramp_gate c h.start
  linarith only [mul_le_mul_of_nonneg_left (hF q hm)
    (mul_nonneg (g.nonneg r) (g.nonneg s))]
end Blend
end ChenLoghat
end
end

/- LoghatBlendFlow -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
namespace Blend
open SpectralChen.Intervals.Rows.Ordered
variable {c : Cell} {Z v : ℝ} {r s t : ℕ}
variable {K : ℕ → ℕ → ℝ}
set_option maxHeartbeats 1200000 in
private lemma vanishing (G : ℕ → ℝ) (l : List ℕ) (h : l.length ≠ 3) : pairCharge G l = 0 := by
  unfold pairCharge
  split
  · simp at h
  exact rfl
set_option maxHeartbeats 1200000 in
private lemma column_sum {S : Finset ℕ} (hK : ∀ q ∈ S, ∀ m, 0 ≤ K q m)
    (n : ℕ) (hqr : q < r) (hrs : r < s) :
    column c S K n q + column c S K n r + column c S K n s ≤
      ∑ p ∈ S, flow1 c p (select n (K p)) := by
  let U := ({q,r,s}:Finset ℕ)
  have h₁ : ∑ p ∈ U, column c S K n p ≤ ∑ p ∈ U ∪ S, column c S K n p :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ => column_nonneg hK n p)
  have h₂ : ∑ p ∈ U ∪ S, column c S K n p = ∑ p ∈ S, flow1 c p (select n (K p)) := by
    simp only [column,← sum_filter]
    rw [show (U ∪ S).filter (· ∈ S) = S by ext i;simp]
  rw [← h₂]
  apply le_trans _ h₁
  have hq : q ∉ ({r,s}:Finset ℕ) := by simp [hqr.ne,(hqr.trans hrs).ne]
  unfold U
  rw [sum_insert hq,sum_pair hrs.ne,add_assoc]
set_option maxHeartbeats 1200000 in
lemma Region.fiber (h : Region c N Z v) (ht : t ∈ rows .first N (exp Z))
    (hK : ∀ q ∈ shortPrimes N Z v, ∀ m, 0 ≤ K q m)
    (hF : ∀ q ∈ shortPrimes N Z v, ChenLoghat.weight N t ≠ 0 →
      ChenLoghat.weight N t / 4 ≤ K q (N-t)) :
    ChenLoghat.weight N t * triangle (ramp c) (N-t) / 2 ≤
      ∑ q ∈ shortPrimes N Z v, flow1 c q (select (N-t) (K q)) := by
  have hp : 0 ≤ ∑ q ∈ shortPrimes N Z v, flow1 c q (select (N-t) (K q)) :=
    sum_nonneg fun q hq => flow1_nonneg _ (select_nonneg (hK q hq) _) _
  by_cases hw : ChenLoghat.weight N t = 0
  · rw [hw,zero_mul,zero_div]; exact hp
  unfold triangle
  by_cases hs : Squarefree (N-t)
  · rw [ite_eq_left hs]
    by_cases hl : (N-t).primeFactorsList.length = 3
    · obtain ⟨p,q,r,h₃⟩ := triple_iff.mp ⟨hs,hl⟩
      rw [h₃.factors,pairCharge]
      obtain ⟨hp,hq,hr,hpq,hqr,he⟩ := h₃
      have hh := fun u hu => hF u hu hw
      refine le_trans ?_ (column_sum hK (N-t) hpq hqr)
      have h₁ := h.two ht hw hp hq hr he hqr.ne hK hh
      have h₂ := h.two ht hw hq hp hr (by rw [he];ac_rfl) (hpq.trans hqr).ne hK hh
      have h₃ := h.two ht hw hr hp hq (by rw [he];ac_rfl) hpq.ne hK hh
      linarith only [h₁,h₂,h₃]
    rw [vanishing _ _ hl,mul_zero,zero_div]
    exact hp
  rw [ite_eq_right hs,mul_zero,zero_div]
  exact hp
set_option maxHeartbeats 1200000 in
private lemma select_sum (N : ℕ) (z : ℝ) (m : ℕ) {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) :
    (∑ t ∈ rows .first N z, select (N-t) F m) ≤ F m := by
  calc
    _ ≤ ∑ t ∈ rows .first N z, if t = N-m then F m else 0 := by
      refine sum_le_sum fun t ht => ?_
      have ht' := (mem_rows.mp ht).1
      unfold select
      split
      · rename_i h
        rw [ite_eq_left (show t = N-m by omega)]
      exact ite_nonneg (hF _) le_rfl
    _ ≤ _ := by
      rw [sum_ite_eq']
      split
      · exact le_rfl
      exact hF _
set_option maxHeartbeats 1200000 in
lemma flow1_sum (c : Cell) (N q : ℕ) (z : ℝ) {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) :
    ∑ t ∈ rows .first N z, flow1 c q (select (N-t) F) ≤ flow1 c q F := by
  unfold flow1
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (select_sum N z _ hF)
    (mul_nonneg (c.G_bounds _).1 (c.G_bounds _).1)
set_option maxHeartbeats 1200000 in
theorem Region.mixed (h : Region c N Z v)
    (hK : ∀ q ∈ shortPrimes N Z v, ∀ m, 0 ≤ K q m)
    (hF : ∀ t ∈ rows .first N (exp Z), ∀ q ∈ shortPrimes N Z v,
      ChenLoghat.weight N t ≠ 0 → ChenLoghat.weight N t / 4 ≤ K q (N-t)) :
    charge N (exp Z) (ramp c) ≤ ∑ q ∈ shortPrimes N Z v, flow1 c q (K q) := by
  unfold charge
  apply le_trans (sum_le_sum fun t ht => h.fiber ht hK (hF t ht))
  rw [sum_comm]
  exact sum_le_sum fun q hq => flow1_sum c N q (exp Z) (hK q hq)
end Blend
end ChenLoghat
end
end

/- LoghatBlendTest -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
namespace Blend
open SpectralChen.Intervals.Rows.Ordered
variable {c : Cell} {Z v : ℝ} {r s t : ℕ}
set_option maxHeartbeats 1200000 in
def wing (N : ℕ) (Z w v : ℝ) :=
  (shortPrimes N Z v).filter fun q : ℕ => w < log q
set_option maxHeartbeats 1200000 in
def shadow (c : Cell) (N : ℕ) (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  c.b / 4 * WindowWide.kernel c.b ((m:ℝ) / N) * F m
set_option maxHeartbeats 1200000 in
def moment (c : Cell) (N : ℕ) (S : Finset ℕ) (F : ℕ → ℝ) :=
  ∑ q ∈ S, flow1 c q (shadow c N F)
set_option maxHeartbeats 1200000 in
lemma moment_eq (c : Cell) (N : ℕ) (S : Finset ℕ) (F : ℕ → ℝ) :
    moment c N S F = c.b / 4 * flow c S
        (fun m => WindowWide.kernel c.b ((m:ℝ)/N) * F m) := by
  simp only [moment,flow,flow1,shadow,mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  ring
variable {F H : ℕ → ℝ} {w : ℝ}
set_option maxHeartbeats 1200000 in
lemma shadow_nonneg (hF : ∀ u, 0 ≤ F u) (c : Cell) (N m : ℕ) :
    0 ≤ shadow c N F m :=
  mul_nonneg (mul_nonneg (div_nonneg c.bpos.le (by norm_num))
    (WindowWide.kernel_nonneg c.bmin.le _)) (hF m)
set_option maxHeartbeats 1200000 in
def Target (N : ℕ) (z : ℝ) (F : ℕ → ℝ) : Prop :=
  (∀ u, 0 ≤ F u) ∧ ∀ t ∈ rows .first N z, N < 4*t → 1 ≤ F (N-t)
set_option maxHeartbeats 1200000 in
lemma Target.shadow_bound (h : Target N z F) (hb : log N ≤ c.b)
    (ht : t ∈ rows .first N z) (hw : ChenLoghat.weight N t ≠ 0) :
    ChenLoghat.weight N t / 4 ≤ shadow c N F (N-t) := by
  obtain ⟨hl,hp,_⟩ := mem_rows.mp ht
  have h0 := WindowWide.kernel_nonneg c.bmin.le ((↑(N-t:ℕ):ℝ)/N)
  unfold shadow
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg (div_nonneg c.bpos.le (by norm_num)) h0) (h.2 t ht (weight_support hw).1))
  linarith only [WindowWide.weight_le c.bpos hb hl hp]
set_option maxHeartbeats 1200000 in
theorem Region.test (h : Region c N Z v) (hF : Target N (exp Z) F) :
    charge N (exp Z) (ramp c) ≤ moment c N (shortPrimes N Z v) F :=
  h.mixed (K:= fun _ => shadow c N F) (fun _ _ => shadow_nonneg hF.1 c N)
    (fun _ ht _ _ hw => hF.shadow_bound h.upper ht hw)
set_option maxHeartbeats 1200000 in
theorem Region.split_test (h : Region c N Z v) (hF : Target N (exp Z) F)
    (hH : Target N (exp Z) H) (hw : w ≤ v) :
    charge N (exp Z) (ramp c) ≤ moment c N (shortPrimes N Z w) F +
      moment c N (wing N Z w v) H := by
  let K : ℕ → ℕ → ℝ := fun q => if log q ≤ w then shadow c N F else shadow c N H
  have hk : ∀ q ∈ shortPrimes N Z v, ∀ m, 0 ≤ K q m := by
    intro q _ m
    unfold K
    split
    · exact shadow_nonneg hF.1 _ _ _
    exact shadow_nonneg hH.1 _ _ _
  have hf : ∀ t ∈ rows .first N (exp Z), ∀ q ∈ shortPrimes N Z v,
      ChenLoghat.weight N t ≠ 0 → ChenLoghat.weight N t / 4 ≤ K q (N-t) := by
    intro t ht q _ hu
    unfold K
    split
    · exact hF.shadow_bound h.upper ht hu
    exact hH.shadow_bound h.upper ht hu
  apply le_of_le_of_eq (h.mixed hk hf)
  have hs : (shortPrimes N Z v).filter (fun q : ℕ => log q ≤ w) = shortPrimes N Z w := by
    ext q
    simp only [shortPrimes,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,h.2.1.trans hw,h.2.2⟩,h.2.1⟩⟩
  unfold moment wing
  rw [←hs,sum_filter,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold K
  by_cases he : log q ≤ w
  · simp [he,not_lt.mpr he]
  simp [he,lt_of_not_ge he]
set_option maxHeartbeats 1200000 in
lemma avoid_target (hD : 4*v ≤ N) (z : ℝ) : Target N z (Cell.avoid N v) := by
  constructor
  · intro u
    exact ite_nonneg zero_le_one le_rfl
  intro t ht hlt
  obtain ⟨hl,hp,_⟩ := mem_rows.mp ht
  have hN : (N:ℝ) < 4*t := by exact_mod_cast hlt
  rw [Cell.avoid,ite_eq_left (Cell.no_hit hp hl.le (by linarith only [hN,hD] : v < (t:ℝ)))]
end Blend
end ChenLoghat
end
end
