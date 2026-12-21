import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.RoughUniformSelbergDenominator
import Conjectures.Goldbach.RoughMixedMarkedForm
noncomputable section
namespace Leak
open Finset
open scoped Classical
def C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
def D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
def Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
def c := fun N R d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
def R := fun (N : ℕ) (u : ℝ) => ⌊(N:ℝ)^u⌋₊
def B := fun (N r p : ℕ) =>
      ∑ d ∈ D N r, ∑ e ∈ D N r, c N r d*c N r e / ((Nat.lcm (Nat.lcm d e) p).totient:ℝ)
def Den : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    let B := 1 + Real.log (Real.log N)
    S N ≤ c * B ∧ ∀ T : ℕ, 1 ≤ T → T ≤ N →
      |Z N T - Real.log T / S N| ≤ c * B^2
def P (η : ℝ) (N : ℕ) := (Icc 2 ⌊(N:ℝ)^η⌋₊).filter (fun p : ℕ =>
            p.Prime ∧ ¬p ∣ N ∧ (p:ℝ)<(N:ℝ)^η)
def tailW (N r p : ℕ) := ∑ l ∈ (D N r).filter (fun l => ¬p ∣ l ∧ r < p*l), (ψ l)⁻¹
def G (N : ℕ) := 1 + Real.log (Real.log N)
private lemma oeCPos : 0 < C := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1)^2 else 0
  have hs : Summable f := by
    have h := (Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)).mul_left 4
    refine h.of_nonneg_of_le ?_ ?_
    · intro p
      unfold f
      split <;> positivity
    · intro p
      unfold f
      split
      · next hp =>
          have h2 : 2 < (p : ℝ) := by exact_mod_cast hp.2
          have h1 : 0 < (p : ℝ) - 1 := by linarith
          have h0 : 0 < (p : ℝ) := by linarith
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg ((p : ℝ) - 2)]
      · positivity
  have hp : ∀ p, 0 < 1 + -f p := by
    intro p
    unfold f
    split
    · next hp =>
        have h2 : 2 < (p : ℝ) := by exact_mod_cast hp.2
        have hsq : 1 < ((p : ℝ) - 1)^2 := by nlinarith
        rw [← sub_eq_add_neg, sub_pos]
        exact (div_lt_one (by linarith)).mpr hsq
    · simp
  have heq : C = ∏' p : ℕ, (1 + -f p) := by
    unfold C
    congr 1
    funext p
    unfold f
    split <;> simp [sub_eq_add_neg]
  rw [heq, ← Real.rexp_tsum_eq_tprod hp (Real.summable_log_one_add_of_summable hs.neg)]
  exact Real.exp_pos _

lemma sPos (N : ℕ) : 0 < S N := by
  unfold S
  refine mul_pos (mul_pos (by norm_num) oeCPos) (Finset.prod_pos ?_)
  intro p hp
  have h2 : 2 < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

lemma mertensAux : ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x → ∀ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ p ≤ x) →
    (∑ p ∈ s, Real.log p / (p:ℝ)) ≤ Real.log x + C := by
  refine ⟨Real.log 4, Real.log_pos (by norm_num), ?_⟩
  intro x hx s hs
  have hlog (p : ℕ) (hp : p.Prime) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have ht : (∑ p ∈ s, Real.log p) ≤ Real.log 4 * x := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (x := (x:ℝ)) (by positivity))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => Nat.mem_primesLE.mpr (hs p hp).symm)
      (fun p hp _ => hlog p (Nat.prime_of_mem_primesLE hp))
  have hl : (∑ p ∈ s, (x.factorial.factorization p : ℝ) * Real.log p) ≤
      (x:ℝ) * Real.log x := by
    calc
      _ ≤ Real.log (x.factorial:ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          obtain ⟨h,le⟩ := hs p hp
          exact Nat.mem_primeFactors.mpr ⟨h,Nat.dvd_factorial h.pos le,Nat.factorial_ne_zero _⟩
        · intro p hp _
          exact mul_nonneg (by positivity) (hlog p (Nat.mem_primeFactors.mp hp).1)
      _ ≤ Real.log ((x:ℝ)^x) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow x)
      _ = _ := Real.log_pow _ _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < x by positivity)
  rw [Finset.mul_sum, mul_add, mul_comm (x:ℝ) (Real.log 4)]
  refine le_trans ?_ (add_le_add hl ht)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have h := (hs p hp).1
  have hp0 := h.pos
  have hf : x / p ≤ x.factorial.factorization p := by
    rw [Nat.factorization_factorial h (show Nat.log p x < Nat.log p x + 2 by omega)]
    simpa using Finset.single_le_sum (f := fun i => x / p ^ i) (s := Finset.Ico 1 (Nat.log p x + 2))
      (fun _ _ => Nat.zero_le _) (show 1 ∈ Finset.Ico 1 (Nat.log p x + 2) by simp)
  have hh : (x:ℝ) / p ≤ (x.factorial.factorization p : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
    have h₁ := Nat.mod_add_div x p
    have h₂ := Nat.mod_lt x hp0
    have h₃ := Nat.mul_le_mul_left p hf
    exact_mod_cast (show x ≤ (x.factorial.factorization p + 1) * p by
      rw [add_mul, one_mul, mul_comm _ p]; omega)
  rw [← add_one_mul]
  calc
    _ = (x:ℝ) / p * Real.log p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (hlog p h)
private lemma oeGap (p : ℕ) (hp : Nat.Prime p) :
    Real.log p / ((p:ℝ)-1) ≤ Real.log p / (p:ℝ) + 4 * (p:ℝ)^((-3:ℝ)/2) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have hlog := Real.log_le_rpow_div h0.le (by norm_num : (0:ℝ) < 1/2)
  have hpw : (p:ℝ)^((-3:ℝ)/2) = (p:ℝ) ^ ((1:ℝ)/2) / (p:ℝ)^2 := by
    rw [← Real.rpow_sub_natCast h0.ne']
    norm_num
  rw [hpw]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp2 (Real.rpow_nonneg h0.le ((1:ℝ)/2)),
    mul_le_mul_of_nonneg_right hlog h0.le]


lemma mertens : ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x → ∀ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ p ≤ x) →
    (∑ p ∈ s, Real.log p / ((p:ℝ)-1)) ≤ Real.log x + C := by
  obtain ⟨c,hc,H⟩ := mertensAux
  let b := fun p : ℕ => 4 * (p:ℝ)^((-3:ℝ)/2)
  have hb : Summable b := (Real.summable_nat_rpow.mpr
    (by norm_num : (-3:ℝ)/2 < -1)).mul_left 4
  have h0 : ∀ p : ℕ, 0 ≤ b p := by intro p; unfold b; positivity
  refine ⟨c + ∑' p, b p, add_pos_of_pos_of_nonneg hc (tsum_nonneg h0), ?_⟩
  intro x hx s hs
  calc
    _ ≤ ∑ p ∈ s, (Real.log p / (p:ℝ) + b p) := sum_le_sum fun p hp => oeGap p (hs p hp).1
    _ = (∑ p ∈ s, Real.log p / (p:ℝ)) + ∑ p ∈ s, b p := sum_add_distrib
    _ ≤ (Real.log x + c) + ∑' p, b p := add_le_add (H x hx s hs)
        (hb.sum_le_tsum s (fun p _ => h0 p))
    _ = _ := by ring

lemma recips : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ≤ N) → (∑ p ∈ s, 1 / ((p:ℝ)-1)) ≤ C * Real.sqrt (Real.log N) := by
  obtain ⟨c,hc,hm⟩ := mertens
  refine ⟨3*(1+c), by positivity, ?_⟩
  intro N hN s hs
  let L := Real.sqrt (Real.log N)
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < N)).mpr (by linarith [Real.exp_one_lt_d9])
  have hL : 1 ≤ L := by simpa [L] using Real.sqrt_le_sqrt hl
  have hL2 : L ^ 2 = Real.log N := Real.sq_sqrt (by linarith)
  have hLp : 0 < L := by linarith
  let x := ⌊Real.exp L⌋₊
  have hx : 2 ≤ x := Nat.le_floor (by
    norm_num
    exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp
      (by linarith [Real.log_two_lt_d9]))
  have hx' : Real.log x ≤ L := by
    have hx2 : (2:ℝ) ≤ x := by exact_mod_cast hx
    exact (Real.log_le_iff_le_exp (by linarith : (0:ℝ) < x)).mpr (Nat.floor_le (Real.exp_pos L).le)
  have aux (y : ℕ) (hy : 2 ≤ y) (b : ℝ) (t : Finset ℕ)
      (ht : ∀ p ∈ t, p.Prime ∧ p ≤ y ∧ b ≤ Real.log p) :
      b * (∑ p ∈ t, 1 / ((p:ℝ)-1)) ≤ Real.log y + c := by
    refine le_trans ?_ (hm y hy t fun p hp => ⟨(ht p hp).1,(ht p hp).2.1⟩)
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (ht p hp).1.two_le
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (ht p hp).2.2 (by linarith)
  have sm := aux x hx (1/2) (s.filter fun p => p ≤ x) (by
    intro p hp
    obtain ⟨hp, hpx⟩ := mem_filter.mp hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).1.two_le
    exact ⟨(hs p hp).1,hpx,le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) hp2)⟩)
  have lg := aux N (by omega) L (s.filter fun p => ¬p ≤ x) (by
    intro p hp
    obtain ⟨hp, hpx⟩ := mem_filter.mp hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).1.two_le
    refine ⟨(hs p hp).1,(hs p hp).2, (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < p)).mpr ?_⟩
    exact le_of_not_ge (fun h => hpx (Nat.le_floor h)))
  have hbig : (∑ p ∈ s.filter (fun p => ¬p ≤ x), 1 / ((p:ℝ)-1)) ≤ (1+c)*L := by
    apply le_of_mul_le_mul_left _ hLp
    exact lg.trans (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hl)])
  rw [← sum_filter_add_sum_filter_not s (fun p => p ≤ x)]
  change _ ≤ 3*(1+c)*L
  linarith [mul_nonneg hc.le (sub_nonneg.mpr hL)]
lemma tailDiff (N r p : ℕ) (hp : 0 < p) : tailW N r p ≤ Z N r - Z N (r / p) := by
  have hsub : D N (r / p) ⊆ D N r := by
    intro l hl
    simp only [D,mem_filter,mem_Icc] at hl ⊢
    exact ⟨⟨hl.1.1,hl.1.2.trans (Nat.div_le_self _ _)⟩,hl.2⟩
  have hs : (D N r).filter (fun l => ¬p ∣ l ∧ r < p*l) ⊆ D N r \ D N (r / p) := by
    intro l hl
    obtain ⟨hr,_,ht⟩ := mem_filter.mp hl
    refine mem_sdiff.mpr ⟨hr, fun h => ?_⟩
    have he := (Nat.le_div_iff_mul_le hp).mp (mem_Icc.mp (mem_filter.mp h).1).2
    exact ht.not_ge (by rwa [mul_comm])
  unfold tailW Z
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg hs ?_) _)
    (le_of_eq (Finset.sum_sdiff hsub))
  intro l _ _
  apply inv_nonneg.mpr
  unfold ψ
  apply Finset.prod_nonneg
  intro q hq
  apply sub_nonneg.mpr
  exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le

open Filter in
lemma pRange (η : ℝ) (he : 0 < η) (he' : η ≤ 0.001) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → 2 ≤ ⌊(N:ℝ)^η⌋₊ ∧ ⌊(N:ℝ)^η⌋₊ ≤ N ∧
      Real.log (⌊(N:ℝ)^η⌋₊ : ℕ) ≤ η * Real.log N := by
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2:ℝ)))
  refine ⟨max M 1, ?_⟩
  intro N hN
  have hone : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have htwo : 2 ≤ (N:ℝ)^η := hM N (by omega)
  have hf : 2 ≤ ⌊(N:ℝ)^η⌋₊ := Nat.le_floor (by simpa using htwo)
  have hfl := Nat.floor_le (show 0 ≤ (N:ℝ)^η by positivity)
  refine ⟨hf,?_,?_⟩
  · exact_mod_cast hfl.trans (Real.rpow_le_self_of_one_le hone (by linarith))
  · rw [← Real.log_rpow (show 0 < (N:ℝ) by linarith)]
    exact Real.log_le_log (by exact_mod_cast (show 0 < ⌊(N:ℝ)^η⌋₊ by omega)) hfl
private lemma algTailDiv (r p : ℕ) (hp : 1 ≤ p) (hpr : p ≤ r) :
    Real.log (r:ℝ) - Real.log ((r/p:ℕ):ℝ) ≤ Real.log p + 1 := by
  let q := r/p
  have hq : 1 ≤ q := Nat.div_pos hpr hp
  have hr : 0 < r := by omega
  have hrq : r ≤ 2*(q*p) := by
    have ht : r < q*p+p := Nat.lt_div_mul_add hp
    have hm := Nat.mul_le_mul_right p hq
    omega
  have hl := Real.log_le_log (show 0 < (r:ℝ) by positivity)
    (show (r:ℝ) ≤ 2*((q:ℝ)*p) by exact_mod_cast hrq)
  rw [Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hl
  change Real.log r - Real.log q ≤ _
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

private lemma algTailDen {s z L c b : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hsc : s ≤ c*b) (hz : |z-L/s| ≤ c*b^2) : |s*z-L| ≤ c^2*b^3 := by
  calc
    _ = s * |z-L/s| := by
      conv_rhs => lhs; rw [← abs_of_pos hs]
      rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hs.ne']
    _ ≤ s * (c*b^2) := mul_le_mul_of_nonneg_left hz hs.le
    _ ≤ (c*b) * (c*b^2) := mul_le_mul_of_nonneg_right hsc (by positivity)
    _ = _ := by ring

lemma tailEst (h : Den) (sp : ∀ N, 0 < S N) (η : ℝ) (he : 0 < η) (he' : η ≤ 0.001) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → ∀ p ∈ P η N,
      S N * tailW N (R N 0.249) p ≤ Real.log p + C * G N ^ 3 := by
  obtain ⟨c,hc,M,hM⟩ := h
  refine ⟨2*c^2+1,by positivity,max (max M 1) ⌈Real.exp 1⌉₊,?_⟩
  intro N hN hE p hp
  obtain ⟨⟨hMN,hN1⟩,hexp⟩ := (max_le_iff.mp hN).imp_left (fun h => max_le_iff.mp h)
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN1
  have hG : 1 ≤ G N := by
    have hl := Real.log_le_log (Real.exp_pos 1)
      ((Nat.le_ceil _).trans (show (⌈Real.exp 1⌉₊:ℝ) ≤ N by exact_mod_cast hexp))
    rw [Real.log_exp] at hl
    exact le_add_of_nonneg_right (Real.log_nonneg hl)
  let r := R N 0.249
  have hp' : 1 ≤ p := (mem_filter.mp hp).2.1.pos
  have hpr : p ≤ r := by
    refine (mem_Icc.mp (mem_filter.mp hp).1).2.trans ?_
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN' (by linarith : η ≤ 0.249))
  have hrN : r ≤ N := by
    have hz : (N:ℝ)^(0.249:ℝ) ≤ N := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN'
        (show (0.249:ℝ) ≤ 1 by norm_num)
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.249:ℝ))).trans hz
  obtain ⟨hs,hd⟩ := hM N hMN hE
  have hZ (t : ℕ) (ht : 1 ≤ t) (htN : t ≤ N) :
      |S N * Z N t - Real.log t| ≤ c^2 * G N ^ 3 :=
    algTailDen (sp N) hc hs (hd t ht htN)
  have h1 := (abs_le.mp (hZ r (hp'.trans hpr) hrN)).2
  have h2 := (abs_le.mp (hZ (r/p) (Nat.div_pos hpr hp') ((Nat.div_le_self _ _).trans hrN))).1
  apply (mul_le_mul_of_nonneg_left (tailDiff N r p hp') (sp N).le).trans
  linarith only [h1,h2,algTailDiv r p hp' hpr, one_le_pow₀ hG (n := 3)]
open Filter

private lemma anGrowth (c ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      1 ≤ Real.log (Real.log N) ∧
      (c^2+4)*(1+Real.log (Real.log N))^3 ≤
        ε * Real.log N := by
  let α := ε
  have ha : 0 < α := by unfold α; positivity
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ho := isLittleO_log_rpow_rpow_atTop (↑(3:ℕ)) (show (0:ℝ) < 1 by norm_num)
  have hb := ht.eventually (ho.def (show 0 < α / ((c^2+4)*8) by positivity))
  apply eventually_atTop.mp
  filter_upwards [ht.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    hb] with N hL hl hh
  change 1 ≤ Real.log (Real.log N) at hl
  refine ⟨hl, ?_⟩
  change ‖Real.log (Real.log N) ^ (↑(3:ℕ):ℝ)‖ ≤
    α / ((c^2+4)*8) * ‖(Real.log N) ^ (1:ℝ)‖ at hh
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by linarith), div_mul_eq_mul_div] at hh
  have hle := (le_div_iff₀ (by positivity : 0 < (c^2+4)*8)).mp hh
  calc
    _ ≤ (c^2+4)*(2*Real.log (Real.log N))^3 := by gcongr; linarith
    _ = (Real.log (Real.log N))^3 * ((c^2+4)*8) := by ring
    _ ≤ α * Real.log N := hle
    _ = _ := by rfl

private lemma anDen {s z L E c B : ℝ} (hs : 0 < s) (hc : 0 < c) (hb : 1 ≤ B)
    (hsc : s ≤ c*B) (hz : |z-L/s| ≤ c*B^2) (hl : |L-E| ≤ 1) :
    |s*z-E| ≤ (c^2+4)*B^3 := by
  have hu := mul_le_mul_of_nonneg_left hz hs.le
  have h₁ : |s*z-L| ≤ c^2*B^3 := by
    calc
      _ = s * |z-L/s| := by
        conv_rhs => lhs; rw [← abs_of_pos hs]
        rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hs.ne']
      _ ≤ s * (c*B^2) := hu
      _ ≤ (c*B) * (c*B^2) := mul_le_mul_of_nonneg_right hsc (by positivity)
      _ = _ := by ring
  have h₂ := one_le_pow₀ hb (n:=3)
  rw [abs_le] at h₁ hl ⊢
  constructor <;> linarith

lemma denLower (h : Den) (sp : ∀ N, 0 < S N) (δ : ℝ) (hd : 0 < δ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (0.249-δ)*Real.log N ≤ S N * Z N (R N 0.249) := by
  obtain ⟨c,hc,M,hM⟩ := h
  obtain ⟨K,hK⟩ := anGrowth c δ hd
  refine ⟨max (max M K) 2, ?_⟩
  intro N hN hev
  obtain ⟨h₀,h₂⟩ := max_le_iff.mp hN
  obtain ⟨h₁,hK'⟩ := max_le_iff.mp h₀
  obtain ⟨hsc,hz⟩ := hM N h₁ hev
  obtain ⟨hl,hu⟩ := hK N hK'
  have hb : 1 ≤ 1 + Real.log (Real.log N) := by linarith
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hnp : 0 < (N:ℝ) := by linarith
  let T := R N 0.249
  have hT : 1 ≤ T := by
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hNr.le (by norm_num))
  have htr : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hfl : (T : ℝ) ≤ (N:ℝ)^(0.249:ℝ) := Nat.floor_le (by positivity)
  have hTN : T ≤ N := by
    exact_mod_cast hfl.trans (Real.rpow_le_self_of_one_le hNr.le (by norm_num))
  have htr' : 0 < (T:ℝ) := by linarith
  have hL : |Real.log T - 0.249 * Real.log N| ≤ 1 := by
    have ht₂ : (N:ℝ)^(0.249:ℝ) ≤ 2*T := by
      have htt : (N:ℝ)^(0.249:ℝ) < T + (1:ℝ) := Nat.lt_floor_add_one _
      linarith
    have h₃ := Real.log_le_log htr' hfl
    have h₄ := Real.log_le_log (Real.rpow_pos_of_pos hnp _) ht₂
    rw [Real.log_rpow hnp] at h₃
    rw [Real.log_rpow hnp, Real.log_mul (by norm_num) htr'.ne'] at h₄
    have h₅ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    rw [abs_le]
    constructor <;> linarith
  have hx := anDen (sp N) hc hb hsc (hz _ hT hTN) hL
  change (0.249-δ)*Real.log N ≤ S N * Z N T
  linarith [(abs_le.mp hx).1]

open Filter
lemma errSmall (A C δ : ℝ) (ha : 0 < A) (hc : 0 < C) (hd : 0 < δ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → 1 ≤ G N ∧
      A + C * G N ^ 3 * Real.sqrt (Real.log N) ≤ δ * Real.log N := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ho := isLittleO_log_rpow_rpow_atTop (↑(3:ℕ)) (show (0:ℝ) < 1/2 by norm_num)
  have hb := ht.eventually (ho.def (show 0 < δ / (16*C) by positivity))
  apply eventually_atTop.mp
  filter_upwards [ht.eventually_ge_atTop (2*A / δ), (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    hb] with N hL hl hh
  change 1 ≤ Real.log (Real.log N) at hl
  have h₀ : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h₁ : 2*A ≤ Real.log N * δ := (div_le_iff₀ hd).mp hL
  unfold G
  refine ⟨by linarith, ?_⟩
  change ‖Real.log (Real.log N) ^ (↑(3:ℕ):ℝ)‖ ≤
    δ / (16*C) * ‖(Real.log N) ^ (1/2:ℝ)‖ at hh
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div] at hh
  have hle := (le_div_iff₀ (by positivity : 0 < 16*C)).mp hh
  have h₂ : C * (1+Real.log (Real.log N))^3 ≤ δ * Real.sqrt (Real.log N) / 2 := by
    calc
      _ ≤ C*(2*Real.log (Real.log N))^3 := by gcongr; linarith
      _ ≤ _ := by linarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg (Real.log N))
  linarith [congrArg (fun y => δ * y) (Real.sq_sqrt h₀)]


open Filter Topology in
lemma delta (η ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 0.249 ∧ (η+δ)/(0.249-δ)^2 ≤ η/(0.249:ℝ)^2+ε := by
  let p (t : ℝ) := (η+t)/(0.249-t)^2
  have hp : ContinuousAt p 0 := by
    unfold p
    exact (continuousAt_const.add continuousAt_id).div
      ((continuousAt_const.sub continuousAt_id).pow 2) (show ((0.249:ℝ)-0)^2 ≠ 0 by norm_num)
  have hzero : p 0 < η/(0.249:ℝ)^2 + ε := by
    simpa only [p, add_zero, sub_zero] using lt_add_of_pos_right (η/(0.249:ℝ)^2) he
  have hlim : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 (p 0)) := hp.continuousWithinAt
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (hpos.and ((hid.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.249))).and
    (hlim.eventually_le_const hzero))).exists

lemma weightSum (η : ℝ) (he : 0 < η) (he' : η ≤ 0.001) (C : ℝ) (hc : 0 < C)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      (∑ p ∈ P η N, (Real.log p + C*G N ^ 3) / ((p:ℝ)-1)) ≤ (η+δ)*Real.log N := by
  obtain ⟨A,ha,hm⟩ := mertens
  obtain ⟨B,hb,hr⟩ := recips
  obtain ⟨M₁,h₁⟩ := pRange η he he'
  obtain ⟨M₂,h₂⟩ := errSmall A (C*B) δ ha (by positivity) hd
  refine ⟨max 3 (max M₁ M₂), ?_⟩
  intro N hN
  obtain ⟨hx,hx',hl⟩ := h₁ N (by omega)
  obtain ⟨hg,hs⟩ := h₂ N (by omega)
  have hP : ∀ p ∈ P η N, Nat.Prime p ∧ p ≤ ⌊(N:ℝ)^η⌋₊ := by
    intro p hp
    obtain ⟨hrng,hp',_⟩ := Finset.mem_filter.mp hp
    exact ⟨hp',(Finset.mem_Icc.mp hrng).2⟩
  have hM := hm _ hx _ hP
  have hR := hr N (by omega) (P η N) (fun p hp => ⟨(hP p hp).1, (hP p hp).2.trans hx'⟩)
  have hG : 0 < G N := by linarith
  calc
    _ = (∑ p ∈ P η N, Real.log p / ((p:ℝ)-1)) +
        C * G N ^ 3 * (∑ p ∈ P η N, 1 / ((p:ℝ)-1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [add_div, ← mul_div_assoc, mul_one]
    _ ≤ (Real.log (⌊(N:ℝ)^η⌋₊ : ℕ) + A) +
        C * G N ^ 3 * (B * Real.sqrt (Real.log N)) :=
      by gcongr
    _ ≤ _ := by linarith only [hs,hl]
lemma leakBound (h : Den)
    (hm : ∀ N r : ℕ, 0 < N → Even N → 1 ≤ r → ∀ p : ℕ, p.Prime → ¬p ∣ N →
      B N r p = tailW N r p / (((p:ℝ)-1)*(Z N r)^2))
    (η : ℝ) (he : 0 < η) (he' : η ≤ 0.001) (ε : ℝ) (heps : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      Real.log N / S N * (∑ p ∈ P η N, B N (R N 0.249) p) ≤ η/(0.249:ℝ)^2+ε := by
  obtain ⟨δ,hd,hd',hδ⟩ := delta η ε heps
  obtain ⟨c,hc,A,ha⟩ := tailEst h sPos η he he'
  obtain ⟨b,hb⟩ := denLower h sPos δ hd
  obtain ⟨d,hD⟩ := weightSum η he he' c hc δ hd
  refine ⟨max (max A b) (max d 2), fun N hN hn => ?_⟩
  have h2 : 2 ≤ N := by omega
  have hL := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast h2)
  have hs := sPos N
  have ht := ha N (by omega) hn
  have hz := hb N (by omega) hn
  have hw := hD N (by omega)
  let r := R N 0.249
  have hr : 1 ≤ r := Nat.le_floor (Real.one_le_rpow
    (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
  have hd0 : 0 < 0.249 - δ := sub_pos.mpr hd'
  have hpos : 0 < S N * Z N r := lt_of_lt_of_le (mul_pos hd0 hL) hz
  have hZ : 0 < Z N r := pos_of_mul_pos_right hpos hs.le
  calc
    _ = Real.log N / (S N * Z N r)^2 *
        (∑ p ∈ P η N, S N * tailW N r p / ((p:ℝ)-1)) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hp',hpn,_⟩ := (mem_filter.mp hp).2
      change Real.log N / S N * B N r p = _
      rw [hm N r (by omega) hn hr p hp' hpn]
      have hp2 : 1 < (p:ℝ) := by exact_mod_cast hp'.one_lt
      have hpp : 0 < (p:ℝ) - 1 := by linarith
      field_simp
    _ ≤ Real.log N / (S N * Z N r)^2 * ((η+δ)*Real.log N) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hw) (by positivity)
      refine sum_le_sum fun p hp => div_le_div_of_nonneg_right (ht p hp) ?_
      have hp2 : 1 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.1.one_lt
      linarith
    _ ≤ Real.log N / ((0.249-δ)*Real.log N)^2 * ((η+δ)*Real.log N) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hL.le
        (by positivity) (pow_le_pow_left₀ (mul_pos hd0 hL).le hz 2)) (by positivity)
    _ = (η+δ)/(0.249-δ)^2 := by field_simp
    _ ≤ _ := hδ
end Leak
end
open Leak
theorem Conjectures.Goldbach.RoughMarkedLeakageRate : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let c := fun N R d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
    let R := fun (N : ℕ) (u : ℝ) => ⌊(N:ℝ)^u⌋₊
    let B := fun (N r p : ℕ) =>
      ∑ d ∈ D N r, ∑ e ∈ D N r, c N r d*c N r e / ((Nat.lcm (Nat.lcm d e) p).totient:ℝ)
    ∀ η : ℝ, 0 < η → η ≤ 0.001 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      Real.log N / S N *
        (∑ p ∈ (Finset.Icc 2 ⌊(N:ℝ)^η⌋₊).filter (fun p : ℕ =>
          p.Prime ∧ ¬p ∣ N ∧ (p:ℝ)<(N:ℝ)^η), B N (R N 0.249) p)
        ≤ η/(0.249:ℝ)^2+ε) := by
  exact Leak.leakBound Conjectures.Goldbach.RoughUniformSelbergDenominator
    (fun N r hN he hr => (Conjectures.Goldbach.RoughMixedMarkedForm N r hN he hr).2)
