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
namespace Recov
open Finset
open scoped Classical
def C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
def Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
def A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
def rank := fun n : ℕ => n.primeFactorsList.length
def W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
def U := fun (η : ℝ) (N : ℕ) => (A η N).filter (fun n => rank n = 2 ∨ rank n = 3)
def M := fun (η : ℝ) (N : ℕ) => Real.log N / N * ∑ n ∈ U η N, W n
def Δ := fun (η : ℝ) (N q : ℕ) =>
      (∑ n ∈ (U η N).filter (fun n => q ∣ N-n), W n) -
        (∑ n ∈ U η N, W n)/(q.totient:ℝ)
def D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
def Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
def c := fun N R d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
def R := fun (N : ℕ) (u : ℝ) => ⌊(N:ℝ)^u⌋₊
def B := fun (N r p : ℕ) =>
      ∑ d ∈ D N r, ∑ e ∈ D N r, c N r d*c N r e / ((Nat.lcm (Nat.lcm d e) p).totient:ℝ)
def V := fun (η : ℝ) (N : ℕ) =>
      (U η N).filter (fun n => N-n ∈ A η N ∧ 2 ≤ rank (N-n))
def T := fun (η : ℝ) (N : ℕ) => ∑ n ∈ (U η N).filter (fun n => (N-n).Prime), W n
def w := fun m : ℕ =>
      (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d:ℝ) *
        max (1-Real.log (d:ℝ)/(0.249*Real.log (m:ℝ))) 0)^2
def H := fun (N m : ℕ) =>
      let r := R N 0.249
      (∑ d ∈ (D N r).filter (fun d => d ∣ m), c N r d)^2
def Bound : Prop :=
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ η : ℝ, 0 < η → η ≤ 0.01 →
        ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N → M η N ≤ B₀
def Level : Prop :=
      ∀ η : ℝ, 0 < η → η ≤ 0.01 →
      ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
        (∑ q ∈ (Finset.Icc 1 ⌊(N:ℝ)^((0.499):ℝ)⌋₊).filter (fun q : ℕ => q.Coprime N),
          (q.divisors.card:ℝ)^3 * |Δ η N q|) ≤ (N:ℝ)/(Real.log N)^4
def Leak : Prop :=
      ∀ η : ℝ, 0 < η → η ≤ 0.001 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        Real.log N / S N *
          (∑ p ∈ (Finset.Icc 2 ⌊(N:ℝ)^η⌋₊).filter (fun p : ℕ =>
            p.Prime ∧ ¬p ∣ N ∧ (p:ℝ)<(N:ℝ)^η), B N (R N 0.249) p)
          ≤ η/(0.249:ℝ)^2+ε
def Transfer : Prop :=
      ∀ η : ℝ, 0 < η → η ≤ 0.01 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        (∑ n ∈ V η N, W n * |H N (N-n) - w (N-n)|) ≤ ε*Y N
def Den : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    let B := 1 + Real.log (Real.log N)
    S N ≤ c * B ∧ ∀ T : ℕ, 1 ≤ T → T ≤ N →
      |Z N T - Real.log T / S N| ≤ c * B^2
def r (N : ℕ) := R N 0.249
def P (η : ℝ) (N : ℕ) := (Icc 2 ⌊(N:ℝ)^η⌋₊).filter (fun p : ℕ =>
            p.Prime ∧ ¬p ∣ N ∧ (p:ℝ)<(N:ℝ)^η)
def Q (N : ℕ) := (Icc 1 (R N 0.499)).filter (fun q => q.Coprime N)
def wt (η : ℝ) (N n : ℕ) := W n * H N (N-n)
def Trip (η : ℝ) (N p : ℕ) := ∑ n ∈ (U η N).filter (fun n => p ∣ N-n), wt η N n
def err (η : ℝ) (N p : ℕ) := ∑ d ∈ D N (r N), ∑ e ∈ D N (r N),
  c N (r N) d * c N (r N) e * Δ η N (Nat.lcm (Nat.lcm d e) p)
def Bad (η : ℝ) (N : ℕ) := (U η N).filter (fun n => (N:ℝ)^η ≤ ((N-n).minFac:ℝ) ∧ ¬Squarefree (N-n))
def total (η : ℝ) (N : ℕ) := ∑ n ∈ U η N, wt η N n
def loss (η : ℝ) (N : ℕ) := ∑ p ∈ P η N, Trip η N p
def goal (η : ℝ) (N : ℕ) := T η N + ∑ n ∈ V η N, W n*w (N-n)
def Coef : Prop := ∀ N R d : ℕ, Even N → d ∈ D N R → |c N R d| ≤ 1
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

open Filter
private lemma primeHWindow (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      (N:ℝ) ≤ (n:ℝ)*(Real.log N)^3 → (N:ℝ)^a ≤ (n:ℝ)^b := by
  have bp : 0 < b := ha.trans hab
  have h1 : 0 < 1-a/b := sub_pos.mpr ((div_lt_one bp).mpr hab)
  have hh := (isLittleO_log_rpow_rpow_atTop 3 h1).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh, eventually_ge_atTop 2] with N hn hn'
  intro n hnm hlow
  have np : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have mp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have low : (Real.log N)^3 ≤ (N:ℝ)^(1-a/b) := by
    have eq : (Real.log N)^(3:ℝ) = (Real.log N)^3 := by
      norm_cast
    rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_pos (Real.rpow_pos_of_pos np _),eq] at hn
    exact (le_abs_self _).trans hn
  have z := hlow.trans (mul_le_mul_of_nonneg_left low mp.le)
  rw [Real.rpow_sub np,Real.rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)] at z
  have zm : (N:ℝ)^(a/b) ≤ (n:ℝ) := by
    apply le_of_mul_le_mul_left _ np
    rwa [mul_comm (N:ℝ) (n:ℝ)]
  have h := Real.rpow_le_rpow (by positivity) zm bp.le
  rwa [← Real.rpow_mul np.le, div_mul_cancel₀ _ bp.ne'] at h
private lemma primeHPsi (j : ℕ) : 0 ≤ ψ j := by
  unfold ψ
  apply Finset.prod_nonneg
  intro p hp
  apply sub_nonneg.mpr
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le


lemma primeH (η : ℝ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → ∀ n ∈ U η N, (N-n).Prime → H N (N-n) = 1 := by
  apply eventually_atTop.mp
  filter_upwards [primeHWindow (1/2) 1 (by norm_num) (by norm_num),eventually_ge_atTop 2]
    with N hw hN
  intro _ n hn hp
  let g : ℝ := 0.249
  have hg : 0 < g := by norm_num [g]
  have hg' : g < 1/4 := by norm_num [g]
  obtain ⟨hnA,_⟩ := mem_filter.mp hn
  have hlow := (mem_filter.mp hnA).2.2.2.2.1
  have hh := hw (N-n) hp.two_le hlow
  rw [Real.rpow_one] at hh
  have hn1 : 1 < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  let R := ⌊(N:ℝ)^g⌋₊
  have hr : 1 ≤ R := Nat.floor_pos.mpr (Real.one_le_rpow hn1.le hg.le)
  have hlt : R < N-n := by
    apply (Nat.floor_lt (by positivity : 0 ≤ (N:ℝ)^g)).mpr
    exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)) hh
  have h1 : 1 ∈ D N R := by simp [D,hr]
  have hJ : (D N R).filter (fun d => d ∣ N-n) = {1} := by
    ext d
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hd,hdv⟩
      have hd' : d ≤ R := (mem_Icc.mp (mem_filter.mp hd).1).2
      exact (hp.eq_one_or_self_of_dvd d hdv).resolve_right (by omega)
    · rintro rfl
      exact ⟨h1,one_dvd _⟩
  have hz : 0 < Z N R := by
    have hh' := single_le_sum (f := fun j => (ψ j)⁻¹)
      (fun j _ => inv_nonneg.mpr (primeHPsi j)) h1
    exact lt_of_lt_of_le (by simp [ψ]) hh'
  change (∑ d ∈ (D N R).filter (fun d => d ∣ N-n),
    (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
      ∑ j ∈ (D N R).filter (fun j => d ∣ j), (ψ j)⁻¹)^2 = 1
  rw [hJ, sum_singleton]
  have hi : (D N R).filter (fun d => 1 ∣ d) = D N R := by simp
  rw [hi]
  change ((ArithmeticFunction.moebius 1:ℝ)*(Nat.totient 1:ℝ)/Z N R * Z N R)^2 = 1
  rw [div_mul_cancel₀ _ hz.ne']
  simp

lemma largeM (η : ℝ) : ∃ K : ℕ, ∀ N : ℕ, K ≤ N → ∀ n ∈ U η N, 2 ≤ N-n := by
  apply eventually_atTop.mp
  have hh := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh, eventually_ge_atTop 2] with N h hN
  intro n hn
  have hnA := (mem_filter.mp hn).1
  have hl := (mem_filter.mp hnA).2.2.2.2.1
  have eq : (Real.log N)^(3:ℝ) = (Real.log N)^3 := by norm_cast
  rw [eq,Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg N)] at h
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_contra! he
  have hs : ((N-n : ℕ):ℝ) ≤ 1 := by exact_mod_cast (show N-n ≤ 1 by omega)
  have ht := mul_le_mul_of_nonneg_right hs (show 0 ≤ (Real.log N)^3 from
    pow_nonneg (Real.log_nonneg (by linarith [show (2:ℝ) ≤ N by exact_mod_cast hN])) _)
  linarith [le_abs_self ((Real.log N)^3), Real.norm_eq_abs ((Real.log N)^3)]
private lemma algPsiPos (N r u : ℕ) (he : Even N) (hu : u ∈ D N r) : 0 < ψ u := by
  apply Finset.prod_pos
  intro p hp
  have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hdiv := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (even_iff_two_dvd.mp he)
    rw [(Finset.mem_filter.mp hu).2.2.gcd_eq_one] at hdiv
    norm_num at hdiv
  apply sub_pos.mpr
  exact_mod_cast show 2 < p by omega

private lemma algZPos (N r : ℕ) (he : Even N) (hr : 1 ≤ r) : 0 < Z N r := by
  have h1 : 1 ∈ D N r := by simp [D,hr]
  have hh := single_le_sum (f := fun j => (ψ j)⁻¹)
    (fun j hj => inv_nonneg.mpr (algPsiPos N r j he hj).le) h1
  exact lt_of_lt_of_le (inv_pos.mpr (algPsiPos N r 1 he h1)) hh

private lemma algFactorSum (N T d : ℕ) (hd : 0 < d) (hs : Squarefree d) (hc : d.Coprime N) :
    (∑ k ∈ (D N T).filter (fun k => d ∣ k), (ψ k)⁻¹) = (ψ d)⁻¹ * ∑ j ∈ (D N (T/d)).filter (fun j => j.Coprime d), (ψ j)⁻¹ := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun j _ => d * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [D, mem_filter, mem_Icc] at hj ⊢
    obtain ⟨⟨⟨hj, hjT⟩, hsj, hcj⟩, hcjd⟩ := hj
    refine ⟨⟨⟨Nat.mul_pos hd hj, ?_⟩, Nat.squarefree_mul_iff.mpr
      ⟨hcjd.symm, hs, hsj⟩, Nat.coprime_mul_iff_left.mpr ⟨hc, hcj⟩⟩, dvd_mul_right d j⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp hjT
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hd hij
  · intro k hk
    simp only [D, mem_filter, mem_Icc] at hk
    obtain ⟨⟨⟨hk, hkT⟩, hsk, hck⟩, ⟨j, rfl⟩⟩ := hk
    refine ⟨j, ?_, rfl⟩
    simp only [D, mem_filter, mem_Icc]
    obtain ⟨hdj, _, hsj⟩ := Nat.squarefree_mul_iff.mp hsk
    refine ⟨⟨⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])⟩,
      hsj, (Nat.coprime_mul_iff_left.mp hck).2⟩, hdj.symm⟩
    exact Nat.pos_of_ne_zero (by intro hz; simp [hz] at hk)
  · intro j hj
    have hcop := (mem_filter.mp hj).2.symm
    have hj0 : j ≠ 0 := (show 0 < j from
      (mem_Icc.mp (mem_filter.mp (mem_filter.mp hj).1).1).1).ne'
    unfold ψ
    rw [Nat.primeFactors_mul hd.ne' hj0, prod_union hcop.disjoint_primeFactors, mul_inv]

private lemma algRatio (N d : ℕ) (he : Even N) (hc : d.Coprime N) (hs : Squarefree d) :
    (d.totient:ℝ) * (ψ d)⁻¹ = ∑ j ∈ d.divisors, (ψ j)⁻¹ := by
  have hd := Nat.pos_of_ne_zero hs.ne_zero
  rw [← Nat.divisors_filter_squarefree_of_squarefree hs,
    Nat.sum_divisors_filter_squarefree hs.ne_zero, Nat.factors_eq]
  change _ = ∑ J ∈ d.primeFactors.powerset, (ψ J.val.prod)⁻¹
  trans ∏ p ∈ d.primeFactors, (1 + ((p:ℝ)-2)⁻¹)
  · rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self hd, one_mul, Nat.cast_prod, ψ, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p h ↦ ?_
    have pp : 0 < (p:ℝ)-2 := by
      have h2 := (Nat.prime_of_mem_primeFactors h).two_le
      have hn : p ≠ 2 := by
        rintro rfl
        have hdiv := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h) (even_iff_two_dvd.mp he)
        rw [hc.gcd_eq_one] at hdiv
        norm_num at hdiv
      apply sub_pos.mpr
      exact_mod_cast show 2 < p by omega
    rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors h), Nat.cast_one]
    field_simp
    ring
  · rw [prod_one_add]
    refine sum_congr rfl fun J hJ => ?_
    have hp : ∀ p ∈ J, p.Prime :=
      fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hJ h)
    rw [Finset.prod_val, Function.id_def, ψ, Nat.primeFactors_prod hp,prod_inv_distrib]

private lemma algInject {d : ℕ} {s : Finset ℕ} (hs : ∀ j ∈ s, j.Coprime d) :
    Set.InjOn (fun z : ℕ × ℕ => z.1*z.2) (↑(d.divisors ×ˢ s) : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ h ⟨u,v⟩ h' heq
  obtain ⟨hi,hj⟩ := mem_product.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp h'
  change i*j=u*v at heq
  have h1 := (hs v hv).symm.of_dvd_left (Nat.dvd_of_mem_divisors hi)
  have h2 := (hs j hj).symm.of_dvd_left (Nat.dvd_of_mem_divisors hu)
  have hiu := h1.dvd_of_dvd_mul_right (show i ∣ u*v by rw [← heq]; exact dvd_mul_right _ _)
  have hui := h2.dvd_of_dvd_mul_right (show u ∣ i*j by rw [heq]; exact dvd_mul_right _ _)
  have e := Nat.dvd_antisymm hiu hui
  subst u
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hi) heq)

private lemma algBound (N t d : ℕ) (he : Even N) (hd : d ∈ D N t) :
    (d.totient:ℝ) * (∑ k ∈ (D N t).filter (fun k => d ∣ k), (ψ k)⁻¹) ≤ Z N t := by
  obtain ⟨hdI,hs,hc⟩ := mem_filter.mp hd
  have hd0 : 0 < d := (mem_Icc.mp hdI).1
  rw [algFactorSum N t d hd0 hs hc, ← mul_assoc, algRatio N d he hc hs,
    sum_mul_sum, ← sum_product']
  let s := (D N (t/d)).filter (fun j => j.Coprime d)
  let m := fun z : ℕ × ℕ => z.1*z.2
  have hmap : (d.divisors ×ˢ s).image m ⊆ D N t := by
    intro l hl
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hl
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨hj,hjd⟩ := mem_filter.mp hj
    obtain ⟨hjI,hsj,hcj⟩ := mem_filter.mp hj
    have hid := Nat.dvd_of_mem_divisors hi
    have hji := hjd.of_dvd_right hid
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_mem_divisors hi)
      (mem_Icc.mp hjI).1,?_⟩, Nat.squarefree_mul_iff.mpr
      ⟨hji.symm,hs.squarefree_of_dvd hid,hsj⟩,Nat.coprime_mul_iff_left.mpr
      ⟨hc.of_dvd_left hid,hcj⟩⟩
    change i*j ≤ t
    refine (Nat.mul_le_mul_right j (Nat.le_of_dvd hd0 hid)).trans ?_
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd0).mp (mem_Icc.mp hjI).2
  trans ∑ l ∈ (d.divisors ×ˢ s).image m, (ψ l)⁻¹
  · rw [sum_image (algInject (d := d) (s := s) (fun _ hj => (mem_filter.mp hj).2))]
    apply le_of_eq
    refine sum_congr rfl ?_
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    have hji := (mem_filter.mp hj).2.of_dvd_right (Nat.dvd_of_mem_divisors hi)
    have hi0 := (Nat.pos_of_mem_divisors hi).ne'
    have hj0 : j ≠ 0 := (show 0 < j from (mem_Icc.mp
      (mem_filter.mp (mem_filter.mp hj).1).1).1).ne'
    change (ψ i)⁻¹ * (ψ j)⁻¹ = (ψ (i*j))⁻¹
    unfold ψ
    rw [Nat.primeFactors_mul hi0 hj0, prod_union hji.symm.disjoint_primeFactors, mul_inv]
  · exact sum_le_sum_of_subset_of_nonneg hmap
      (fun i hi _ => (inv_pos.mpr (algPsiPos N t i he hi)).le)

lemma coef : Coef := by
  intro N t d he hd
  obtain ⟨hdI,hs,hc⟩ := mem_filter.mp hd
  have ht := ((mem_Icc.mp hdI).1).trans (mem_Icc.mp hdI).2
  have hz := algZPos N t he ht
  have ha : |(ArithmeticFunction.moebius d:ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
  have hp : 0 ≤ ∑ k ∈ (D N t).filter (fun k => d ∣ k), (ψ k)⁻¹ :=
    sum_nonneg fun k hk => (inv_pos.mpr (algPsiPos N t k he (mem_filter.mp hk).1)).le
  unfold c
  rw [abs_mul,abs_div,abs_mul,ha,one_mul,abs_of_pos hz,abs_of_nonneg hp,
    abs_of_nonneg (Nat.cast_nonneg _),div_mul_eq_mul_div, div_le_iff₀ hz,one_mul]
  exact algBound N t d he hd


private lemma geoPoint (η : ℝ) (N p n : ℕ) :
    (if p ∣ N-n then wt η N n else 0) =
     ∑ d ∈ D N (r N), ∑ e ∈ D N (r N), c N (r N) d * c N (r N) e *
       (if Nat.lcm (Nat.lcm d e) p ∣ N-n then W n else 0) := by
  have hl (d e : ℕ) : Nat.lcm d e ∣ N-n ↔ d ∣ N-n ∧ e ∣ N-n :=
    ⟨fun h => ⟨(Nat.dvd_lcm_left _ _).trans h, (Nat.dvd_lcm_right _ _).trans h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  by_cases hp : p ∣ N-n
  · rw [if_pos hp]
    simp only [wt, H, sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum, r]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ N-n <;> by_cases he : e ∣ N-n <;>
      simp [hl, hp, hd, he] <;> ring
  · simp [hl, hp]

lemma tripEq (η : ℝ) (N p : ℕ) : Trip η N p =
    (∑ n ∈ U η N, W n) * B N (r N) p + err η N p := by
  unfold Trip
  rw [sum_filter]
  simp_rw [geoPoint]
  rw [sum_comm]
  simp only [B, err, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  unfold Δ
  ring

lemma mainEq (η : ℝ) (N : ℕ) (hN : 2 ≤ N) (he : Even N)
    (hm : (∑ d ∈ D N (r N), ∑ e ∈ D N (r N), c N (r N) d * c N (r N) e / ((Nat.lcm d e).totient:ℝ)) = (Z N (r N))⁻¹) :
    total η N = (∑ n ∈ U η N, W n) * (Z N (r N))⁻¹ + err η N 1 := by
  have h := tripEq η N 1
  simpa only [Trip, one_dvd, filter_true, B, Nat.lcm_one_right, hm, total] using h


private def grpQ (x : ℕ × ℕ × ℕ) := Nat.lcm (Nat.lcm x.2.1 x.2.2) x.1

private lemma grpMem (N p d e : ℕ) (hN : 2 ≤ N) (hp : 1 ≤ p)
    (hp' : (p:ℝ) ≤ (N:ℝ)^(0.001:ℝ)) (hc : p.Coprime N)
    (hd : d ∈ D N (r N)) (he : e ∈ D N (r N)) : grpQ (p,d,e) ∈ Q N := by
  obtain ⟨h1,_,hdc⟩ := mem_filter.mp hd
  obtain ⟨h2,_,hec⟩ := mem_filter.mp he
  obtain ⟨hd0,hdr⟩ := mem_Icc.mp h1
  obtain ⟨he0,her⟩ := mem_Icc.mp h2
  have hq : grpQ (p,d,e) ∣ d*e*p :=
    (Nat.lcm_dvd_mul _ _).trans (Nat.mul_dvd_mul (Nat.lcm_dvd_mul _ _) (dvd_refl _))
  have hqp : grpQ (p,d,e) ≤ d*e*p := Nat.le_of_dvd (by positivity) hq
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.lcm_pos (Nat.lcm_pos hd0 he0) hp,?_⟩,
    Nat.Coprime.of_dvd_left hq ((hdc.mul_left hec).mul_left hc)⟩
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hfl : (r N : ℝ) ≤ (N:ℝ)^(0.249:ℝ) := Nat.floor_le (by positivity)
  have hdu : (d:ℝ) ≤ (N:ℝ)^(0.249:ℝ) := le_trans (by exact_mod_cast hdr) hfl
  have heu : (e:ℝ) ≤ (N:ℝ)^(0.249:ℝ) := le_trans (by exact_mod_cast her) hfl
  apply Nat.le_floor
  calc
    _ ≤ (d:ℝ) * e * p := by exact_mod_cast hqp
    _ ≤ (N:ℝ)^(0.249:ℝ) * (N:ℝ)^(0.249:ℝ) * (N:ℝ)^(0.001:ℝ) := by gcongr
    _ = (N:ℝ)^(0.499:ℝ) := by
      rw [← Real.rpow_add hN0,← Real.rpow_add hN0]
      norm_num

private lemma grpWeight (s : Finset (ℕ × ℕ × ℕ)) (q : ℕ) (hq : q ≠ 0) (v : ℝ) :
    (∑ _x ∈ s.filter (fun x => grpQ x = q), |v|) ≤ (q.divisors.card:ℝ)^3 * |v| := by
  have hh : s.filter (fun x => grpQ x = q) ⊆ q.divisors ×ˢ (q.divisors ×ˢ q.divisors) := by
    rintro ⟨p,d,e⟩ hx
    have he : Nat.lcm (Nat.lcm d e) p = q := (mem_filter.mp hx).2
    have hde : Nat.lcm d e ∣ q := he ▸ Nat.dvd_lcm_left _ _
    have hp : p ∣ q := he ▸ Nat.dvd_lcm_right _ _
    simp only [mem_product,Nat.mem_divisors]
    exact ⟨⟨hp,hq⟩,⟨(Nat.dvd_lcm_left _ _).trans hde,hq⟩,
      (Nat.dvd_lcm_right _ _).trans hde,hq⟩
  have h := card_le_card hh
  rw [card_product,card_product,← mul_assoc,← sq,← pow_succ] at h
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (abs_nonneg _)

lemma errBound (co : Coef) (η : ℝ) (N : ℕ) (hN : 2 ≤ N) (he : Even N)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p ∧ (p:ℝ) ≤ (N:ℝ)^(0.001:ℝ) ∧ p.Coprime N) :
    |∑ p ∈ s, err η N p| ≤ ∑ q ∈ Q N, (q.divisors.card:ℝ)^3 * |Δ η N q| := by
  let t := s ×ˢ (D N (r N) ×ˢ D N (r N))
  have ht : ∀ x ∈ t, grpQ x ∈ Q N := by
    rintro ⟨p,d,e⟩ hx
    obtain ⟨hp,hde⟩ := mem_product.mp hx
    obtain ⟨hd,he'⟩ := mem_product.mp hde
    exact grpMem N p d e hN (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2 hd he'
  let G := fun x : ℕ × ℕ × ℕ => c N (r N) x.2.1 * c N (r N) x.2.2 * Δ η N (grpQ x)
  have hsum : (∑ p ∈ s, err η N p) = ∑ x ∈ t, G x := by
    simp only [t,G,grpQ,Finset.sum_product,err]
  rw [hsum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [← Finset.sum_fiberwise_of_maps_to ht]
  apply Finset.sum_le_sum
  intro q hq
  have hq0 : q ≠ 0 := (show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1).ne'
  refine le_trans ?_ (grpWeight t q hq0 (Δ η N q))
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨htx,hxq⟩ := mem_filter.mp hx
  obtain ⟨hd,hw⟩ := mem_product.mp (mem_product.mp htx).2
  dsimp only [G]
  rw [hxq,abs_mul,abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  simpa using mul_le_mul (co N _ _ he hd) (co N _ _ he hw) (abs_nonneg _) (by norm_num)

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

lemma denEst (h : Den) (sp : ∀ N, 0 < S N) (δ : ℝ) (hd : 0 < δ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      |Real.log N / S N * (Z N (r N))⁻¹ - 1/0.249| ≤ δ := by
  obtain ⟨c,hc,M,hM⟩ := h
  obtain ⟨K,hK⟩ := anGrowth c (min (1/10) (δ/100)) (by positivity)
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
  have hX := Real.log_pos hNr
  have h₄ : |S N * Z N T - 0.249 * Real.log N| ≤ (1/10) * Real.log N :=
    (hx.trans hu).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hX.le)
  have h₅ : |S N * Z N T - 0.249 * Real.log N| ≤ (δ/100) * Real.log N :=
    (hx.trans hu).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hX.le)
  have h₆ : Real.log N / 10 ≤ S N * Z N T := by linarith [(abs_le.mp h₄).1]
  have h₇ : 0 < S N * Z N T := by linarith
  change |Real.log N / S N * (Z N T)⁻¹ - 1/0.249| ≤ δ
  rw [← div_eq_mul_inv, div_div, div_sub_div _ _ h₇.ne' (by norm_num : (0.249:ℝ) ≠ 0),
    mul_one, mul_comm (Real.log N), abs_div, abs_sub_comm, abs_of_pos (show 0 < S N * Z N T * 0.249 by positivity),
    div_le_iff₀ (by positivity)]
  exact h₅.trans (by linarith [mul_le_mul_of_nonneg_left h₆ hd.le, mul_pos hd hX])

lemma levelEst (δ : ℝ) (hd : 0 < δ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → (N:ℝ)/(Real.log N)^4 ≤ δ * Y N := by
  have hc := oeCPos
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (1/(δ*(2*C)))] with N hl hh
  have hS : 2*C ≤ S N := by
    apply le_mul_of_one_le_right (by positivity)
    apply Finset.one_le_prod₀
    intro p hp
    have hp' : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hL : 0 < Real.log N := by linarith
  have h1 := (div_le_iff₀ (show 0 < δ*(2*C) by positivity)).mp hh
  have h2 : 1 ≤ (Real.log N)^2 * (δ * S N) := by
    refine h1.trans ?_
    gcongr
    nlinarith
  unfold Y
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (N:ℝ) * (Real.log N)^2 * ((Real.log N)^2 * (δ * S N)) :=
      le_mul_of_one_le_right (by positivity) h2
    _ = _ := by ring
private def oeMult (N d : ℕ) := (Icc 1 (N/d)).image (fun j => d*j)
private def oeSq (a : ℝ) (N : ℕ) :=
  (Ico ⌈(N:ℝ)^a⌉₊ (N+1)).biUnion fun p => oeMult N (p*p)
private lemma oeMemMult (N n d : ℕ) (hn : 0 < n) (hle : n ≤ N) (hd : d ∣ n) :
    n ∈ oeMult N d := by
  rcases hd with ⟨j,rfl⟩
  have hp := Nat.pos_of_mul_pos_left hn
  have hd := Nat.pos_of_mul_pos_right hn
  refine mem_image.mpr ⟨j, mem_Icc.mpr ⟨hp, ?_⟩, rfl⟩
  rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
  exact hle

private lemma oeMultCount (N d : ℕ) :
    ((oeMult N d).card : ℝ) ≤ (N:ℝ)/d := by
  apply le_trans _ Nat.cast_div_le
  have h : (oeMult N d).card ≤ N/d := by
    simpa only [oeMult, Nat.card_Icc, Nat.add_sub_cancel] using
      (card_image_le (s := Icc 1 (N/d)) (f := fun j => d*j))
  exact_mod_cast h

private lemma oeBiCount (s : Finset ℕ) (g : ℕ → ℕ) (N : ℕ) :
    ((s.biUnion (fun i => oeMult N (g i))).card : ℝ) ≤ ∑ i ∈ s, (N:ℝ)/(g i) := by
  calc
    _ ≤ ((∑ i ∈ s, (oeMult N (g i)).card : ℕ) : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := s) (t := fun i => oeMult N (g i)))
    _ ≤ _ := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun i _ => oeMultCount N _

private lemma oeSqCount (a : ℝ) (N : ℕ) (hn : 0 < N) :
    ((oeSq a N).card : ℝ) ≤ 2*N/(N:ℝ)^a := by
  let d := ⌈(N:ℝ)^a⌉₊
  have hx : 0 < (N:ℝ)^a := by positivity
  have hd : (N:ℝ)^a ≤ (d:ℝ) := Nat.le_ceil _
  by_cases h : d ≤ N+1
  · let F := fun j : ℕ => 2*(N:ℝ)/j
    calc
      _ ≤ ∑ p ∈ Ico d (N+1), (N:ℝ)/((p*p:ℕ):ℝ) :=
        oeBiCount _ (fun p => p*p) N
      _ ≤ ∑ p ∈ Ico d (N+1), (F p - F (p+1)) := by
        apply sum_le_sum
        intro p hp
        have hp' : 0 < (p:ℝ) := lt_of_lt_of_le (hx.trans_le hd)
          (by exact_mod_cast (mem_Ico.mp hp).1)
        have hp1 : 1 ≤ (p:ℝ) := by
          have : 0 < p := by exact_mod_cast hp'
          exact_mod_cast (show 1 ≤ p from this)
        unfold F
        push_cast
        field_simp
        nlinarith
      _ = F d - F (N+1) := by
        rw [sum_Ico_eq_sub _ h, sum_range_sub' F, sum_range_sub' F]
        ring
      _ ≤ F d := sub_le_self _ (by unfold F; positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hx hd
  · have he : Ico d (N+1) = ∅ := Ico_eq_empty_of_le (by omega)
    change (((Ico d (N+1)).biUnion (fun p => oeMult N (p*p))).card : ℝ) ≤ _
    rw [he, biUnion_empty, card_empty, Nat.cast_zero]
    positivity

private lemma oeListBound (x : ℕ) (l : List ℕ) (h : ∀ p ∈ l, x ≤ p) :
    x ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun y hy => h y (by simp [hy])))

private lemma oeRank (η : ℝ) (he : 0 < η) (N m : ℕ) (hN2 : 2 ≤ N)
    (hmp : 0 < m) (hlt : m ≤ N) (hmin : (N:ℝ)^η ≤ (m.minFac:ℝ)) :
    rank m ≤ ⌈1/η⌉₊ := by
  have hN : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hr : m.minFac ^ rank m ≤ m := by
    have h := oeListBound m.minFac m.primeFactorsList (fun p hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp))
    rw [Nat.prod_primeFactorsList (by omega)] at h
    exact h
  have hpow : (N : ℝ) ^ (η * rank m) ≤ (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.rpow_mul_natCast (by positivity)]
    calc
      _ ≤ (m.minFac : ℝ) ^ rank m := pow_le_pow_left₀ (by positivity) hmin _
      _ ≤ (m : ℝ) := by exact_mod_cast hr
      _ ≤ N := by exact_mod_cast hlt
  have hreal : (rank m : ℝ) ≤ 1/η := by
    rw [le_div_iff₀ he, mul_comm]
    exact (Real.rpow_le_rpow_left_iff hN).mp hpow
  exact_mod_cast hreal.trans (Nat.le_ceil (1/η))

private lemma sqeDivBound (m : ℕ) (hm : 0 < m) : m.divisors.card ≤ 2^(rank m) := by
  have hsum : rank m = ∑ p ∈ m.primeFactors, m.factorization p := by
    have h := ArithmeticFunction.cardFactors_eq_sum_factorization (n := m)
    simpa only [rank, ArithmeticFunction.cardFactors_apply, Finsupp.sum,
      Nat.support_factorization] using h
  rw [Nat.card_divisors hm.ne', hsum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p _ => (m.factorization p).lt_two_pow_self)


private lemma sqeW (db : ∀ m : ℕ, 0 < m → Squarefree m → m.divisors.card ≤ 2^(rank m))
    (n : ℕ) (hn : 2 ≤ n) (hs : Squarefree n) (hr : rank n ≤ 3) : W n ≤ 8 := by
  have hn' : 0 ≤ Real.log (n:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hc : n.divisors.card ≤ 8 :=
    (db n (by omega) hs).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  unfold W
  apply max_le _ (by norm_num)
  apply le_trans (b := ∑ _d ∈ n.divisors, (1:ℝ))
  · apply sum_le_sum
    intro d hd
    have hd' : 0 ≤ Real.log (d:ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hd)
    have ht : max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0 ≤ 1 :=
      max_le (sub_le_self _ (by positivity)) zero_le_one
    have hμ : (ArithmeticFunction.moebius d:ℝ) ≤ 1 := by
      exact_mod_cast ((le_abs_self _).trans (ArithmeticFunction.abs_moebius_le_one (n := d)))
    exact (mul_le_of_le_one_left (sq_nonneg _) hμ).trans (pow_le_one₀ (le_max_right _ _) ht)
  · simpa using (show (n.divisors.card:ℝ) ≤ 8 by exact_mod_cast hc)

private lemma sqeBadCard (η : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ((Bad η N).card : ℝ) ≤ 2*N/(N:ℝ)^η := by
  have hsub : Bad η N ⊆ (oeSq η N).image (fun m => N-m) := by
    intro n hn
    obtain ⟨hu,hmin,hs⟩ := mem_filter.mp hn
    have hlt : n < N := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hu).1).1).2
    have hm : 0 < N-n := Nat.sub_pos_of_lt hlt
    refine mem_image.mpr ⟨N-n, ?_,Nat.sub_sub_self hlt.le⟩
    by_contra he
    apply hs
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hpp hdv
    have hpp' : p.Prime := hpp
    have hdv' : p ∣ N-n := (dvd_mul_right p p).trans hdv
    apply he
    refine mem_biUnion.mpr ⟨p, ?_, oeMemMult N (N-n) (p*p) hm (Nat.sub_le _ _) hdv⟩
    exact mem_Ico.mpr ⟨Nat.ceil_le.mpr
      (hmin.trans (by exact_mod_cast Nat.minFac_le_of_dvd hpp'.two_le hdv')),
      Nat.lt_succ_of_le ((Nat.le_of_dvd hm hdv').trans (Nat.sub_le _ _))⟩
  exact le_trans (by exact_mod_cast (card_le_card hsub).trans card_image_le)
    (oeSqCount η N (by omega))

private lemma sqeWt (co : Coef) (η : ℝ) (he : 0 < η) (N : ℕ) (hN : 2 ≤ N)
    (hv : Even N) (n : ℕ) (hn : n ∈ Bad η N) :
    wt η N n ≤ 8*((2:ℝ)^⌈1/η⌉₊)^2 := by
  obtain ⟨hu,hmin,_⟩ := mem_filter.mp hn
  obtain ⟨ha,hr⟩ := mem_filter.mp hu
  obtain ⟨hi,hs,_⟩ := mem_filter.mp ha
  obtain ⟨h2,hlt⟩ := mem_Ico.mp hi
  have hm := Nat.sub_pos_of_lt hlt
  have hw := sqeW (fun m h _ => sqeDivBound m h) n h2 hs (by omega)
  have hd : (N-n).divisors.card ≤ 2^⌈1/η⌉₊ :=
    (sqeDivBound _ hm).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (oeRank η he N (N-n) hN hm (Nat.sub_le _ _) hmin))
  let s := (D N (r N)).filter (fun d => d ∣ N-n)
  have hc : s ⊆ (N-n).divisors :=
    fun d h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hm.ne'⟩
  have ha : |∑ d ∈ s, c N (r N) d| ≤ (2:ℝ)^⌈1/η⌉₊ := by
    calc
      _ ≤ ∑ d ∈ s, |c N (r N) d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ s, (1:ℝ) := sum_le_sum fun d h => co _ _ _ hv (mem_filter.mp h).1
      _ = (s.card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast (card_le_card hc).trans hd
  refine mul_le_mul hw ?_ (sq_nonneg _) (by norm_num)
  change (∑ d ∈ s, c N (r N) d)^2 ≤ _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ha 2


open Filter Topology in
lemma sqSmall (co : Coef) (η : ℝ) (he : 0 < η) (he' : η ≤ 0.001) (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N → (∑ n ∈ Bad η N, wt η N n) ≤ δ*Y N := by
  let b := 8*((2:ℝ)^⌈1/η⌉₊)^2
  have hb : 0 ≤ b := by unfold b; positivity
  have hlim : Tendsto (fun n : ℕ => (Real.log n)^2/(n:ℝ)^η) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (Real.log n)^(2:ℝ)/(n:ℝ)^η) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop 2 he).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa only [Real.rpow_two] using h
  have hc := oeCPos
  have hlim' := hlim.const_mul (2*b)
  rw [mul_zero] at hlim'
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, hlim'.eventually_le_const
    (show 0 < δ*(2*C) by positivity)] with N hN hl
  intro hv
  have hS : 2*C ≤ S N := by
    apply le_mul_of_one_le_right (by positivity)
    apply Finset.one_le_prod₀
    intro p hp
    have hp' : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N from hN))
  calc
    _ ≤ ∑ _n ∈ Bad η N, b := sum_le_sum fun n hn => sqeWt co η he N hN hv n hn
    _ = ((Bad η N).card:ℝ) * b := by simp
    _ ≤ (2*N/(N:ℝ)^η) * b := mul_le_mul_of_nonneg_right (sqeBadCard η N hN) hb
    _ = (2*b*((Real.log N)^2/(N:ℝ)^η)) * ((N:ℝ)/(Real.log N)^2) := by
      field_simp
    _ ≤ (δ*S N) * ((N:ℝ)/(Real.log N)^2) := mul_le_mul_of_nonneg_right
      (hl.trans (mul_le_mul_of_nonneg_left hS hd.le)) (by positivity)
    _ = _ := by unfold Y; ring

lemma lossUpper (co : Coef) (η δ : ℝ) (he : 0 < η) (he' : η ≤ 0.001) (N : ℕ) (hN : 2 ≤ N)
    (hev : Even N) (hL : Real.log N / S N * (∑ p ∈ P η N, B N (r N) p) ≤ η/(0.249:ℝ)^2+δ)
    (hE : (∑ q ∈ Q N, (q.divisors.card:ℝ)^3 * |Δ η N q|) ≤ δ * Y N) :
    loss η N ≤ (M η N * (η/(0.249:ℝ)^2+δ) + δ)*Y N := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  have hl := Real.log_pos hN'
  have hs := sPos N
  have hP : ∀ p ∈ P η N, 1 ≤ p ∧ (p:ℝ) ≤ (N:ℝ)^(0.001:ℝ) ∧ p.Coprime N := by
    intro p hp
    obtain ⟨_, hpr, hpn, hpx⟩ := mem_filter.mp hp
    exact ⟨hpr.pos,hpx.le.trans (Real.rpow_le_rpow_of_exponent_le hN'.le he'),
      hpr.coprime_iff_not_dvd.mpr hpn⟩
  have hM : 0 ≤ M η N := mul_nonneg (div_nonneg hl.le hNp.le)
    (sum_nonneg fun n _ => le_max_right _ _)
  have hY : 0 ≤ Y N := div_nonneg (mul_nonneg hs.le hNp.le) (sq_nonneg _)
  unfold loss
  simp_rw [tripEq]
  rw [sum_add_distrib, ← mul_sum, add_mul]
  refine add_le_add ?_ ((le_abs_self _).trans ((errBound co η N hN hev _ hP).trans hE))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hM) hY)
  unfold M Y
  field_simp
  <;> ring
lemma center (co : Coef) (η δ : ℝ) (N : ℕ) (hN : 2 ≤ N) (he : Even N)
    (hm : (∑ d ∈ D N (r N), ∑ e ∈ D N (r N), c N (r N) d * c N (r N) e /
      ((Nat.lcm d e).totient:ℝ)) = (Z N (r N))⁻¹)
    (hD : |Real.log N / S N * (Z N (r N))⁻¹ - 1/0.249| ≤ δ)
    (hE : (∑ q ∈ Q N, (q.divisors.card:ℝ)^3 * |Δ η N q|) ≤ δ * Y N) :
    |total η N - (M η N / 0.249)*Y N| ≤ (M η N * δ + δ)*Y N := by
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hl := Real.log_pos hn
  have hs := sPos N
  have hM : 0 ≤ M η N := mul_nonneg (div_nonneg hl.le hp.le)
    (sum_nonneg fun n _ => le_max_right _ _)
  have hY : 0 ≤ Y N := div_nonneg (mul_nonneg hs.le hp.le) (sq_nonneg _)
  have her : |err η N 1| ≤ δ * Y N := by
    have h1 : ∀ p ∈ ({1} : Finset ℕ), 1 ≤ p ∧ (p:ℝ) ≤ (N:ℝ)^(0.001:ℝ) ∧ p.Coprime N := by
      intro p hx
      obtain rfl := mem_singleton.mp hx
      exact ⟨le_rfl, by simpa using Real.one_le_rpow hn.le (by norm_num : (0:ℝ) ≤ 0.001),
        Nat.coprime_one_left _⟩
    simpa only [sum_singleton] using (errBound co η N hN he _ h1).trans hE
  have hmain : M η N * (Real.log N / S N * (Z N (r N))⁻¹) * Y N =
      (∑ n ∈ U η N, W n) * (Z N (r N))⁻¹ := by
    unfold M Y
    field_simp
  have heq : total η N - (M η N / 0.249)*Y N =
      M η N * (Real.log N / S N * (Z N (r N))⁻¹ - 1/0.249) * Y N + err η N 1 := by
    rw [mainEq η N hN he hm, ← hmain]
    ring
  rw [heq, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ her)
  rw [abs_mul, abs_mul, abs_of_nonneg hM, abs_of_nonneg hY]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hM) hY
set_option maxHeartbeats 1500000 in
lemma splitTotal (h : Transfer) (η : ℝ) (he : 0 < η) (he' : η ≤ 0.001) (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
      |goal η N - total η N| ≤ δ * Y N + loss η N + ∑ n ∈ Bad η N, wt η N n := by
  obtain ⟨M₀,hM⟩ := h η he (by linarith) δ hd
  obtain ⟨K₁,h₁⟩ := primeH η
  obtain ⟨K₂,h₂⟩ := largeM η
  refine ⟨max M₀ (max K₁ K₂), ?_⟩
  intro N hN hE
  refine le_trans ?_ (add_le_add (add_le_add (hM N (by omega) hE) (le_refl (loss η N))) (le_refl (∑ n ∈ Bad η N, wt η N n)))
  have lossEq : loss η N = ∑ n ∈ U η N, ∑ p ∈ P η N, if p ∣ N-n then wt η N n else 0 := by
    unfold loss Trip
    simp only [sum_filter]
    rw [sum_comm]
  rw [lossEq]
  unfold goal total T V Bad
  simp only [sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n hn => ?_)
  have hm := h₂ N (by omega) n hn
  have hW : 0 ≤ W n := le_max_right _ _
  have ht : 0 ≤ wt η N n := mul_nonneg hW (sq_nonneg _)
  have hpp (p : ℕ) (_ : p ∈ P η N) : 0 ≤ if p ∣ N-n then wt η N n else 0 := by
    split <;> simp [ht]
  have hl := Finset.sum_nonneg hpp
  have hb : 0 ≤ (if (N:ℝ)^η ≤ ((N-n).minFac:ℝ) ∧ ¬Squarefree (N-n) then wt η N n else 0) := by
    split <;> simp [ht]
  by_cases hp : (N-n).Prime
  · have hr : rank (N-n) = 1 := ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hp
    have hv : ¬ (N-n ∈ A η N ∧ 2 ≤ rank (N-n)) := fun hv => by omega
    have hw : wt η N n = W n := by unfold wt; rw [h₁ N (by omega) hE n hn hp, mul_one]
    simp only [if_pos hp, if_neg hv, add_zero, ← hw, sub_self, abs_zero]
    exact add_nonneg (add_nonneg le_rfl hl) hb
  rw [if_neg hp,zero_add]
  by_cases hv : N-n ∈ A η N ∧ 2 ≤ rank (N-n)
  · simp only [if_pos hv]
    rw [show |W n * w (N-n) - wt η N n| = W n * |H N (N-n) - w (N-n)| by
      unfold wt
      rw [← mul_sub, abs_mul, abs_of_nonneg hW, abs_sub_comm]]
    exact le_trans (le_add_of_nonneg_right hl) (le_add_of_nonneg_right hb)
  simp only [if_neg hv,zero_sub,abs_neg,abs_of_nonneg ht,zero_add]
  have hr : 2 ≤ rank (N-n) := by
    have hpos : 0 < rank (N-n) := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm
    have hne : rank (N-n) ≠ 1 := fun e => hp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp e)
    omega
  have hnA := (Finset.mem_filter.mp hn).1
  obtain ⟨hnI,hns,hc,hln,hlm,_⟩ := Finset.mem_filter.mp hnA
  obtain ⟨hn2,hnlt⟩ := Finset.mem_Ico.mp hnI
  have hco : (N-n).Coprime N := (Nat.coprime_self_sub_left hnlt.le).mpr hc
  by_cases hsmall : ((N-n).minFac:ℝ) < (N:ℝ)^η
  · have pp := Nat.minFac_prime (show N-n ≠ 1 by omega)
    have pd := Nat.minFac_dvd (N-n)
    have pn : ¬(N-n).minFac ∣ N := fun hh => pp.ne_one (Nat.dvd_one.mp (by rw [← hco.gcd_eq_one]; exact Nat.dvd_gcd pd hh))
    have pP : (N-n).minFac ∈ P η N := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pp.two_le,Nat.le_floor hsmall.le⟩,pp,pn,hsmall⟩
    have hy := Finset.single_le_sum hpp pP
    rw [if_pos pd] at hy
    exact le_trans hy (le_add_of_nonneg_right hb)
  have hbad : (N:ℝ)^η ≤ ((N-n).minFac:ℝ) ∧ ¬Squarefree (N-n) := by
    refine ⟨le_of_not_gt hsmall, fun hsf => hv ⟨?_,hr⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hm,by omega⟩, hsf,hco,hlm,?_,le_of_not_gt hsmall⟩
    rwa [Nat.sub_sub_self hnlt.le]
  rw [if_pos hbad]
  exact le_add_of_nonneg_left hl
open Filter
set_option maxHeartbeats 1200000 in
lemma result (den : Den)
    (hm : ∀ N : ℕ, 0 < N → Even N → 1 ≤ r N →
      (∑ d ∈ D N (r N), ∑ e ∈ D N (r N),
        c N (r N) d * c N (r N) e / ((Nat.lcm d e).totient:ℝ)) = (Z N (r N))⁻¹)
    (hb : Bound) (hl : Level) (hle : Leak) (ht : Transfer)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 0.01 ∧
      ∀ η : ℝ, 0 < η → η ≤ b → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
        |goal η N - (M η N / 0.249)*Y N| ≤ ε*Y N := by
  obtain ⟨B₀,hB,hb⟩ := hb
  let δ := ε / (3*B₀+4)
  have hd : 0 < δ := by unfold δ; positivity
  have hde : (3*B₀+4)*δ = ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨min 0.001 (δ*0.249^2), by positivity, (min_le_left _ _).trans (by norm_num), ?_⟩
  intro η he hη
  have h1 := (le_min_iff.mp hη).1
  have h2 : η ≤ 0.01 := by linarith
  have h3 : η/(0.249:ℝ)^2 ≤ δ := (div_le_iff₀ (by norm_num)).mpr (le_min_iff.mp hη).2
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, eventually_atTop.mpr (hb η he h2),
    eventually_atTop.mpr (hl η he h2), eventually_atTop.mpr (hle η he h1 δ hd),
    eventually_atTop.mpr (denEst den sPos δ hd), eventually_atTop.mpr (levelEst δ hd),
    eventually_atTop.mpr (sqSmall coef η he h1 δ hd),
    eventually_atTop.mpr (splitTotal ht η he h1 δ hd)] with N hN hM hLv hL hD hE hSq hT
  intro hev
  have hr : 1 ≤ r N := Nat.le_floor (Real.one_le_rpow
    (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
  have hsum := (hLv hev).trans hE
  have hctr := center coef η δ N hN hev (hm N (by omega) hev hr) (hD hev) hsum
  have hlo := lossUpper coef η δ he h1 N hN hev (hL hev) hsum
  have hy : 0 ≤ Y N := div_nonneg (mul_nonneg (sPos N).le (by positivity)) (sq_nonneg _)
  have hc : (M η N * (η / (0.249:ℝ)^2 + δ) + δ) + (M η N * δ + δ) + 2*δ ≤ ε := by
    calc
      _ ≤ (B₀ * (δ + δ) + δ) + (B₀ * δ + δ) + 2*δ := by
        have hm' := hM hev
        have ht' : 0 < η / (0.249:ℝ)^2 + δ := by positivity
        gcongr
      _ = ε := by linarith only [hde]
  apply le_trans (abs_sub_le (goal η N) (total η N) (M η N / 0.249*Y N))
  linarith only [hT hev,hSq hev,hctr,hlo,mul_le_mul_of_nonneg_right hc hy]
end Recov
end
open Recov
theorem Conjectures.Goldbach.RoughTwoSidedCompositeRecovery : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
    let A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
    let rank := fun n : ℕ => n.primeFactorsList.length
    let W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
    let U := fun (η : ℝ) (N : ℕ) => (A η N).filter (fun n => rank n = 2 ∨ rank n = 3)
    let M := fun (η : ℝ) (N : ℕ) => Real.log N / N * ∑ n ∈ U η N, W n
    let Δ := fun (η : ℝ) (N q : ℕ) =>
      (∑ n ∈ (U η N).filter (fun n => q ∣ N-n), W n) -
        (∑ n ∈ U η N, W n)/(q.totient:ℝ)
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let c := fun N R d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
    let R := fun (N : ℕ) (u : ℝ) => ⌊(N:ℝ)^u⌋₊
    let B := fun (N r p : ℕ) =>
      ∑ d ∈ D N r, ∑ e ∈ D N r, c N r d*c N r e / ((Nat.lcm (Nat.lcm d e) p).totient:ℝ)
    let V := fun (η : ℝ) (N : ℕ) =>
      (U η N).filter (fun n => N-n ∈ A η N ∧ 2 ≤ rank (N-n))
    let T := fun (η : ℝ) (N : ℕ) => ∑ n ∈ (U η N).filter (fun n => (N-n).Prime), W n
    let w := fun m : ℕ =>
      (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d:ℝ) *
        max (1-Real.log (d:ℝ)/(0.249*Real.log (m:ℝ))) 0)^2
    let H := fun (N m : ℕ) =>
      let r := R N 0.249
      (∑ d ∈ (D N r).filter (fun d => d ∣ m), c N r d)^2
    let Bound : Prop :=
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ η : ℝ, 0 < η → η ≤ 0.01 →
        ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N → M η N ≤ B₀
    let Level : Prop :=
      ∀ η : ℝ, 0 < η → η ≤ 0.01 →
      ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
        (∑ q ∈ (Finset.Icc 1 ⌊(N:ℝ)^((0.499):ℝ)⌋₊).filter (fun q : ℕ => q.Coprime N),
          (q.divisors.card:ℝ)^3 * |Δ η N q|) ≤ (N:ℝ)/(Real.log N)^4
    let Leak : Prop :=
      ∀ η : ℝ, 0 < η → η ≤ 0.001 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        Real.log N / S N *
          (∑ p ∈ (Finset.Icc 2 ⌊(N:ℝ)^η⌋₊).filter (fun p : ℕ =>
            p.Prime ∧ ¬p ∣ N ∧ (p:ℝ)<(N:ℝ)^η), B N (R N 0.249) p)
          ≤ η/(0.249:ℝ)^2+ε
    let Transfer : Prop :=
      ∀ η : ℝ, 0 < η → η ≤ 0.01 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        (∑ n ∈ V η N, W n * |H N (N-n) - w (N-n)|) ≤ ε*Y N
    Bound → Level → Leak → Transfer →
    ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ b ≤ 0.01 ∧
      ∀ η : ℝ, 0 < η → η ≤ b → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
        |T η N + (∑ n ∈ V η N, W n*w (N-n)) - (M η N / 0.249)*Y N| ≤ ε*Y N) := by
  exact Recov.result Conjectures.Goldbach.RoughUniformSelbergDenominator
    (fun N hN he hr => (Conjectures.Goldbach.RoughMixedMarkedForm N (Recov.r N) hN he hr).1
      (Recov.r N) (le_refl _))
