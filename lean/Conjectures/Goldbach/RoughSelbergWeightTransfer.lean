import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
namespace SelTr
open Finset
def C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
def Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
def A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
def D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
def Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
def H := fun (g : ℝ) (N m : ℕ) =>
      let R := ⌊(N:ℝ)^g⌋₊
      let c := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
        ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
      (∑ d ∈ (D N R).filter (fun d => d ∣ m), c d)^2
def rank := fun n : ℕ => n.primeFactorsList.length
def W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
def w := fun m : ℕ =>
      (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d:ℝ) *
        max (1-Real.log (d:ℝ)/(0.249*Real.log (m:ℝ))) 0)^2
def Den : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    let B := 1 + Real.log (Real.log N)
    S N ≤ c * B ∧ ∀ T : ℕ, 1 ≤ T → T ≤ N →
      |Z N T - Real.log T / S N| ≤ c * B^2
def F (N R d : ℕ) : ℝ := ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
def R (N : ℕ) := ⌊(N:ℝ)^(0.249:ℝ)⌋₊
def Lin (m d : ℕ) := max (1-Real.log (d:ℝ)/(0.249*Real.log (m:ℝ))) 0


lemma factorSum (N T d : ℕ) (hd : 0 < d) (hs : Squarefree d) (hc : d.Coprime N) :
    F N T d = (ψ d)⁻¹ * ∑ j ∈ (D N (T/d)).filter (fun j => j.Coprime d), (ψ j)⁻¹ := by
  unfold F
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

lemma ratioPhi (d K : ℕ) (hd : 0 < d) (hs : Squarefree d) (hk : d.primeFactors.card ≤ K)
    (u : ℝ) (hu : 0 < u) (hp : ∀ p ∈ d.primeFactors, u ≤ (p:ℝ)-2) :
    1 ≤ (d.totient:ℝ) * (ψ d)⁻¹ ∧ (d.totient:ℝ) * (ψ d)⁻¹ ≤ (1+u⁻¹)^K := by
  have eq : (d.totient:ℝ) * (ψ d)⁻¹ = ∏ p ∈ d.primeFactors, (1 + ((p:ℝ)-2)⁻¹) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self hd, one_mul, Nat.cast_prod, ψ, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p h ↦ ?_
    have pp : 0 < (p:ℝ)-2 := hu.trans_le (hp p h)
    rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors h), Nat.cast_one]
    field_simp
    ring
  rw [eq]
  have hlo (p : ℕ) (h : p ∈ d.primeFactors) : 1 ≤ 1 + ((p:ℝ)-2)⁻¹ :=
    le_add_of_nonneg_right (inv_nonneg.mpr (hu.le.trans (hp p h)))
  refine ⟨one_le_prod₀ hlo, ?_⟩
  calc
    _ ≤ ∏ _p ∈ d.primeFactors, (1 + u⁻¹) := by
      refine prod_le_prod₀ (fun p h ↦ zero_le_one.trans (hlo p h)) (fun p h ↦ ?_)
      gcongr
      · exact hp p h
    _ = (1 + u⁻¹)^d.primeFactors.card := prod_const _
    _ ≤ (1 + u⁻¹)^K := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hk


lemma psiNN (j : ℕ) : 0 ≤ ψ j := by
  unfold ψ
  apply Finset.prod_nonneg
  intro p hp
  apply sub_nonneg.mpr
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le

private lemma coUnion (N T d : ℕ) (hd : 0 < d) :
    Z N T - (∑ j ∈ (D N T).filter (fun j => j.Coprime d), (ψ j)⁻¹) ≤
      ∑ p ∈ d.primeFactors, F N T p := by
  unfold Z F
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := d.primeFactors)]
  apply Finset.sum_le_sum
  intro j hj
  have hj0 : 0 ≤ (ψ j)⁻¹ := inv_nonneg.mpr (psiNN j)
  have hnn : ∀ p ∈ d.primeFactors, (0 : ℝ) ≤ if p ∣ j then (ψ j)⁻¹ else 0 := by
    intro p _
    split <;> simp [hj0]
  by_cases h : j.Coprime d
  · rw [if_pos h, sub_self]
    exact Finset.sum_nonneg hnn
  · rw [if_neg h, sub_zero]
    obtain ⟨p, hpr, hpj, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hb := Finset.single_le_sum hnn (hpr.mem_primeFactors hpd hd.ne')
    rwa [if_pos hpj] at hb

lemma coprimeLoss
    (fac : ∀ N T d : ℕ, 0 < d → Squarefree d → d.Coprime N →
      F N T d = (ψ d)⁻¹ * ∑ j ∈ (D N (T/d)).filter (fun j => j.Coprime d), (ψ j)⁻¹)
    (N T d K : ℕ) (hn : Even N) (hd : 0 < d) (hk : d.primeFactors.card ≤ K)
    (u : ℝ) (hu : 0 < u) (hp : ∀ p ∈ d.primeFactors, u ≤ (p:ℝ)-2)
    (hc : d.Coprime N) :
    Z N T - (∑ j ∈ (D N T).filter (fun j => j.Coprime d), (ψ j)⁻¹) ≤
      K * u⁻¹ * Z N T := by
  have hZ : 0 ≤ Z N T := Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (psiNN j))
  refine (coUnion N T d hd).trans ?_
  calc
    _ ≤ ∑ _p ∈ d.primeFactors, u⁻¹ * Z N T := by
      apply Finset.sum_le_sum
      intro p hpd
      have hpr := Nat.prime_of_mem_primeFactors hpd
      have hpn := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hpd) hc
      rw [fac N T p hpr.pos hpr.prime.squarefree hpn]
      have hpu : u ≤ ψ p := by simpa [ψ, hpr.primeFactors] using hp p hpd
      apply mul_le_mul (inv_anti₀ hu hpu) _ _ (inv_nonneg.mpr hu.le)
      · unfold Z
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨hj',_⟩ := Finset.mem_filter.mp hj
          obtain ⟨hjt, hjc⟩ := Finset.mem_filter.mp hj'
          obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hjt
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨h1,h2.trans (Nat.div_le_self T p)⟩,hjc⟩
        · exact fun j _ _ => inv_nonneg.mpr (psiNN j)
      · exact Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (psiNN j))
    _ ≤ K * u⁻¹ * Z N T := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (K : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
        (mul_nonneg (inv_nonneg.mpr hu.le) hZ)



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

private lemma oeListBound (x : ℕ) (l : List ℕ) (h : ∀ p ∈ l, x ≤ p) :
    x ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun y hy => h y (by simp [hy])))

lemma rankBound (η : ℝ) (he : 0 < η) (N m : ℕ) (hm : m ∈ A η N) :
    rank m ≤ ⌈1/η⌉₊ := by
  obtain ⟨hI, _, _, _, _, hmin⟩ := Finset.mem_filter.mp hm
  obtain ⟨h2, hlt⟩ := Finset.mem_Ico.mp hI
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
      _ ≤ N := by exact_mod_cast hlt.le
  have hreal : (rank m : ℝ) ≤ 1/η := by
    rw [le_div_iff₀ he, mul_comm]
    exact (Real.rpow_le_rpow_left_iff hN).mp hpow
  exact_mod_cast hreal.trans (Nat.le_ceil (1/η))

lemma divBound (m : ℕ) (hm : 0 < m) : m.divisors.card ≤ 2^(rank m) := by
  have hsum : rank m = ∑ p ∈ m.primeFactors, m.factorization p := by
    have h := ArithmeticFunction.cardFactors_eq_sum_factorization (n := m)
    simpa only [rank, ArithmeticFunction.cardFactors_apply, Finsupp.sum,
      Nat.support_factorization] using h
  rw [Nat.card_divisors hm.ne', hsum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun p _ => (m.factorization p).lt_two_pow_self)



open Filter

private lemma anGrowth (c ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      1 ≤ Real.log (Real.log N) ∧
      (c^2+4)*(1+Real.log (Real.log N))^3 ≤
        min (ε / 8) (1 / 4) * (0.249 * Real.log N) := by
  let α := min (ε / 8) (1 / 4) * (0.249:ℝ)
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
    _ = _ := by unfold α; ring

private lemma anAlgebra {x y X P D U ε : ℝ}
    (he : 0 < ε) (hX : 0 < X) (hP : 0 < P) (hD : 0 ≤ D) (hd : D ≤ X)
    (hp : P ≤ X) (hgap : X-P ≤ U)
    (hu : U ≤ min (ε / 8) (1 / 4) * X)
    (hx : |x-X| ≤ U) (hy : |y-(X-D)| ≤ U) :
    |y / x - max (1 - D/P) 0| ≤ ε := by
  let t := max (1 - D/P) 0
  have ht : 0 ≤ t := le_max_right _ _
  have ht' : t ≤ 1 := max_le (sub_le_self _ (div_nonneg hD hP.le)) zero_le_one
  have hpt : P*t = max (P-D) 0 := by
    unfold t
    rw [mul_max_of_nonneg _ _ hP.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hP.ne']
  have hpt₁ : P*t ≤ X-D := by rw [hpt]; exact max_le (by linarith) (by linarith)
  have hpt₂ : P-D ≤ P*t := by rw [hpt]; exact le_max_left _ _
  have hu₁ : U ≤ (ε / 8) * X := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hX.le)
  have hu₂ : U ≤ 1 / 4 * X := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hX.le)
  have hu₀ := (abs_nonneg _).trans hx
  obtain ⟨hx₁,hx₂⟩ := abs_sub_le_iff.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_sub_le_iff.mp hy
  have hx₀ : 0 < x := by linarith
  have hε : 4 * U ≤ ε * x := by
    linarith [mul_le_mul_of_nonneg_left (show X / 2 ≤ x by linarith) he.le]
  have hut : U*t ≤ U := mul_le_of_le_one_right hu₀ ht'
  have ht₁ := mul_le_mul_of_nonneg_right (show x-P ≤ 2*U by linarith) ht
  have ht₂ := mul_le_mul_of_nonneg_right (show P-x ≤ U by linarith) ht
  change |y / x - t| ≤ ε
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hx₀]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hx₀]
    linarith

private lemma anFloor {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) (hR : d ≤ R N) :
    Real.log d ≤ 0.249 * Real.log N ∧
    |Real.log (R N / d : ℕ) - (0.249 * Real.log N - Real.log d)| ≤ 1 := by
  let T := R N / d
  have ht : 1 ≤ T := Nat.div_pos hR hd
  have hnr : 0 < (N : ℝ) := by positivity
  have hdr : 0 < (d : ℝ) := by positivity
  have htr : 0 < (T : ℝ) := by positivity
  have h₁ : (T:ℝ)*d ≤ (N:ℝ)^(0.249:ℝ) := by
    have h₀ : T*d ≤ R N := Nat.div_mul_le_self _ _
    exact (show (T:ℝ)*d ≤ R N by exact_mod_cast h₀).trans (Nat.floor_le (by positivity))
  have h₂ : (N:ℝ)^(0.249:ℝ) ≤ 2*((T:ℝ)*d) := by
    have htt : R N < T*d+d := Nat.lt_div_mul_add hd
    have h₀ : R N + 1 ≤ 2*(T*d) := by
      have hh := Nat.mul_le_mul_right d ht
      omega
    exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast h₀)
  have h₃ := Real.log_le_log (mul_pos htr hdr) h₁
  have h₄ := Real.log_le_log (Real.rpow_pos_of_pos hnr _) h₂
  rw [Real.log_mul htr.ne' hdr.ne', Real.log_rpow hnr] at h₃
  rw [Real.log_rpow hnr, Real.log_mul (by norm_num) (mul_pos htr hdr).ne',
    Real.log_mul htr.ne' hdr.ne'] at h₄
  change Real.log d ≤ _ ∧ |Real.log T - _| ≤ _
  have h₅ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have h₆ := Real.log_natCast_nonneg T
  rw [abs_le]
  exact ⟨by linarith, by linarith, by linarith⟩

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

lemma zRatio (h : Den) (sp : ∀ N, 0 < S N) (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → ∀ m : ℕ, 2 ≤ m → m ≤ N →
    (N:ℝ) ≤ (m:ℝ)*(Real.log N)^3 → ∀ d : ℕ, 1 ≤ d → d ≤ m →
    |Z N (R N / d) / Z N (R N) - Lin m d| ≤ ε := by
  obtain ⟨c,hc,M,hM⟩ := h
  obtain ⟨K,hK⟩ := anGrowth c ε he
  refine ⟨max M K, ?_⟩
  intro N hN hev m hm hmN hmL d hd _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN
  obtain ⟨hsc,hz⟩ := hM N h₁ hev
  obtain ⟨hl,hu⟩ := hK N h₂
  let B := 1 + Real.log (Real.log N)
  have hb : 1 ≤ B := by unfold B; linarith
  have hN' : 2 ≤ N := hm.trans hmN
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hmp : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hnp : 0 < (N:ℝ) := by linarith
  have hnr := Real.log_pos hNr
  have hmr := Real.log_pos hmp
  have hP : 0 < 0.249 * Real.log m := by positivity
  have hX : 0 < 0.249 * Real.log N := by positivity
  have hp : 0.249 * Real.log m ≤ 0.249 * Real.log N :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hmN)) (by norm_num)
  by_cases hR : d ≤ R N
  · have hRn : R N ≤ N := by
      have hfl : (R N : ℝ) ≤ (N:ℝ)^(0.249:ℝ) := Nat.floor_le (by positivity)
      exact_mod_cast hfl.trans (Real.rpow_le_self_of_one_le hNr.le (by norm_num))
    have hR1 := hd.trans hR
    have hT : 1 ≤ R N / d := Nat.div_pos hR hd
    obtain ⟨hD,hdL⟩ := anFloor hN' hd hR
    have hRlog := (anFloor hN' (d:=1) le_rfl hR1).2
    rw [Nat.div_one, Nat.cast_one, Real.log_one, sub_zero] at hRlog
    have hx := anDen (sp N) hc hb hsc (hz _ hR1 hRn) hRlog
    have hy := anDen (sp N) hc hb hsc
      (hz _ hT ((Nat.div_le_self _ _).trans hRn)) hdL
    have hgap : 0.249 * Real.log N - 0.249 * Real.log m ≤ (c^2+4)*B^3 := by
      have hL := Real.log_le_log hnp hmL
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hL
      norm_num at hL
      have hB : B ≤ B^3 := by
        calc
          B = B^1 := by ring
          _ ≤ B^3 := pow_le_pow_right₀ hb (by decide)
      have hB' : Real.log (Real.log N) ≤ B := by unfold B; linarith
      linarith [mul_nonneg (sq_nonneg c) (show 0 ≤ B^3 by positivity)]
    have hr := anAlgebra he hX hP (Real.log_natCast_nonneg d) hD hp hgap hu hx hy
    rw [mul_div_mul_left _ _ (sp N).ne'] at hr
    exact hr
  · have hlt := lt_of_not_ge hR
    have hnd : (N:ℝ)^(0.249:ℝ) < (d:ℝ) := Nat.lt_of_floor_lt hlt
    have hL := Real.log_le_log (Real.rpow_pos_of_pos hnp _) hnd.le
    rw [Real.log_rpow hnp] at hL
    have hlin : Lin m d = 0 := by
      exact max_eq_right (sub_nonpos.mpr ((one_le_div hP).mpr (hp.trans hL)))
    have hZ : Z N (R N / d) = 0 := by
      simp [Z, D, Nat.div_eq_of_lt hlt]
    rw [hZ, zero_div, hlin, sub_zero, abs_zero]
    exact he.le


private lemma geoUnit (η : ℝ) (hη : 0 < η) (N m : ℕ) (hm : m ∈ A η N) :
    H (η / 2) N m = 1 := by
  let T := ⌊(N:ℝ)^(η/2)⌋₊
  obtain ⟨hn,hf⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hN : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have ht : 1 ≤ T := Nat.le_floor (by simpa using Real.one_le_rpow hN.le (half_pos hη).le)
  have hu' : (T:ℝ) < m.minFac :=
    (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(η/2))).trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt hN (half_lt_self hη)).trans_le hf.2.2.2.2)
  have h1 : 1 ∈ D N T := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,ht⟩,by simp⟩
  have hnz : 0 < Z N T := by
    unfold Z
    apply sum_pos'
    · intro d _
      apply inv_nonneg.mpr
      apply prod_nonneg
      intro p hp
      exact sub_nonneg.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    · exact ⟨1, h1, by simp [ψ]⟩
  have hD : (D N T).filter (fun d => d ∣ m) = {1} := by
    ext d
    rw [mem_singleton, mem_filter]
    constructor
    · rintro ⟨hd,hdm⟩
      obtain ⟨hx,hy⟩ := mem_Icc.mp (mem_filter.mp hd).1
      by_contra h
      have : m.minFac ≤ T := (Nat.minFac_le_of_dvd (by omega : 2 ≤ d) hdm).trans hy
      exact hu'.not_ge (by exact_mod_cast this)
    · rintro rfl
      exact ⟨h1,one_dvd _⟩
  change (∑ d ∈ (D N T).filter (fun d => d ∣ m), (ArithmeticFunction.moebius d : ℝ) *
    (d.totient:ℝ) / Z N T * F N T d)^2 = 1
  have hF : F N T 1 = Z N T := by simp [F, Z]
  rw [hD, sum_singleton, hF, ArithmeticFunction.moebius_apply_one, Nat.totient_one]
  simp [hnz.ne']

private lemma geoW (db : ∀ m : ℕ, 0 < m → Squarefree m → m.divisors.card ≤ 2^(rank m))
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

lemma finish (sp : ∀ N, 0 < S N)
    (point : ∀ η : ℝ, 0 < η → η ≤ 0.01 → ∀ ε : ℝ, 0 < ε →
        ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        ∀ m ∈ A η N, |H 0.249 N m - w m| ≤ ε)
    (db : ∀ m : ℕ, 0 < m → Squarefree m → m.divisors.card ≤ 2^(rank m)) :
    (by
      classical
      exact
        let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
          if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
        let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
          let x := lift k u y
          if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
        let Upper : Prop :=
          ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → η ≤ 0.01 →
          ∀ f : (Fin (k+1) → ℝ) → ℝ,
            let U := {x : Fin (k+1) → ℝ | (∀ i, 0 < x i) ∧ (∑ i, x i) = 1}
            ContinuousOn f U → (∀ x ∈ U, 0 ≤ f x) →
            (∀ x ∈ U, ∀ σ : Equiv.Perm (Fin (k+1)), f (x ∘ σ) = f x) →
            let B := fun N => (A η N).filter (fun n => n.primeFactorsList.length = k+1)
            let X := fun (n : ℕ) (i : Fin (k+1)) => Real.log (n.primeFactorsList[i.val]?.getD 1) / Real.log n
            let I := mass k 1 (fun x => if ∀ i, η ≤ x i then f x else 0)
            MeasureTheory.Integrable I ∧
            ∀ g : ℝ, 0 < g → g < 1/4 →
          ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
             (∑ n ∈ B N, f (X n) * H g N (N-n)) ≤ ((∫ y, I y)/g+ε)*Y N
        Upper →
        ∀ η : ℝ, 0 < η → η ≤ 0.01 →
        ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
          let B := (A η N).filter (fun m => 2 ≤ rank m)
          (∀ m ∈ B, |H 0.249 N m - w m| ≤ ε) ∧
          (∑ n ∈ (A η N).filter (fun n => (rank n = 2 ∨ rank n = 3) ∧ N-n ∈ B),
             W n * |H 0.249 N (N-n) - w (N-n)|) ≤ ε * Y N) := by
  classical
  intro lift mass Upper upper η hη hη' ε hε
  have hY (N : ℕ) : 0 ≤ Y N :=
    div_nonneg (mul_nonneg (sp N).le (Nat.cast_nonneg _)) (sq_nonneg _)
  let T := fun k N => (A η N).filter (fun n => rank n = k+1 ∧ N-n ∈ A η N)
  have cnt (k : ℕ) (hk : 1 ≤ k) :
      ∃ d : ℝ, 0 < d ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        ((T k N).card:ℝ) ≤ d * Y N := by
    let I := mass k 1 (fun x => if ∀ i, η ≤ x i then 1 else 0)
    let c := (∫ y, I y) / (η/2) + 1
    have hu := upper k hk η hη hη' (fun _ => 1) continuousOn_const
      (fun _ _ => zero_le_one) (fun _ _ _ => rfl)
    obtain ⟨M,hM⟩ := hu.2 (η/2) (half_pos hη) (by linarith) 1 one_pos
    refine ⟨|c|+1, by positivity, M, ?_⟩
    intro N hN hE
    let V := (A η N).filter (fun n => rank n = k+1)
    have hh : (∑ n ∈ V, (1:ℝ) * H (η/2) N (N-n)) ≤ c * Y N := hM N hN hE
    have hsub : T k N ⊆ V := by
      intro n hn
      obtain ⟨h,hk',_⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨h,hk'⟩
    calc
      _ = ∑ _ ∈ T k N, (1:ℝ) := by simp
      _ = ∑ n ∈ T k N, (1:ℝ)*H (η/2) N (N-n) := by
        refine sum_congr rfl fun n hn => ?_
        rw [geoUnit η hη N (N-n) (mem_filter.mp hn).2.2, one_mul]
      _ ≤ ∑ n ∈ V, (1:ℝ)*H (η/2) N (N-n) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro n _ _
        rw [one_mul]
        exact sq_nonneg _
      _ ≤ c * Y N := hh
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (hY N)
  obtain ⟨a,ha,M,hM⟩ := cnt 1 le_rfl
  obtain ⟨b,hb,P,hP⟩ := cnt 2 (by decide)
  let e := ε / (8*(a+b))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨U,hU⟩ := point η hη hη' ε hε
  obtain ⟨V,hV⟩ := point η hη hη' e he
  refine ⟨M+P+U+V, ?_⟩
  intro N hN hE B
  refine ⟨fun m hm => hU N (by omega) hE m (mem_filter.mp hm).1, ?_⟩
  let E := (A η N).filter (fun n => (rank n = 2 ∨ rank n = 3) ∧ N-n ∈ B)
  have hsub : E ⊆ T 1 N ∪ T 2 N := by
    intro n hn
    obtain ⟨hn,hk,hm⟩ := mem_filter.mp hn
    have hm' : N-n ∈ A η N := (mem_filter.mp hm).1
    rcases hk with h|h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hn,h,hm'⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hn,h,hm'⟩))
  have hcard : (E.card:ℝ) ≤ (a+b)*Y N := by
    rw [add_mul]
    apply le_trans _ (add_le_add (hM N (by omega) hE) (hP N (by omega) hE))
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  calc
    _ ≤ ∑ _ ∈ E, (8:ℝ)*e := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn,hk,hm⟩ := mem_filter.mp hn
      obtain ⟨hl,hf⟩ := mem_filter.mp hn
      have hw := geoW db n (mem_Ico.mp hl).1 hf.1 (by omega)
      have hm' : N-n ∈ A η N := (mem_filter.mp hm).1
      exact mul_le_mul hw (hV N (by omega) hE _ hm') (abs_nonneg _) (by norm_num)
    _ = (E.card:ℝ) * (8*e) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((a+b)*Y N) * (8*e) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ε * Y N := by
      unfold e
      have h : 0 < a+b := by positivity
      field_simp
open Filter Topology

private lemma transferLimit (K : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ (1+u⁻¹)^K ≤ 1+δ ∧ K * u⁻¹ ≤ δ := by
  have h : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun u : ℝ => (1+u⁻¹)^K) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add h).pow K
  have h2 : Tendsto (fun u : ℝ => K * u⁻¹) atTop (𝓝 0) := by simpa using h.const_mul (K:ℝ)
  exact ((eventually_gt_atTop 0).and ((h1.eventually (ge_mem_nhds (by linarith : (1:ℝ) < 1+δ))).and
    (h2.eventually (ge_mem_nhds hd)))).exists

private lemma transferErr (x y t z δ : ℝ)
    (hx : 1 ≤ x) (hx' : x ≤ 1+δ) (hy : 0 ≤ y) (hy' : y ≤ t) (ht : t ≤ 1)
    (hl : t-y ≤ δ) (hz : |t-z| ≤ δ) : |x*y-z| ≤ 2*δ := by
  obtain ⟨ha,hb⟩ := abs_le.mp hz
  have hs : 0 ≤ δ := by linarith
  have hm := mul_le_mul_of_nonneg_left (hy'.trans ht) hs
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_right hx hy]
  · linarith [mul_le_mul_of_nonneg_right hx' hy]

private lemma transferSquare (I : Finset ℕ) (f g : ℕ → ℝ) (B δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hB : (I.card:ℝ) ≤ B)
    (hf : ∀ i ∈ I, |f i - g i| ≤ 2*δ) (hg : ∀ i ∈ I, |g i| ≤ 1) :
    |(∑ i ∈ I, f i)^2 - (∑ i ∈ I, g i)^2| ≤ 8*B^2*δ := by
  have bb : 0 ≤ B := (Nat.cast_nonneg _).trans hB
  have dif : |(∑ i ∈ I, f i) - ∑ i ∈ I, g i| ≤ 2*B*δ := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum hf).trans
    rw [sum_const,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hB hδ.le]
  have gg : |∑ i ∈ I, g i| ≤ B := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum hg).trans (by simpa)
  have plus : |(∑ i ∈ I, f i) + ∑ i ∈ I, g i| ≤ 4*B := by
    have hh := abs_le.mp dif
    have hq := abs_le.mp gg
    have hl := mul_le_mul_of_nonneg_left hδ' bb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [sq_sub_sq,abs_mul]
  calc
    _ ≤ 4*B*(2*B*δ) := mul_le_mul plus dif (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma transferZ (nn : ∀ j, 0 ≤ ψ j) (N T : ℕ) (ht : 1 ≤ T) : 0 < Z N T := by
  have hm : 1 ∈ D N T := by simp [D,ht]
  have h := single_le_sum (f := fun j => (ψ j)⁻¹)
      (fun j _ => inv_nonneg.mpr (nn j)) hm
  exact lt_of_lt_of_le (by simp [ψ]) h

private lemma transferExp (N m : ℕ) (hm : 0 < m)
    (hs : Squarefree m) (hc : m.Coprime N) :
    H 0.249 N m = (∑ d ∈ m.divisors,
      (ArithmeticFunction.moebius d:ℝ) * ((d.totient:ℝ) * F N (R N) d / Z N (R N)))^2 := by
  let J := (D N (R N)).filter fun d => d ∣ m
  have sub : J ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hm.ne'⟩
  let f := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ) * d.totient /
    Z N (R N) * F N (R N) d
  change (∑ d ∈ J, f d)^2 = _
  congr 1
  refine sum_subset_zero_on_sdiff sub ?_ ?_
  · intro d hd
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hd
    have dv := (Nat.mem_divisors.mp h1).1
    have dp := Nat.pos_of_dvd_of_pos dv hm
    have hlt : R N < d := by
      by_contra! hh
      exact h2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨dp,hh⟩,
        hs.squarefree_of_dvd dv,hc.of_dvd_left dv⟩,dv⟩)
    have eq : (D N (R N)).filter (fun k => d ∣ k) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨hk,hdv⟩ := mem_filter.mp hk
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_filter.mp hk).1
      exact (not_lt.mpr ((Nat.le_of_dvd hlo hdv).trans hhi)) hlt
    simp [F,eq]
  · intro d hd
    unfold f
    ring

set_option maxHeartbeats 1200000 in
private lemma pointAux (zr : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    ∀ m : ℕ, 2 ≤ m → m ≤ N → (N:ℝ) ≤ (m:ℝ)*(Real.log N)^3 → ∀ d : ℕ, 1 ≤ d → d ≤ m →
    |Z N (R N / d) / Z N (R N) - Lin m d| ≤ ε)
    (divB : ∀ m : ℕ, 0 < m → m.divisors.card ≤ 2^(rank m))
    (rankB : ∀ η : ℝ, 0 < η → ∀ N m : ℕ, m ∈ A η N → rank m ≤ ⌈1/η⌉₊)
    (η : ℝ) (he : 0 < η) (_ : η ≤ 0.01) (ε : ℝ) (hep : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → ∀ m ∈ A η N, |H 0.249 N m - w m| ≤ ε := by
  let K := ⌈1/η⌉₊
  let B := (2:ℝ)^K
  have bp : 0 < B := by unfold B; positivity
  let δ := min 1 (ε/(8*B^2))
  have dp : 0 < δ := by unfold δ; positivity
  have dd : 8*B^2*δ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*B^2)).mp (min_le_right _ _)
  obtain ⟨u,hu,hu1,hu2⟩ := transferLimit K δ dp
  obtain ⟨M,hM⟩ := zr δ dp
  have hp := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M',hM'⟩ := eventually_atTop.1 (hp.eventually (eventually_ge_atTop (u+2)))
  refine ⟨max M M', ?_⟩
  intro N hn hEven m hm
  have hmn := (mem_Ico.mp (mem_filter.mp hm).1)
  have mp : 0 < m := by omega
  have hp' : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hr : 1 ≤ R N :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hp' (by norm_num))
  have zp := transferZ psiNN N (R N) hr
  obtain ⟨hs,hc,hmn',_,hmin⟩ := (mem_filter.mp hm).2
  have rk : rank m ≤ K := rankB η he N m hm
  have cb : (m.divisors.card:ℝ) ≤ B := by
    have ht : m.divisors.card ≤ 2^K :=
      (divB m mp).trans (Nat.pow_le_pow_right (by decide) rk)
    unfold B
    exact_mod_cast ht
  have ma (d : ℕ) : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  rw [transferExp N m mp hs hc]
  unfold w
  refine (transferSquare _ _ _ B δ dp (min_le_left _ _) cb ?_ ?_).trans dd
  · intro d hd
    have dv := (Nat.mem_divisors.mp hd).1
    have dpos := Nat.pos_of_dvd_of_pos dv mp
    have ds := hs.squarefree_of_dvd dv
    have dc := hc.of_dvd_left dv
    have hk : d.primeFactors.card ≤ K := by
      apply (card_le_card (Nat.primeFactors_mono dv mp.ne')).trans
      rw [← Nat.toFinset_factors]
      exact (List.toFinset_card_le _).trans rk
    have hpr (p : ℕ) (hp : p ∈ d.primeFactors) : u ≤ (p:ℝ)-2 := by
      have h1 : u+2 ≤ (N:ℝ)^η := hM' N (by omega)
      have h2 := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
        ((Nat.dvd_of_mem_primeFactors hp).trans dv)
      exact le_sub_iff_add_le.mpr ((h1.trans hmin).trans (by exact_mod_cast h2))
    obtain ⟨hx,hx'⟩ := ratioPhi d K dpos ds hk u hu hpr
    let T := R N / d
    let V := (D N T).filter (fun j => j.Coprime d)
    let v := ∑ j ∈ V, (ψ j)⁻¹
    have nv : 0 ≤ v := sum_nonneg (fun j _ => inv_nonneg.mpr (psiNN j))
    have vz : v ≤ Z N T := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun j _ _ => inv_nonneg.mpr (psiNN j))
    have sub : D N T ⊆ D N (R N) := by
      intro j hj
      obtain ⟨hh,hj⟩ := mem_filter.mp hj
      obtain ⟨hl,hu⟩ := mem_Icc.mp hh
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans (Nat.div_le_self _ _)⟩,hj⟩
    have zu : Z N T ≤ Z N (R N) := sum_le_sum_of_subset_of_nonneg sub
      (fun j _ _ => inv_nonneg.mpr (psiNN j))
    have loss : Z N T / Z N (R N) - v / Z N (R N) ≤ δ := by
      rw [← sub_div]
      apply (div_le_iff₀ zp).mpr
      exact (coprimeLoss factorSum N T d K hEven dpos hk u hu hpr dc).trans
        (mul_le_mul hu2 zu (nv.trans vz) dp.le)
    have hh := transferErr _ _ _ _ _ hx (hx'.trans hu1) (div_nonneg nv zp.le)
      (div_le_div_of_nonneg_right vz zp.le) ((div_le_one zp).mpr zu) loss
      (hM N (by omega) hEven m hmn.1 hmn.2.le hmn' d dpos (Nat.le_of_dvd mp dv))
    rw [← mul_sub, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (ma d)).trans
    rw [factorSum N (R N) d dpos ds dc, ← mul_assoc, mul_div_assoc]
    exact hh
  · intro d hd
    have dpos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 mp
    have im : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have it := Real.log_nonneg (by exact_mod_cast dpos : 1 ≤ (d:ℝ))
    have ii := Real.log_nonneg im
    rw [abs_mul, abs_of_nonneg (le_max_right _ (0:ℝ))]
    apply (mul_le_of_le_one_left (le_max_right _ _) (ma d)).trans
    exact max_le (sub_le_self _ (by positivity)) zero_le_one
end SelTr
end

theorem Conjectures.Goldbach.RoughSelbergWeightTransfer : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
    let A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let H := fun (g : ℝ) (N m : ℕ) =>
      let R := ⌊(N:ℝ)^g⌋₊
      let c := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
        ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
      (∑ d ∈ (D N R).filter (fun d => d ∣ m), c d)^2
    let rank := fun n : ℕ => n.primeFactorsList.length
    let W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
    let w := fun m : ℕ =>
      (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d:ℝ) *
        max (1-Real.log (d:ℝ)/(0.249*Real.log (m:ℝ))) 0)^2
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let Den : Prop :=
      ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        let B := 1 + Real.log (Real.log N)
        S N ≤ c * B ∧ ∀ T : ℕ, 1 ≤ T → T ≤ N →
          |Z N T - Real.log T / S N| ≤ c * B^2
    let Upper : Prop :=
      ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → η ≤ 0.01 →
      ∀ f : (Fin (k+1) → ℝ) → ℝ,
        let U := {x : Fin (k+1) → ℝ | (∀ i, 0 < x i) ∧ (∑ i, x i) = 1}
        ContinuousOn f U → (∀ x ∈ U, 0 ≤ f x) →
        (∀ x ∈ U, ∀ σ : Equiv.Perm (Fin (k+1)), f (x ∘ σ) = f x) →
        let B := fun N => (A η N).filter (fun n => n.primeFactorsList.length = k+1)
        let X := fun (n : ℕ) (i : Fin (k+1)) => Real.log (n.primeFactorsList[i.val]?.getD 1) / Real.log n
        let I := mass k 1 (fun x => if ∀ i, η ≤ x i then f x else 0)
        MeasureTheory.Integrable I ∧
        ∀ g : ℝ, 0 < g → g < 1/4 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
         (∑ n ∈ B N, f (X n) * H g N (N-n)) ≤ ((∫ y, I y)/g+ε)*Y N
    Den → Upper →
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      let B := (A η N).filter (fun m => 2 ≤ rank m)
      (∀ m ∈ B, |H 0.249 N m - w m| ≤ ε) ∧
      (∑ n ∈ (A η N).filter (fun n => (rank n = 2 ∨ rank n = 3) ∧ N-n ∈ B),
         W n * |H 0.249 N (N-n) - w (N-n)|) ≤ ε * Y N) := by
  classical
  intro C S Y A D ψ Z H rank W w lift mass Den Upper hd hu
  exact SelTr.finish SelTr.sPos
    (SelTr.pointAux (SelTr.zRatio hd SelTr.sPos) SelTr.divBound SelTr.rankBound)
    (fun m hm _ => SelTr.divBound m hm) hu
