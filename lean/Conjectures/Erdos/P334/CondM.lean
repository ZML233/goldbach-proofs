import Conjectures.Erdos.P334.Weights
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetLem23CharacterSumsV2

/- The small-modulus hypothesis uses the pure sieve, including for the principal
   character. The prime-band hypothesis is a separate input.
   The target is KcThm26.CondM from KcTargetThm26BilinearV2.Defs.
   The phase estimates and Abel inequality are KcCharacterSums.phase_norm,
   phase_step and abel_bound from KcTargetLem23CharacterSumsV2. -/
noncomputable section
open Finset KcSieveParameters KcCharacterSums
open scoped Classical

namespace PD334

/-- Cancellation of the identical density in the weighted and unweighted counts. -/
lemma center_error (D X : Finset ℕ) (Z R F : ℝ)
    (hbase : |(X.card : ℝ) - Z| ≤ R + F)
    (hd : ∀ d ∈ D, |((X.filter (fun m => d ∣ m)).card : ℝ) - Z * (1 / d : ℝ)| ≤
      R * (1 / d : ℝ) + F) :
    |∑ m ∈ X, (wt D m - mass D)| ≤
      2 * mass D * R + ((D.card : ℝ) + mass D) * F := by
  have hw : |(∑ m ∈ X, wt D m) - Z * mass D| ≤ R * mass D + D.card * F := by
    rw [wt_sum_comm, mass, mul_sum, ← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hd).trans ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hu : |mass D * ((X.card : ℝ) - Z)| ≤ mass D * (R + F) := by
    rw [abs_mul, abs_of_nonneg (mass_nonneg D)]
    exact mul_le_mul_of_nonneg_left hbase (mass_nonneg D)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have he : (∑ m ∈ X, wt D m) - X.card * mass D =
      ((∑ m ∈ X, wt D m) - Z * mass D) - mass D * ((X.card : ℝ) - Z) := by ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add hw hu).trans (le_of_eq (by ring)))

/-- The class r need not be a unit. If the class has no clean member its sum is zero. -/
theorem center_class {ζ ν H : ℝ} {N M u v q : ℕ} {D : Finset ℕ}
    (E : Estimates ζ ν H N) (hQ : 0 < q) (r : ℕ) (hu : M ≤ u) (hv : v ≤ 2 * M)
    (huv : u ≤ v)
    (hD : ∀ d ∈ D, 0 < d ∧ q.Coprime d ∧ clean (sieveSet ζ N) d) :
    |∑ m ∈ (Ioc u v).filter (fun m => m % q = r % q), centered (sieveSet ζ N) D M m| ≤
      2 * mass D * (((v - u : ℕ) : ℝ) / q * Real.log (N : ℝ) ^ (-H)) +
        ((D.card : ℝ) + mass D) * (N : ℝ) ^ ν := by
  let S := sieveSet ζ N
  let P := away S q
  let X := sifted S q r u v
  let Y := ((v - u : ℕ) : ℝ) / q
  let L := Real.log (N : ℝ)
  have hid : (∑ m ∈ (Ioc u v).filter (fun m => m % q = r % q), centered S D M m) =
      ∑ m ∈ X, (wt D m - mass D) := by
    unfold X sifted
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_Ioc.mp hm
    have hmM : m ∈ Ioc M (2 * M) := mem_Ioc.mpr ⟨hu.trans_lt hm'.1, hm'.2.trans hv⟩
    by_cases hr : m % q = r % q <;> simp [centered, hr, hmM]
  rw [hid]
  by_cases hn : X.Nonempty
  · obtain ⟨b, hb⟩ := hn
    have hb' := (mem_filter.mp hb).2
    have hr : ∀ p ∈ S, p ∣ q → ¬ p ∣ r := by
      intro p hp hq hpr
      exact hb'.2 p hp (((show b ≡ r [MOD q] from hb'.1).dvd_iff hq).mpr hpr)
    have hP : P ⊆ sieveSet ζ N := filter_subset _ _
    have hqP : clean P q := fun _ hp => (mem_filter.mp hp).2
    have heq : X = sifted P q r u v := by
      ext m
      simp only [X, sifted, mem_filter]
      exact and_congr_right fun _ => and_congr_right fun hm => clean_away hr hm
    apply center_error D X (Y * density P) (Y * L ^ (-H)) ((N : ℝ) ^ ν)
    · rw [heq]
      exact class_sieve E hP q r u v hQ huv hqP
    · intro d hd
      obtain ⟨hd0, hqd, hsd⟩ := hD d hd
      obtain ⟨s, hs⟩ := join_class hqd r
      have hav : clean P (q * d) := by
        intro p hp h
        exact ((sieve_primes E p (hP hp)).1.dvd_mul.mp h).elim
          (hqP p hp) (hsd p (hP hp))
      have hset : X.filter (fun m => d ∣ m) = sifted P (q * d) s u v := by
        ext m
        rw [heq]
        simp only [sifted, mem_filter, ← hs m]
        tauto
      have hdiv : ((v-u : ℕ) : ℝ) / ((q*d : ℕ) : ℝ) = Y * (1 / d : ℝ) := by
        rw [Nat.cast_mul, show Y = ((v-u : ℕ) : ℝ) / q from rfl, div_mul_div_comm, mul_one]
      have hh := class_sieve E hP (q*d) s u v (Nat.mul_pos hQ hd0) huv hav
      rw [hdiv, mul_right_comm Y _ (density P), mul_right_comm Y _ (Real.log (N : ℝ) ^ (-H))] at hh
      rw [hset]
      exact hh
  · have hm := mass_nonneg D
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, abs_zero]
    positivity

lemma character_bound {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ℕ → ℝ) (X : Finset ℕ) (R : ℝ)
    (h : ∀ r : ℕ, |∑ m ∈ X.filter (fun m => m % q = r % q), f m| ≤ R) :
    ‖∑ m ∈ X, (f m : ℂ) * ξ (m : ZMod q)‖ ≤ (q : ℝ) * R := by
  have hmaps : ∀ m ∈ X, m % q ∈ range q := fun m _ =>
    mem_range.mpr (Nat.mod_lt m (NeZero.pos q))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ range q, R := by
      refine sum_le_sum fun r hr => ?_
      have hrq := Nat.mod_eq_of_lt (mem_range.mp hr)
      have he : (∑ m ∈ X.filter (fun m => m % q = r), (f m : ℂ) * ξ (m : ZMod q)) =
          ((∑ m ∈ X.filter (fun m => m % q = r), f m : ℝ) : ℂ) * ξ (r : ZMod q) := by
        rw [Complex.ofReal_sum, sum_mul]
        refine sum_congr rfl fun m hm => ?_
        have hcast : (m : ZMod q) = (r : ZMod q) := by
          rw [← ZMod.natCast_mod m q, (mem_filter.mp hm).2]
        rw [hcast]
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb := h r
      rw [hrq] at hb
      exact (mul_le_of_le_one_right (abs_nonneg _) (ξ.norm_le_one _)).trans hb
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- After summing classes, q cancels from the relative error only. -/
theorem prefix_bound {ζ ν H : ℝ} {N M u v q : ℕ} [NeZero q] {D : Finset ℕ}
    (E : Estimates ζ ν H N) (ξ : DirichletCharacter ℂ q)
    (hu : M ≤ u) (hv : v ≤ 2 * M) (huv : u ≤ v)
    (hD : ∀ d ∈ D, 0 < d ∧ q.Coprime d ∧ clean (sieveSet ζ N) d) :
    ‖∑ m ∈ Ioc u v, alpha (sieveSet ζ N) D M m * ξ (m : ZMod q)‖ ≤
      2 * mass D * M * Real.log (N : ℝ) ^ (-H) +
        q * ((D.card : ℝ) + mass D) * (N : ℝ) ^ ν := by
  have hq : 0 < q := NeZero.pos q
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hM : ((v - u : ℕ) : ℝ) ≤ M := by exact_mod_cast (show v - u ≤ M by omega)
  refine (character_bound ξ (centered (sieveSet ζ N) D M) (Ioc u v) _
    (fun r => center_class E hq r hu hv huv hD)).trans ?_
  rw [mul_add, ← mul_assoc (q : ℝ) ((D.card : ℝ) + mass D)]
  refine add_le_add ?_ le_rfl
  have hm := mass_nonneg D
  have hL : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one E.log_large
  calc
    _ = 2 * mass D * ((v-u : ℕ) : ℝ) * Real.log (N : ℝ) ^ (-H) := by
      field_simp
    _ ≤ _ := by gcongr

lemma phase_eq_cpow {m : ℕ} (hm : 0 < m) (t : ℝ) :
    phase m t = (m : ℂ) ^ (Complex.I * (t : ℂ)) := by
  rw [phase, Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne')]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg m), Complex.ofReal_mul]
  ring

lemma ioc_range (f : ℕ → ℂ) (u v : ℕ) :
    ∑ m ∈ Ioc u v, f m = ∑ j ∈ range (v-u), f (u + 1 + j) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range,
      show v + 1 - (u + 1) = v - u by omega]

lemma abel_interval (f : ℕ → ℂ) {u v M : ℕ} (hM : 3 ≤ M) (hu : M ≤ u)
    (hv : v ≤ 2*M) (huv : u ≤ v) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ x, u ≤ x → x ≤ v → ‖∑ m ∈ Ioc u x, f m‖ ≤ R) (t : ℝ) :
    ‖∑ m ∈ Ioc u v, f m * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ R * (1 + |t|) := by
  let a := fun j : ℕ => f (u + 1 + j)
  let g := fun j : ℕ => phase (u + 1 + j) t
  have hb' : ∀ k ≤ v-u, ‖∑ j ∈ range k, a j‖ ≤ R := by
    intro k hk
    have h := hb (u+k) (by omega) (by omega)
    rw [ioc_range, show u + k - u = k by omega] at h
    exact h
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hg : ∑ j ∈ range (v-u), ‖g (j+1) - g j‖ ≤ |t| := by
    calc
      _ ≤ ∑ _j ∈ range (v-u), |t| / M := by
        refine sum_le_sum fun j _ => ?_
        unfold g
        rw [← Nat.add_assoc (u+1) j 1]
        refine (phase_step (show 3 ≤ u + 1 + j by omega) t).trans ?_
        exact div_le_div_of_nonneg_left (abs_nonneg _) hM0
          (Nat.cast_le.mpr (show M ≤ u + 1 + j by omega))
      _ = ((v-u : ℕ) : ℝ) * (|t| / M) := by rw [sum_const, nsmul_eq_mul, card_range]
      _ ≤ (M : ℝ) * (|t| / M) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by omega : v - u ≤ M)) (by positivity)
      _ = _ := by field_simp
  have heq : (∑ m ∈ Ioc u v, f m * ((m : ℂ) ^ (Complex.I * (t : ℂ)))) =
      ∑ j ∈ range (v-u), a j * g j := by
    rw [ioc_range]
    refine sum_congr rfl fun j _ => ?_
    exact congrArg (fun z => f (u + 1 + j) * z)
      (phase_eq_cpow (m := u+1+j) (by omega) t).symm
  rw [heq]
  refine (abel_bound a g (v-u) R hb').trans (mul_le_mul_of_nonneg_left ?_ hR)
  have hg1 : ‖g (v-u)‖ = 1 := phase_norm _ _
  rw [hg1]
  exact add_le_add le_rfl hg

/-- The single scalar inequality is the last line of the error budget.
    It only involves N, M, the size and harmonic mass of D and fixed exponents. -/
theorem condM_of_sieve {ζ ν H A₀ A₁ : ℝ} {N M : ℕ} {D : Finset ℕ}
    (E : Estimates ζ ν H N) (hM : 3 ≤ M)
    (hD : ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log (N : ℝ) ^ A₀ →
      ∀ d ∈ D, 0 < d ∧ q.Coprime d ∧ clean (sieveSet ζ N) d)
    (hsize : let L := Real.log (N : ℝ)
             (2 * mass D * M * L ^ (-H) +
               L ^ A₀ * ((D.card : ℝ) + mass D) * (N : ℝ) ^ ν) * (1 + L ^ A₁) ≤
               (M : ℝ) * L ^ (-A₁)) :
    KcThm26.CondM N A₀ A₁ M (alpha (sieveSet ζ N) D M) := by
  intro q hq ξ hqL t ht u v hu hv
  let L := Real.log (N : ℝ)
  let R := 2 * mass D * M * L ^ (-H) +
    L ^ A₀ * ((D.card : ℝ) + mass D) * (N : ℝ) ^ ν
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one E.log_large
  have hm := mass_nonneg D
  have hR : 0 ≤ R := by unfold R; positivity
  rcases lt_or_ge v u with h | h
  · rw [Ioc_eq_empty_of_le h.le, sum_empty, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL.le _)
  refine (abel_interval (fun m => alpha (sieveSet ζ N) D M m * ξ (m : ZMod q))
    hM hu hv h hR ?_ t).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hR).trans hsize)
  intro x hx hxv
  refine (prefix_bound E ξ hu (hxv.trans hv) hx (hD q (NeZero.pos q) hqL)).trans ?_
  unfold R L
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hqL (by positivity)) (by positivity))

/- Passing from an arbitrary divisor set to pool uses the prime description
   of PA in KcSieveInterior.sieveM_mem_PA from InteriorArithmetic. -/

open KcSieveInterior

lemma condM_pool_card {N y : ℕ} {T upper : ℝ} (hu : 0 ≤ upper) :
    ((pool N y T upper).card : ℝ) ≤ upper := by
  have hs : pool N y T upper ⊆ Icc 1 ⌊upper⌋₊ := by
    intro d hd
    obtain ⟨hd', _, hle, _⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd').1, Nat.le_floor hle⟩
  have hc : (pool N y T upper).card ≤ ⌊upper⌋₊ := by
    simpa [Nat.card_Icc] using card_le_card hs
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hu)

/-- Small moduli and all sieve primes avoid each selected divisor. Target
    primes are excluded directly by the coprimality test in pool. -/
lemma condM_pool_data {N y q d : ℕ} {T upper ζ : ℝ}
    (hz : zz ζ N ≤ T) (hq : 0 < q) (hqT : (q : ℝ) ≤ T) (hd : d ∈ pool N y T upper) :
    0 < d ∧ q.Coprime d ∧ clean (sieveSet ζ N) d := by
  obtain ⟨hI, _, _, hdN, hp⟩ := mem_filter.mp hd
  refine ⟨(mem_Icc.mp hI).1, Nat.coprime_of_dvd ?_, ?_⟩
  · intro p hpr hpq hpd
    have hpT := (Nat.cast_le.mpr (Nat.le_of_dvd hq hpq)).trans hqT
    exact (not_lt_of_ge hpT) (hp p hpr hpd).1
  · intro p hps hpd
    rcases mem_union.mp hps with ha | hn
    · have hpa := sieveM_mem_PA ha
      exact (not_lt_of_ge (hpa.2.2.2.trans hz)) (hp p hpa.1 hpd).1
    · exact (Nat.prime_of_mem_primeFactors hn).ne_one
        (Nat.eq_one_of_dvd_coprimes hdN hpd (Nat.dvd_of_mem_primeFactors hn))

/-- The pool version involves only real scalar conditions at the chosen N. -/
theorem condM_of_pool {ζ ν H A₀ A₁ T upper : ℝ} {N M : ℕ} (y : ℕ)
    (E : Estimates ζ ν H N) (hM : 3 ≤ M)
    (hz : zz ζ N ≤ T) (hqT : Real.log (N : ℝ) ^ A₀ ≤ T) (hu : 0 ≤ upper)
    (hsize : let L := Real.log (N : ℝ)
             (4 * (M : ℝ) * L ^ (-H) + L ^ A₀ * (upper + 2) * (N : ℝ) ^ ν) *
               (1 + L ^ A₁) ≤ (M : ℝ) * L ^ (-A₁)) :
    KcThm26.CondM N A₀ A₁ M (alpha (sieveSet ζ N) (pool N y T upper) M) := by
  refine condM_of_sieve E hM (fun q hq hqL d hd =>
    condM_pool_data hz hq (hqL.trans hqT) hd) ?_
  have hN : 0 < N := by have := E.large; omega
  have hL : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one E.log_large
  have hm : mass (pool N y T upper) ≤ 2 := pool_mass_le hN
  have hc : ((pool N y T upper).card : ℝ) ≤ upper := condM_pool_card hu
  have h2 : 2 * mass (pool N y T upper) ≤ 4 := by linarith
  refine le_trans ?_ hsize
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
      (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hc hm) (by positivity)) (by positivity)

end PD334
