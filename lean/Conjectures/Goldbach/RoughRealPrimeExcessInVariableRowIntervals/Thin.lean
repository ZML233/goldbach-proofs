import Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals.Defs
import Conjectures.Goldbach.RoughPrimeReflectionsByRankAndFactorWindow

/- Reciprocal bound adapted from allezgavin's RoughAsymmetricMaximalSiftedCovariance.Thin,
using the public Mertens estimates. The counting argument uses Mathlib's Chebyshev bound. -/
noncomputable section
open Finset
open scoped Classical
open AnalyticNumberTheory.PrimeDistribution
namespace PEx

private def thinK : ℝ := 2 * mertensOneBound / Real.log 2

private lemma mertens_uniform {x : ℝ} (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (p:ℝ)⁻¹ -
        (Real.log (Real.log x) + meisselMertensConstant)| ≤ thinK := by
  refine (abs_mertens_two_sub_le hx).trans ?_
  unfold thinK
  exact div_le_div_of_nonneg_left (by linarith [mertensOneBound_pos])
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)

private lemma thin_powerset {N : ℕ} {z : ℝ}
    (Q : Finset ℕ) (hQ : ∀ d ∈ D N z, d.primeFactors ⊆ Q) :
    ∑ d ∈ D N z, (d:ℝ)⁻¹ ≤ ∏ p ∈ Q, (1 + (p:ℝ)⁻¹) := by
  rw [prod_one_add]
  let S := (D N z).image Nat.primeFactors
  have hs : S ⊆ Q.powerset := by
    intro s hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (hQ d hd)
  have heq : ∑ d ∈ D N z, (d:ℝ)⁻¹ =
      ∑ s ∈ S, ∏ p ∈ s, (p:ℝ)⁻¹ := by
    rw [show S = (D N z).image Nat.primeFactors from rfl,sum_image]
    · apply sum_congr rfl
      intro d hd
      rw [prod_inv_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.1]
    · intro a ha b hb hab
      rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2.1,
          ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2.1,hab]
  rw [heq]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => by positivity)


private lemma thin_D {N : ℕ} {a z : ℝ} (hn : 2 ≤ (N:ℝ)) (ha : 0 < a)
    (ha' : a < 1/4) (hz : 4 ≤ (N:ℝ)^a) (hz' : (N:ℝ)^a ≤ z) :
    ∑ d ∈ D N z, (d:ℝ)⁻¹ ≤ 2 * Real.exp (2*thinK) / a := by
  have nr : 0 < (N:ℝ) := by linarith
  have zn : (N:ℝ)^a ≤ N := Real.rpow_le_self_of_one_le (by linarith) (by linarith)
  let x := ((N:ℝ)^a) / 2
  let P := Nat.primesLE ⌊x⌋₊
  let Q := N.primesLE \ P
  have hx : 2 ≤ x := by dsimp [x]; linarith
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlz : Real.log (((N:ℝ)^a)) = a * Real.log N := Real.log_rpow nr _
  have hlog : a * Real.log N / 2 ≤ Real.log x := by
    have h4 := Real.log_le_log (by norm_num : (0:ℝ)<4) hz
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h4
    dsimp [x]
    rw [Real.log_div (by linarith) (by norm_num),hlz]
    push_cast at h4
    linarith
  have hxN : x ≤ N := by dsimp [x]; linarith [zn]
  have hsub : P ⊆ N.primesLE := by
    intro p hp
    obtain ⟨hp,pp⟩ := Nat.mem_primesLE.mp hp
    have hpx : (p:ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hp
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast hpx.trans hxN,pp⟩
  have hQ : ∀ d ∈ D N z, d.primeFactors ⊆ Q := by
    intro d hd p hp
    have hh := mem_Ico.mp (mem_filter.mp hd).1
    have hpn := (Nat.le_of_dvd (by omega : 0 < d) (Nat.mem_primeFactors.mp hp).2.1).trans hh.2.le
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn,Nat.prime_of_mem_primeFactors hp⟩,?_⟩
    intro hpP
    have hpX : (p:ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp (Nat.mem_primesLE.mp hpP).1
    have hpz := (mem_filter.mp hd).2.2 p hp
    dsimp [x] at hpX
    linarith
  have hsum : ∑ p ∈ Q, (p:ℝ)⁻¹ ≤ Real.log (Real.log N) - Real.log (Real.log x) + 2*thinK := by
    have hN := (abs_le.mp (mertens_uniform hn)).2
    rw [Nat.floor_natCast] at hN
    have hP := (abs_le.mp (mertens_uniform hx)).1
    have heq := sum_sdiff (f := fun p : ℕ => (p:ℝ)⁻¹) hsub
    change (∑ p ∈ Q, (p:ℝ)⁻¹) + (∑ p ∈ P, (p:ℝ)⁻¹) = _ at heq
    change -thinK ≤ (∑ p ∈ P, (p:ℝ)⁻¹) - _ at hP
    linarith
  calc
    _ ≤ ∏ p ∈ Q, (1 + (p:ℝ)⁻¹) := thin_powerset Q hQ
    _ ≤ ∏ p ∈ Q, Real.exp ((p:ℝ)⁻¹) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => by simpa [add_comm] using Real.add_one_le_exp ((p:ℝ)⁻¹))
    _ ≤ Real.exp (Real.log (Real.log N) - Real.log (Real.log x) + 2*thinK) := by
      rw [← Real.exp_sum,Real.exp_le_exp]
      exact hsum
    _ = Real.log N / Real.log x * Real.exp (2*thinK) := by
      rw [Real.exp_add,Real.exp_sub,Real.exp_log (Real.log_pos (by linarith : 1 < (N:ℝ))),Real.exp_log hxlog]
    _ ≤ _ := by
      apply (le_div_iff₀ ha).mpr
      have hh : Real.log N * a / Real.log x ≤ 2 := (div_le_iff₀ hxlog).mpr (by linarith)
      calc
        _ = Real.log N * a / Real.log x * Real.exp (2*thinK) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

private def remFac (d : ℕ) := d / d.minFac

private lemma rebuild (d : ℕ) : d.minFac * remFac d = d :=
  Nat.mul_div_cancel' (Nat.minFac_dvd d)

private lemma rem_mem {N d : ℕ} {z : ℝ} (hd : d ∈ D N z) :
    remFac d ∈ insert 1 (D N z) := by
  obtain ⟨hd',hs,hz⟩ := mem_filter.mp hd
  obtain ⟨hd2,hdN⟩ := mem_Ico.mp hd'
  have he : remFac d ∣ d := ⟨d.minFac, (Nat.mul_comm _ _).trans (rebuild d) |>.symm⟩
  have hle := Nat.le_of_dvd (by omega : 0 < d) he
  have hpos := Nat.pos_of_dvd_of_pos he (by omega : 0 < d)
  by_cases h : remFac d = 1
  · exact mem_insert.mpr (Or.inl h)
  exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
    hs.squarefree_of_dvd he,fun p hp => hz p (Nat.primeFactors_mono he (by omega) hp)⟩))

private lemma fiber {N e : ℕ} {z X : ℝ} (hX : 1 ≤ X)
    (he : e ∈ insert 1 (D N z)) :
    (∑ d ∈ ((D N z).filter (fun d : ℕ => (d:ℝ) ≤ X)).filter (fun d => remFac d = e),
      Real.log d.minFac) ≤ (Real.log 4 * X) * (e:ℝ)⁻¹ := by
  let F := ((D N z).filter (fun d : ℕ => (d:ℝ) ≤ X)).filter (fun d => remFac d = e)
  have ep : 0 < e := by
    rcases mem_insert.mp he with h|h
    · omega
    · have := (mem_Ico.mp (mem_filter.mp h).1).1
      omega
  have er : 0 < (e:ℝ) := by exact_mod_cast ep
  have sub : F.image Nat.minFac ⊆ Nat.primesLE ⌊X / e⌋₊ := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    obtain ⟨hd',heq⟩ := mem_filter.mp hd
    obtain ⟨hdD,hdX⟩ := mem_filter.mp hd'
    have hd2 := (mem_Ico.mp (mem_filter.mp hdD).1).1
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ((le_div_iff₀ er).mpr ?_),Nat.minFac_prime (by omega)⟩
    rw [← Nat.cast_mul,← heq,rebuild]
    exact hdX
  have hinj : Set.InjOn Nat.minFac ↑F := by
    intro d hd b hb h
    have hd' : remFac d = e := (mem_filter.mp hd).2
    have hb' : remFac b = e := (mem_filter.mp hb).2
    exact (rebuild d).symm.trans (by rw [h,hd',← hb',rebuild])
  calc
    _ = ∑ p ∈ F.image Nat.minFac, Real.log p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ Nat.primesLE ⌊X/e⌋₊, Real.log p :=
      sum_le_sum_of_subset_of_nonneg sub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
    _ = Chebyshev.theta (X/e) := (Chebyshev.theta_eq_sum_primesLE _).symm
    _ ≤ Real.log 4 * (X/e) := Chebyshev.theta_le_log4_mul_x (div_nonneg (by linarith) er.le)
    _ = _ := by ring

theorem thin {a : ℝ} (ha : 0 < a) (ha' : a < 1/4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in Filter.atTop, 4 ≤ N →
    ∀ z : ℝ, (N:ℝ)^a ≤ z →
    (∑ d ∈ D N z, 1/(d:ℝ)) ≤ C ∧
    ∀ X : ℝ, 1 ≤ X →
    (((D N z).filter (fun d : ℕ => (d:ℝ) ≤ X)).card:ℝ) ≤ C * X / Real.log N := by
  let K := 2 * Real.exp (2*thinK) / a
  let B := Real.log 4 * (1 + K) / a
  refine ⟨max 1 (max K B),le_max_left _ _,?_⟩
  have ht : ∀ᶠ N : ℕ in Filter.atTop, 4 ≤ (N:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  filter_upwards [ht] with N h4
  intro hN z hz
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hp : 0 < (N:ℝ) := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hK : ∑ d ∈ D N z, (d:ℝ)⁻¹ ≤ K := thin_D hn ha ha' h4 hz
  refine ⟨by simpa only [one_div] using hK.trans ((le_max_left K B).trans (le_max_right 1 _)),?_⟩
  intro X hX
  let A := (D N z).filter (fun d : ℕ => (d:ℝ) ≤ X)
  have hmap : ∀ d ∈ A, remFac d ∈ insert 1 (D N z) :=
    fun _ hd => rem_mem (mem_filter.mp hd).1
  have h1 : 1 ∉ D N z := by simp [D]
  have hs : ∑ e ∈ insert 1 (D N z), (e:ℝ)⁻¹ ≤ 1 + K := by
    rw [sum_insert h1,Nat.cast_one,inv_one]
    exact add_le_add_right hK _
  have hbound : (A.card:ℝ) * (a * Real.log N) ≤ Real.log 4 * X * (1 + K) := by
    calc
      _ = ∑ _d ∈ A, a * Real.log N := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ d ∈ A, Real.log d.minFac := by
        refine sum_le_sum fun d hd => ?_
        have hdD := (mem_filter.mp hd).1
        have hd2 := (mem_Ico.mp (mem_filter.mp hdD).1).1
        have hdP : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
        rw [← Real.log_rpow hp]
        exact Real.log_le_log (by positivity) (hz.trans ((mem_filter.mp hdD).2.2 _ hdP))
      _ = ∑ e ∈ insert 1 (D N z), ∑ d ∈ A with remFac d = e, Real.log d.minFac :=
        (sum_fiberwise_of_maps_to hmap _).symm
      _ ≤ ∑ e ∈ insert 1 (D N z), (Real.log 4 * X) * (e:ℝ)⁻¹ :=
        sum_le_sum fun _ he => fiber hX he
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.log_nonneg (by norm_num)) (by linarith))
  apply (le_div_iff₀ hL).mpr
  calc
    _ = (A.card:ℝ) * (a * Real.log N) / a := by field_simp; rfl
    _ ≤ Real.log 4 * X * (1 + K) / a := div_le_div_of_nonneg_right hbound ha.le
    _ = B * X := by dsimp [B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by linarith)

end PEx
