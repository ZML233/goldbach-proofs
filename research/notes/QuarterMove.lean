import QuarterMesh
namespace QuarterFifth
open Finset Filter OAI.LargePrimeGaps
open GoldbachRoughFifth hiding centralPrimes hits small_prime_not_dvd_target hits_eq_coprime
  progression centralSieve centralSieve_multSum centralSieve_siftedSum bvAPMass_central_eq
  centralSieve_rem_bv finite_lower_for_central explicit_central_prime_distribution
  explicit_centralSieve_siftedSum_le_count
open ExplicitRoughFifth hiding centralLength centralLength_ratio explicitConstant exists_parameter
  exp_cancel_sieveFactor count_lower
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open scoped Topology


namespace Recovery







noncomputable def highPart (T : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ) : ℝ :=
  ∑ d ∈ T with ¬ d ≤ Y, f d

theorem move_cut (T : Finset ℕ) (f R : ℕ → ℝ) (X Y : ℕ) (hxy : X ≤ Y)
    (hf : ∀ d ∈ T, |f d| ≤ |R d|) :
    |highPart T f X - highPart T f Y| ≤ ∑ d ∈ T with d ≤ Y, |R d| := by
  let A := T.filter (fun d => ¬ d ≤ X)
  have he : A.filter (fun d => ¬ d ≤ Y) = T.filter (fun d => ¬ d ≤ Y) := by
    ext d
    simp only [A,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,fun hx => h.2 (hx.trans hxy)⟩,h.2⟩
  have hs := sum_filter_add_sum_filter_not A (fun d => d ≤ Y) f
  rw [he] at hs
  change |A.sum f - ∑ d ∈ T with ¬ d ≤ Y, f d| ≤ _
  rw [← hs,add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have sub : A.filter (· ≤ Y) ⊆ T.filter (· ≤ Y) := by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
  exact (sum_le_sum (fun d hd => hf d (mem_filter.mp (sub hd)).1)).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _))

theorem move_cut_BV :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      ∀ Y : ℕ, (Y:ℝ) ≤ (N:ℝ)^(0.499999994:ℝ) → ∀ X : ℕ, X ≤ Y →
      let S := QuarterFifth.centralSieve N he
      let T := S.prodPrimes.divisors
      let f := fun d : ℕ => -((-1 : ℝ)^d.primeFactors.card) * S.rem d
      |highPart T f X - highPart T f Y| ≤
        E * N / (Real.log N)^2 := by
  let b : ℝ := 0.499999994
  obtain ⟨E,hE,hd⟩ := QuarterFifth.explicit_central_prime_distribution b
    (by norm_num [b]) (by norm_num [b]) 2 (by norm_num)
  refine ⟨E,hE,?_⟩
  filter_upwards [hd,eventually_ge_atTop 6] with N hd hn he Y hy X hxy
  let S := QuarterFifth.centralSieve N he
  have h := hd Y (GoldbachRoughFifth.primorial N) hy (primorial_coprime N).symm
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  have hsub : S.prodPrimes.divisors.filter (fun e => e ≤ Y) ⊆
      (Icc 1 Y).filter (fun e => e ∣ S.prodPrimes) := by
    intro e he'
    obtain ⟨h1,h2⟩ := mem_filter.mp he'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h1,h2⟩,Nat.dvd_of_mem_divisors h1⟩
  let f := fun d : ℕ => -((-1 : ℝ)^d.primeFactors.card) * S.rem d
  have hf : ∀ d ∈ S.prodPrimes.divisors, |f d| ≤ |S.rem d| := by
    intro d _
    simp [f,abs_mul,abs_pow]
  refine (move_cut _ f S.rem X Y hxy hf).trans
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_)
  change (∑ d ∈ (Icc 1 Y).filter (fun d => d ∣ GoldbachRoughFifth.primorial N),
    |(QuarterFifth.centralSieve N he).rem d|) ≤ E * N / (Real.log N)^2
  simpa only [QuarterFifth.centralSieve_rem_bv hn he] using h


theorem mesh_level (j : ℕ) : 41 + 4*j ≤ 41*2^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    omega

theorem moved_budget {b rem small evenBand large low : ℝ}
    (h1 : low ≤ 0.00001*b) (h2 : |small| ≤ 0.00000001*b)
    (h3 : evenBand ≤ 0.0031*b) (h4 : large ≤ 0.001*b)
    (h5 : rem ≤ 0.06738999*b) :
    low + small + evenBand + large + rem ≤ 0.0715*b := by
  linarith only [h1,h2,h3,h4,h5,le_abs_self small]

end Recovery
end QuarterFifth
#print axioms QuarterFifth.Recovery.move_cut_BV
#print axioms QuarterFifth.Recovery.mesh_level
#print axioms QuarterFifth.Recovery.moved_budget
