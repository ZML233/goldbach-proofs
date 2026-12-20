import Conjectures.Erdos.P114.M0042
import Conjectures.Erdos.P114.M0005
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Conjectures.Erdos.P114.M0055
section
noncomputable section
open Finset Complex
open scoped BigOperators
namespace EHP
variable (m : ℕ) [NeZero m]
theorem finite_root_weighted_energy (s : Finset ℕ) (u a : ℕ → ℂ) (B : ℝ)
    (hclass : ∀ r : ZMod m, (∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖a j‖ ^ 2) ≤ B) :
    (∑ ν : ZMod m, ‖∑ j ∈ s, u j * a j * ZMod.stdAddChar ((j : ZMod m) * ν)‖ ^ 2) ≤
      (m : ℝ) * B * ∑ j ∈ s, ‖u j‖ ^ 2 := by
  classical
  let b : ZMod m → ℂ := fun r => ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), u j * a j
  have hgroup (ν : ZMod m) : (∑ r : ZMod m, b r * ZMod.stdAddChar (r * ν)) =
      ∑ j ∈ s, u j * a j * ZMod.stdAddChar ((j : ZMod m) * ν) := by
    simp only [b, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp
  have hp := finite_root_parseval m b
  simp_rw [hgroup] at hp
  have hbound (r : ZMod m) : ‖b r‖ ^ 2 ≤
      B * ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2 := by
    have H := norm_sum_smul_sq_le u a (s.filter (fun j : ℕ => (j : ZMod m) = r))
    have H' : ‖b r‖ ^ 2 ≤
        (∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2) *
          ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖a j‖ ^ 2 := by
      simpa only [b, smul_eq_mul, mul_comm] using H
    exact H'.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hclass r)
        (Finset.sum_nonneg (fun j hj => sq_nonneg ‖u j‖)))
  have hsum : (∑ r : ZMod m, ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2) =
      ∑ j ∈ s, ‖u j‖ ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  rw [hp]
  calc
    (m : ℝ) * ∑ r : ZMod m, ‖b r‖ ^ 2 ≤
        (m : ℝ) * ∑ r : ZMod m, B * ∑ j ∈ s.filter (fun j : ℕ => (j : ZMod m) = r), ‖u j‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => hbound r)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, hsum]; ring
theorem geometric_residue_weight_bound (s : Finset ℕ) (r : ZMod m)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ k ∈ s.filter (fun k : ℕ => (k : ZMod m) = r), q ^ (2 * (k + 2))) ≤
      q ^ 4 / (1 - q ^ (2 * m)) := by
  classical
  let S := s.filter (fun k : ℕ => (k : ZMod m) = r)
  have hinj : Set.InjOn (fun k => k / m) S := by
    intro j hj k hk he
    change j / m = k / m at he
    have hcast : (j : ZMod m) = k := (Finset.mem_filter.mp hj).2.trans
      (Finset.mem_filter.mp hk).2.symm
    have hmod : j % m = k % m := (ZMod.natCast_eq_natCast_iff' j k m).mp hcast
    calc
      j = j % m + m * (j / m) := (Nat.mod_add_div j m).symm
      _ = k % m + m * (k / m) := by rw [hmod, he]
      _ = k := Nat.mod_add_div k m
  have hpoint (k : ℕ) : q ^ (2 * (k + 2)) ≤ q ^ 4 * (q ^ (2 * m)) ^ (k / m) := by
    have hexp : 4 + 2 * m * (k / m) ≤ 2 * (k + 2) := by
      have H := Nat.mul_div_le k m
      rw [Nat.mul_assoc]
      omega
    calc
      q ^ (2 * (k + 2)) ≤ q ^ (4 + 2 * m * (k / m)) :=
        pow_le_pow_of_le_one hq0 hq1.le hexp
      _ = _ := by rw [pow_add, pow_mul]
  have hqm : q ^ (2 * m) < 1 := pow_lt_one₀ hq0 hq1 (by have := NeZero.pos m; omega)
  have hg := hasSum_geometric_of_lt_one (pow_nonneg hq0 (2 * m)) hqm
  calc
    (∑ k ∈ S, q ^ (2 * (k + 2))) ≤ ∑ k ∈ S, q ^ 4 * (q ^ (2 * m)) ^ (k / m) :=
      Finset.sum_le_sum (fun k hk => hpoint k)
    _ = q ^ 4 * ∑ k ∈ S.image (fun k => k / m), (q ^ (2 * m)) ^ k := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ q ^ 4 * (1 - q ^ (2 * m))⁻¹ :=
      mul_le_mul_of_nonneg_left (by
        rw [← hg.tsum_eq]
        exact hg.summable.sum_le_tsum _ (fun k _ => pow_nonneg (pow_nonneg hq0 _) _))
        (pow_nonneg hq0 4)
    _ = _ := by rw [div_eq_mul_inv]
end EHP
end
end
section
noncomputable section
open Finset Complex Filter
open scoped BigOperators Topology
namespace EHP
theorem root_series_energy_bound (m : ℕ) [NeZero m] (u : ℕ → ℂ)
    (v : ZMod m → ℂ) (q E : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu : Summable (fun k => ‖u k‖ ^ 2)) (hE : (∑' k, ‖u k‖ ^ 2) ≤ E)
    (hv : ∀ ν : ZMod m, HasSum
      (fun k => u k * ((q ^ (k + 2) : ℝ) : ℂ) * ZMod.stdAddChar ((k : ZMod m) * ν)) (v ν)) :
    (∑ ν : ZMod m, ‖v ν‖ ^ 2) ≤ (m : ℝ) * E * q ^ 4 / (1 - q ^ (2 * m)) := by
  classical
  have hqm : q ^ (2 * m) < 1 := pow_lt_one₀ hq0 hq1 (by have := NeZero.pos m; omega)
  have hd : 0 < 1 - q ^ (2 * m) := sub_pos.mpr hqm
  have hlim : Tendsto (fun N => ∑ ν : ZMod m,
      ‖∑ k ∈ Finset.range N, u k * ((q ^ (k + 2) : ℝ) : ℂ) *
        ZMod.stdAddChar ((k : ZMod m) * ν)‖ ^ 2) atTop
      (𝓝 (∑ ν : ZMod m, ‖v ν‖ ^ 2)) :=
    tendsto_finsetSum _ (fun ν _ => (hv ν).tendsto_sum_nat.norm.pow 2)
  apply le_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro N
  have hweight (r : ZMod m) :
      (∑ k ∈ (Finset.range N).filter (fun k : ℕ => (k : ZMod m) = r),
        ‖((q ^ (k + 2) : ℝ) : ℂ)‖ ^ 2) ≤ q ^ 4 / (1 - q ^ (2 * m)) := by
    have H := geometric_residue_weight_bound m (Finset.range N) r q hq0 hq1
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 _),
      ← pow_mul, Nat.mul_comm] using H
  have H := finite_root_weighted_energy m (Finset.range N) u
    (fun k => ((q ^ (k + 2) : ℝ) : ℂ)) _ hweight
  refine H.trans ?_
  calc
    (m : ℝ) * (q ^ 4 / (1 - q ^ (2 * m))) * ∑ k ∈ Finset.range N, ‖u k‖ ^ 2 ≤
        (m : ℝ) * (q ^ 4 / (1 - q ^ (2 * m))) * E :=
      mul_le_mul_of_nonneg_left ((hu.sum_le_tsum _ (fun k _ => sq_nonneg _)).trans hE)
        (by positivity)
    _ = _ := by ring
end EHP
end
end
section
noncomputable section
open Complex Metric Set Filter
open scoped Topology BigOperators
namespace EHP
theorem analytic_root_energy_bound (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0) (q E : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k + 2) H 0 / ((k + 2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k + 2) H 0 /
      ((k + 2).factorial : ℂ)‖ ^ 2) ≤ E) :
    (∑ ν : ZMod m, ‖H ((q : ℂ) * ZMod.stdAddChar ν) - 1‖ ^ 2) ≤
      (m : ℝ) * E * q ^ 4 / (1 - q ^ (2 * m)) := by
  let a : ℕ → ℂ := fun k => iteratedDeriv k H 0 / (k.factorial : ℂ)
  have ha0 : a 0 = 1 := by simp [a, hH0]
  have ha1 : a 1 = 0 := by simp [a, iteratedDeriv_one, hH1]
  let v : ZMod m → ℂ := fun ν =>
    (H ((q : ℂ) * ZMod.stdAddChar ν) - 1) / ZMod.stdAddChar ν ^ 2
  have hv (ν : ZMod m) : HasSum
      (fun k => a (k + 2) * ((q ^ (k + 2) : ℝ) : ℂ) *
        ZMod.stdAddChar ((k : ZMod m) * ν)) (v ν) := by
    have hc : ‖(ZMod.stdAddChar ν : ℂ)‖ = 1 := AddChar.norm_apply _ _
    have hc0 : (ZMod.stdAddChar ν : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hc
      norm_num at hc
    obtain ⟨r, hqr, hr1⟩ := exists_between hq1
    have hr : 0 < r := lt_of_le_of_lt hq0 hqr
    have hnorm : ‖(q : ℂ) * ZMod.stdAddChar ν‖ = q := by
      rw [norm_mul, hc, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    have hs := analytic_taylor_hasSum_on_disk H r hr
      (hHa.mono (closedBall_subset_ball hr1)) ((q : ℂ) * ZMod.stdAddChar ν)
      (by rwa [hnorm])
    change HasSum (fun k => ((q : ℂ) * ZMod.stdAddChar ν) ^ k * a k)
      (H ((q : ℂ) * ZMod.stdAddChar ν)) at hs
    have ht := (hasSum_nat_add_iff' 2).mpr hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha0, ha1,
      pow_zero, mul_one, mul_zero, zero_add, add_zero] at ht
    have hd := ht.div_const (ZMod.stdAddChar ν ^ 2)
    convert! hd using 1
    ext k
    have hchar : ZMod.stdAddChar ((k : ZMod m) * ν) =
        (ZMod.stdAddChar ν : ℂ) ^ k := by
      simpa only [nsmul_eq_mul] using AddChar.map_nsmul_eq_pow ZMod.stdAddChar k ν
    simp only [hchar, Complex.ofReal_pow, Complex.ofReal_mul, mul_pow, pow_add]
    field_simp
  have hb := root_series_energy_bound m (fun k => a (k + 2)) v q E
    hq0 hq1 hu hE hv
  have hn (ν : ZMod m) : ‖v ν‖ = ‖H ((q : ℂ) * ZMod.stdAddChar ν) - 1‖ := by
    simp only [v, norm_div, norm_pow, AddChar.norm_apply, one_pow, div_one]
  simpa only [hn] using hb
end EHP
end
end
