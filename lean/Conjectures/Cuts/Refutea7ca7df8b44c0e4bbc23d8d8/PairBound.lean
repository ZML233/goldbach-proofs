import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Endpoints
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Reduction
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.LogBound
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Distance
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.InnerMain

-- SPDX-License-Identifier: Apache-2.0

/-!
# Bounding the length of a disjoint pair

An independent specialization of the argument in ZeHua Lu, *Prime divisors
of quotients of consecutive products and a problem of Erdős* (2026),
https://doi.org/10.5281/zenodo.25519038. We use the approved Singmaster
library's prime equidistribution theorem without change.
-/

namespace Paired686
open Real Block686

theorem equidistribution : Singmaster.PrimeEquidistribution := by
  open Singmaster in
    exact primeEquidistribution_of_expSum (norm_sum_eC_inv_pow_le vinogradovEstimate)

theorem bounded_of_outer (ho : Outer) : PowersBounded := by
  obtain ⟨m, hm⟩ := outer_iff_cutoff.mp ho
  obtain ⟨N, hN⟩ := odd_distance equidistribution (1/12) (by norm_num) (by norm_num)
  let C : ℝ := 4*((m:ℝ)+11)
  refine ⟨max (4*(m+11)) (max ⌈N⌉₊ ⌈exp (C^3)⌉₊), ?_⟩
  rintro t k _ hk ⟨x,y,hxy,h⟩
  by_contra! hbig
  obtain ⟨hk₁, hlarge⟩ := max_lt_iff.mp hbig
  obtain ⟨hk₂, hk₃⟩ := max_lt_iff.mp hlarge
  let a := x+k
  let b := y+k
  have ha : 2*k ≤ a := endpoint_large (by omega) hxy h
  have hab : a+k ≤ b := Nat.add_le_add_right hxy k
  have hc : core a k = core b k :=
    (core_mul_pow (by unfold a; omega : k ≤ a) (quotient_choose h).symm).symm
  have hkb : (k:ℝ) ≤ b := by exact_mod_cast (show k ≤ b by omega)
  have hNb : N ≤ b := (Nat.le_ceil N).trans ((Nat.cast_le.mpr hk₂.le).trans hkb)
  have hC : exp (C^3) ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk₃.le)
  have hsmall := logarithm_bound hm hk₁.le ha hab hc
  have he := exponent_bound (by omega) (by omega) hsmall
    ((Real.le_log_iff_exp_le (by positivity)).mpr hC)
  have hd := hN a k b (by omega) ha (by omega) hc hNb he
  have hsep : (a:ℝ) + k ≤ b := by exact_mod_cast hab
  exact (not_lt.mpr (by linarith only [hsep] : (k:ℝ) ≤ b-a)) (hd.trans_le he)

end Paired686
