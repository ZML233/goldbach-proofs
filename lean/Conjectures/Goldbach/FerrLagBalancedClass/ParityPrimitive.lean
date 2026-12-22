import Conjectures.Goldbach.FerrLagBalancedClass.ParityExtract

namespace LagBalanced.Cert
open Finset GoldbachLiLiuPackedHead GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuFourier GoldbachLiLiuResidueLimits
open GBLin.AliasPack LagBalanced.Quartic

variable {q : ℕ}

theorem Row.binary_eq (h : Row q) :
    prim q 1 * (ord q : ℝ) = (binary q : ℝ) := by
  suffices prim q 1 * (ord q : ℝ)^1 = (binary q : ℝ) by simpa using this
  refine extract (D := ord) (P := fun d => prim d 1) (T := binary) h
    (fun hh => ord_positive hh.good) (fun hh hd => (good_dvd hh.good hd).2) ?_
  intro k hk
  have v := h.dvd hk
  have hn : (ord k : ℝ) ≠ 0 := by exact_mod_cast (ord_positive v.good).ne'
  rw [← GBLin.AliasPack.raw_eq_sum v.odd 1, GBLin.AliasPack.raw_one v.odd (ord_eq v.good),
    pow_one, div_mul_cancel₀ _ hn]
  exact_mod_cast v.identities.1.1

theorem Row.quartic_eq (h : Row q) :
    prim4 Ftwo q * (period q : ℝ) = (quartic q : ℝ) := by
  suffices prim4 Ftwo q * (period q : ℝ)^1 = (quartic q : ℝ) by simpa using this
  refine extract (D := period) (P := prim4 Ftwo) (T := quartic) h
    (fun hh => period_positive hh.good) (fun hh hd => period_divides hh.good hd) ?_
  intro k hk
  have v := h.dvd hk
  have hn : (period k : ℝ) ≠ 0 := by exact_mod_cast (period_positive v.good).ne'
  have hw : raw4 Ftwo k = (k : ℝ) / period k := Quartic.raw_one v.odd (E_eq v.good)
  rw [← Quartic.raw_eq_sum v.odd Ftwo, hw, pow_one, div_mul_cancel₀ _ hn]
  exact_mod_cast v.identities.1.2

theorem Row.mixed_eq (h : Row q) (hl : period q ≤ 80) :
    prim4 Fxy q * (period q : ℝ)^4 = (mixed q : ℝ) := by
  refine extract (D := period) (P := prim4 Fxy) (T := mixed) h
    (fun hh => period_positive hh.good) (fun hh hd => period_divides hh.good hd) ?_
  intro k hk
  have v := h.dvd hk
  have hl' := (Nat.le_of_dvd (period_positive h.good) (period_divides h.good hk)).trans hl
  rw [← Quartic.raw_eq_sum v.odd Fxy, raw_xy v.good hl']
  exact_mod_cast (v.identities.2 hl').1

theorem Row.six_eq (h : Row q) (hl : period q ≤ 80) :
    prim4 Fsix q * (period q : ℝ)^6 = (pureSix q : ℝ) := by
  refine extract (D := period) (P := prim4 Fsix) (T := pureSix) h
    (fun hh => period_positive hh.good) (fun hh hd => period_divides hh.good hd) ?_
  intro k hk
  have v := h.dvd hk
  have hl' := (Nat.le_of_dvd (period_positive h.good) (period_divides h.good hk)).trans hl
  rw [← Quartic.raw_eq_sum v.odd Fsix, raw_six v.good hl']
  exact_mod_cast (v.identities.2 hl').2

end LagBalanced.Cert
