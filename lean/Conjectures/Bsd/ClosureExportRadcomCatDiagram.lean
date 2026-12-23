import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full3
import Conjectures.Bsd.ClosureExportRadcomC04Full2b
import Conjectures.Bsd.ClosureExportRadcomC06Ext8
import Conjectures.Bsd.ClosureExportRadcomC10C13b
import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureExportRadcomC06Ext3
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Bsd.ClosureExportRadcomZFacts2.ZFacts
import Conjectures.Bsd.ClosureExportRadcomZFacts2.Profile
import Conjectures.Bsd.ClosureExportRadcomZFacts2.ProfileExtra

/-
BSD desk CatDiagram (trimmed after C04Full3 and ZFacts):

* C04Full3 (W61) already exports Sheet.Net/Table + Sheet.Radial/RF +
  TapeDefs/RFDefs + KD + Book/Trim, so all Cat/Diagram-Defs and RF material
  that this stage originally carried is NOT redeclared here.
* ZFacts (W62, porter-tower) exports ST/ZFacts, SeedC08.Profile (core,
  algebra, weight/piece/step, integrable/toL1/PseudoMetricSpace/dist_eq),
  SeedC08.Intensity and BoxProfile. `SeedC08.Profile` is NOT redeclared.

This module exports ONLY the remaining Profile operation layer, i.e. the
translation/reversal calculus on `SeedC08.Profile` that needs the
homeomorphism actions `mulRight/mulLeft/inv` on `Z G`:

  SeedC08.Profile.{pull_apply, rt, rt_apply, ltv, ltv_apply, rev,
    rev_apply, rev_rev, rev_add, star_eq_rev, rev_zero, rev_nsmul}
  + instance `StarAddMonoid (Profile G)`.

The needed `ContinuousMul (Z G)` / `ContinuousInv (Z G)` instances and
the helper identities are PRIVATE (not exported; no clash with public
instances in ZFacts or a later ST slice).

Exact remaining gaps for PhaseRF/Ready/PushThm/PacketRF and Cat.Diagram
rest are listed in wave62/REPORT_catdiagram.md.
-/
noncomputable section

/-! ## Carrier -/

namespace Conjectures.Bsd

/-- Carrier: bandwidth control. A frequency band of length at most `0.54`
has its upper frequency at most twice its lower frequency (source
`Band.nuHi_lt_two_mul_nuLo`, C04/Slot/BoxBasic.lean:196-198, with
`exp_lt_two` inlined Mathlib-only; fresh: not used by C04Full2b/C04Full3
or ZFacts). -/
theorem ClosureExportRadcomCatDiagram (lo hi : ℝ) (h : hi - lo ≤ 0.54) :
    Real.exp hi < 2 * Real.exp lo := by
  have he : Real.exp (hi - lo) < 2 :=
    (Real.exp_le_exp.mpr h).trans_lt <|
      (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt (by norm_num)
  calc Real.exp hi = Real.exp lo * Real.exp (hi - lo) := by
        rw [← Real.exp_add]
        ring_nf
    _ < Real.exp lo * 2 := mul_lt_mul_of_pos_left he (Real.exp_pos lo)
    _ = 2 * Real.exp lo := mul_comm _ _

end Conjectures.Bsd

/-! ## Profile translation/reversal layer on `SeedC08.Profile` -/

namespace Conjectures.Bsd.SeedC08

open MeasureTheory Filter Set Function
open Conjectures.Bsd.SeedC07

private theorem z_continuous_t (G : QGroup) : Continuous (fun z : Z G => z.t) :=
  Z.equivProd.continuous.fst

private theorem z_continuous_g (G : QGroup) : Continuous (fun z : Z G => z.g) :=
  Z.equivProd.continuous.snd

private theorem z_mul_eq (G : QGroup) (z y : Z G) :
    z * y = Z.equivProd.symm (z.t + y.t, z.g * y.g) := by
  rw [Z.equivProd]; simp [Z.equivProdAux]; rfl

private theorem z_inv_eq (G : QGroup) (z : Z G) :
    z⁻¹ = Z.equivProd.symm (-z.t, z.g⁻¹) := by
  rw [Z.equivProd]; simp [Z.equivProdAux]; rfl

/-- Private: multiplication on `Z G` is jointly continuous (via `Z.equivProd`). -/
private instance zContinuousMul (G : QGroup) : ContinuousMul (Z G) := by
  refine ⟨?_⟩
  have hc : Continuous (fun p : Z G × Z G =>
      Z.equivProd.symm (p.1.t + p.2.t, p.1.g * p.2.g)) := by
    refine Z.equivProd.symm.continuous.comp ?_
    refine Continuous.prodMk ?_ ?_
    · exact (z_continuous_t G).comp continuous_fst |>.add ((z_continuous_t G).comp continuous_snd)
    · exact (z_continuous_g G).comp continuous_fst |>.mul ((z_continuous_g G).comp continuous_snd)
  have hfun : (fun p : Z G × Z G => p.1 * p.2) =
      fun p => Z.equivProd.symm (p.1.t + p.2.t, p.1.g * p.2.g) := by
    funext p; rw [z_mul_eq]
  rw [hfun]; exact hc

/-- Private: inversion on `Z G` is continuous (via `Z.equivProd`). -/
private instance zContinuousInv (G : QGroup) : ContinuousInv (Z G) := by
  refine ⟨?_⟩
  have hc : Continuous (fun z : Z G => Z.equivProd.symm (-z.t, z.g⁻¹)) := by
    refine Z.equivProd.symm.continuous.comp ?_
    refine Continuous.prodMk ?_ ?_
    · exact (z_continuous_t G).neg
    · exact continuous_inv.comp (z_continuous_g G)
  have hfun : (fun z : Z G => z⁻¹) = fun z => Z.equivProd.symm (-z.t, z.g⁻¹) := by
    funext z; rw [z_inv_eq]
  rw [hfun]; exact hc

/-- Private: reversal maps the radius to its inverse. -/
private theorem z_continuous_R (G : QGroup) : Continuous (fun z : Z G => z.R) :=
  (z_continuous_t G).rexp

private theorem z_R_pos {G : QGroup} (z : Z G) : 0 < z.R :=
  Real.exp_pos _

private theorem z_R_inv {G : QGroup} (z : Z G) : (z⁻¹).R = z.R⁻¹ := by
  change Real.exp (-z.t) = (Real.exp z.t)⁻¹
  rw [Real.exp_neg]

namespace Profile

variable {G : QGroup} (P Q : Profile G)

/-- Pull back along a self-homeomorphism of phase space. -/
def pull (e : Z G ≃ₜ Z G) : Profile G where
  toFun z := P (e z)
  nonneg _ := P.nonneg _
  measurable := P.measurable.comp e.continuous.measurable
  bddAbove := bddAbove_of_le P.height (fun _ => P.le_height _)
  hasCompactSupport := P.hasCompactSupport.comp_homeomorph e

theorem pull_apply (e : Z G ≃ₜ Z G) (z : Z G) : P.pull e z = P (e z) := rfl

/-- Right translate `P_y`. -/
def rt (y : Z G) : Profile G := P.pull (Homeomorph.mulRight y⁻¹)

@[simp] theorem rt_apply (y z : Z G) : P.rt y z = P (z * y⁻¹) := rfl

/-- Left translate (no thickness scaling). -/
def ltv (y : Z G) : Profile G := P.pull (Homeomorph.mulLeft y⁻¹)

@[simp] theorem ltv_apply (y z : Z G) : P.ltv y z = P (y⁻¹ * z) := rfl

/-- Reversal `\check P`. -/
def rev : Profile G :=
  (P.weight Z.R (z_continuous_R G) (fun z => (z_R_pos z).le)).pull (Homeomorph.inv _)

theorem rev_apply (z : Z G) : P.rev z = z⁻¹.R * P z⁻¹ := rfl

@[simp] theorem rev_rev : P.rev.rev = P := by
  apply Profile.ext
  intro z
  rw [rev_apply, rev_apply, inv_inv, z_R_inv, inv_mul_cancel_left₀ (z_R_pos z).ne']

@[simp] theorem rev_add : (P + Q).rev = P.rev + Q.rev :=
  Profile.ext fun _ => mul_add _ _ _

instance : StarAddMonoid (Profile G) where
  star := rev
  star_involutive := rev_rev
  star_add := rev_add

@[simp] theorem star_eq_rev : star P = P.rev := rfl

@[simp] theorem rev_zero : (0 : Profile G).rev = 0 := star_zero _

@[simp] theorem rev_nsmul (n : ℕ) : (n • P).rev = n • P.rev := star_nsmul _ _

end Profile

end Conjectures.Bsd.SeedC08
