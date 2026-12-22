import Conjectures.Goldbach.RoughCenteredInversePhasesWithBoundedVariation
import Conjectures.Goldbach.RoughHybridResidueEnergyOfCenteredInversePhases.Parse

noncomputable section
open Finset
open scoped Classical
namespace Hybrid

open BettinChandee Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

-- Affine reduction and the frequency indexing follow jinyouzhi's
-- RoughCenteredInversePhasesWithBoundedVariation, using zhilizeng6648's Weil estimate.

def cost (q : ℕ) [NeZero q] (d u : ℤ) (h : ℕ) :=
  ZMod.stdAddChar ((h:ZMod q)*(u:ZMod q)) * completeKloosterman q (-(h:ZMod q)) d

private lemma emul (q t a h j : ℕ) [NeZero q] [NeZero t] [NeZero (q*t)] :
    e q h j * e t a j = e (q*t) (n q t a h) j := by
  have id (r b : ℕ) [NeZero r] :
      e r b j = Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((b:ℂ)*j) / r) := by
    rw [e, ← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
    push_cast
    rfl
  rw [show e (q*t) (n q t a h) j = e (q*t) (a*q+h*t) j by simp [e,n,ZMod.natCast_mod]]
  rw [id,id,id,← Complex.exp_add]
  push_cast
  congr 1
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have ht : (t:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne t
  field_simp
  ring

lemma expand (q k : ℕ) [NeZero q] (A b : ℤ) (hk : k.Coprime q) :
    ∃ d u : ℤ, ∀ j : ℕ, Phi.F q k A b j - Phi.C q A =
      (q:ℂ)⁻¹ * ∑ h ∈ Ico 1 q, cost q d u h * e q h j := by
  obtain ⟨d,u,hF,hC⟩ := Phi.reduce hk A b
  refine ⟨d,u,fun j => ?_⟩
  rw [hF,hC,reciprocalPhase_fourier, Phi.sumz, sum_range_eq_add_Ico _ (NeZero.pos q)]
  have eq : ∀ h : ℕ, ZMod.stdAddChar ((h:ZMod q) * ((u:ZMod q)+(j:ZMod q))) *
      completeKloosterman q (-(h:ZMod q)) d = cost q d u h * e q h j := by
    intro h
    rw [mul_add,AddChar.map_add_eq_mul, cost,e]
    ring
  simp_rw [eq]
  rw [show cost q d u 0 * e q 0 j = completeKloosterman q 0 d by simp [cost,e]]
  ring

lemma twisted (q t L : ℕ) [NeZero q] [NeZero t] [NeZero (q*t)]
    (d u : ℤ) (a : ℕ) (w f : ℕ → ℂ)
    (hf : ∀ j : ℕ, f j = (q:ℂ)⁻¹ * ∑ h ∈ Ico 1 q, cost q d u h * e q h j) :
    twist t L (fun j => w j * f j) a = (q:ℂ)⁻¹ *
    ∑ h ∈ Ico 1 q, cost q d u h * (∑ j ∈ range L, w j * e (q*t) (n q t a h) j) := by
  unfold twist
  simp_rw [hf,← emul,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h hh => sum_congr rfl fun j hj => ?_
  ring

lemma cost_bound (q : ℕ) [NeZero q] (d u : ℤ) (h : ℕ) (hh : h ∈ Ico 1 q) :
    ‖cost q d u h‖ ≤ (q.divisors.card:ℝ) * Real.sqrt q * Real.sqrt (Nat.gcd h q : ℝ) := by
  obtain ⟨hh1,hhq⟩ := mem_Ico.mp hh
  have hv : (-(h:ZMod q)).val = q-h := by
    have h1 : (h:ZMod q) + ((q-h:ℕ):ZMod q) = 0 := by
      rw [← Nat.cast_add,Nat.add_sub_of_le hhq.le,ZMod.natCast_self]
    rw [← eq_neg_of_add_eq_zero_right h1,ZMod.val_natCast_of_lt (by omega)]
  have g : Nat.gcd (Nat.gcd (-(h:ZMod q)).val d.natAbs) q ∣ Nat.gcd h q := by
    rw [hv]
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right ..)
    have hd := dvd_trans (Nat.gcd_dvd_left (Nat.gcd (q-h) d.natAbs) q) (Nat.gcd_dvd_left _ _)
    simpa [Nat.sub_sub_self hhq.le] using Nat.dvd_sub (Nat.gcd_dvd_right (Nat.gcd (q-h) d.natAbs) q) hd
  rw [cost,norm_mul, ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]
  apply (completeKloosterman_weil_bound _ _ _).trans
  rw [mul_comm _ (q:ℝ),Real.sqrt_mul (by positivity),mul_assoc]
  gcongr
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos q)) g
end Hybrid
