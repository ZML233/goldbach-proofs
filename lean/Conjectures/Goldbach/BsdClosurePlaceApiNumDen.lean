import Mathlib
import Conjectures.Goldbach.BsdClosurePlaceDivisorSmall
import Conjectures.Goldbach.BsdClosurePlaceCofiniteLog
import Conjectures.Goldbach.BsdClosurePlacePsumFinite
import Conjectures.Bsd.ClosurePlaceIntegralOfFin
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/API.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace
namespace HeightLift
noncomputable section
variable {K : Type*} [Field K]

def allowance (t : ℝ) : Place K → ℝ
  | .arch _ => t
  | .fin _ => 0

lemma distinguish (σ : Arch K) (e : FinPlace K) :
    (Place.arch σ).abs ≠ (Place.fin e).abs := by
  intro h
  have h' := congrArg (fun v : AbsoluteValue K ℝ => v ((2:ℕ) : K)) h
  change ‖σ ((2:ℕ) : K)‖ = ‖e.2 ((2:ℕ) : K)‖ at h'
  rw [map_natCast, map_natCast] at h'
  have h2 := h'.le.trans (IsUltrametricDist.norm_natCast_le_one _ _)
  norm_num at h2

lemma allowed (t : ℝ) {v w : Place K} (h : v.abs = w.abs) :
    allowance t v = allowance t w := by
  cases v <;> cases w
  · rfl
  · exact (distinguish _ _ h).elim
  · exact (distinguish _ _ h.symm).elim
  · rfl

lemma quota {r : ℝ} (hr : 0 ≤ r) : Real.exp (Real.posLog r) = max 1 r := by
  rcases hr.eq_or_lt with h|h
  · simp [← h, Real.posLog]
  rw [Real.posLog, (Real.exp_monotone.map_max), Real.exp_zero, Real.exp_log h]

end
end HeightLift

open Conjectures.Bsd.SeedPlace
namespace HeightLift
noncomputable section
variable {K : Type*} [Field K]

variable [NumberField K]

def divisor (x : K) (t : ℝ) : Divisor K where
  val v := allowance t v - Real.posLog (v.abs x)
  cofinite := by
    obtain ⟨s,hs⟩ := PlaceDecomposition.zero_above x
    refine PlaceDecomposition.finite_except _ s ?_
    intro p hp v
    change 0 - Real.posLog ‖v x‖ = 0
    simp [Real.posLog, hs p hp v]
  consistent := by
    intro v w hv
    rw [allowed t hv, hv]
  realized := by
    rintro ⟨p,v⟩
    change ∃ a : K, ‖v a‖ = Real.exp (0 - Real.posLog ‖v x‖)
    rw [zero_sub, Real.exp_neg, quota (norm_nonneg _)]
    rcases le_total ‖v x‖ 1 with h|h
    · exact ⟨1, by rw [max_eq_left h, inv_one, map_one, norm_one]⟩
    · exact ⟨x⁻¹, by rw [max_eq_right h, map_inv₀, norm_inv]⟩

end
end HeightLift

open Conjectures.Bsd.SeedPlace
namespace HeightLift
noncomputable section
variable {K : Type*} [Field K]

variable [NumberField K]

theorem balance (x : K) (t : ℝ) : (divisor x t).deg = t - ht x := by
  classical
  obtain ⟨s,hs⟩ := PlaceDecomposition.zero_above x
  let l : Place K → ℝ := fun v => Real.posLog (v.abs x)
  have hl : ∀ p, p ∉ s → ∀ v : FinEmb K p, l (.fin ⟨p,v⟩) = 0 := by
    intro p hp v
    change Real.posLog ‖v x‖ = 0
    simp [Real.posLog, hs p hp v]
  have hd : ∀ p, p ∉ s → ∀ v : FinEmb K p, (divisor x t).val (.fin ⟨p,v⟩) = 0 := by
    intro p hp v
    exact sub_eq_zero.mpr (hl p hp v).symm
  change (∑ᶠ v, (divisor x t).val v) / (Module.finrank ℚ K : ℝ) =
    t - (∑ᶠ v, l v) / (Module.finrank ℚ K : ℝ)
  rw [PlaceDecomposition.grouped _ s hd, PlaceDecomposition.grouped _ s hl]
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  simp only [divisor, allowance, l, zero_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  field_simp
  ring

end
end HeightLift

open Conjectures.Bsd.SeedPlace
namespace HeightLift
noncomputable section
variable {K : Type*} [Field K]

variable [NumberField K]

lemma local_pair {x b : K} {t : ℝ} (v : Place K)
    (h : v.abs b ≤ Real.exp (divisor x t v)) :
    v.abs (b*x) ≤ Real.exp (allowance t v) ∧ v.abs b ≤ Real.exp (allowance t v) := by
  change v.abs b ≤ Real.exp (allowance t v - Real.posLog (v.abs x)) at h
  have hm : 0 < max 1 (v.abs x) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [Real.exp_sub, quota (v.abs.nonneg x), le_div_iff₀ hm] at h
  rw [map_mul]
  constructor
  · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (v.abs.nonneg b)).trans h
  · exact (le_mul_of_one_le_right (v.abs.nonneg b) (le_max_left _ _)).trans h

end
end HeightLift


theorem Conjectures.Goldbach.BsdClosurePlaceApiNumDen : (by classical exact ∀ {F : Type*} [Field F] [NumberField F] (hAPI : Conjectures.Bsd.SeedPlace.PlaceAPI) (x : F), ∃ a b : NumberField.RingOfIntegers F, b ≠ 0 ∧ (a : F) = b * x ∧ (∀ σ : Conjectures.Bsd.SeedPlace.Arch F, ‖σ a‖ ≤ Real.exp (Conjectures.Bsd.SeedPlace.ht x + Conjectures.Bsd.SeedPlace.adelicCost F)) ∧ (∀ σ : Conjectures.Bsd.SeedPlace.Arch F, ‖σ b‖ ≤ Real.exp (Conjectures.Bsd.SeedPlace.ht x + Conjectures.Bsd.SeedPlace.adelicCost F))) := by
  intro F _ _ _hAPI x
  let t := ht x + adelicCost F
  have hd : adelicCost F ≤ (HeightLift.divisor x t).deg := by
    rw [HeightLift.balance]
    exact le_of_eq (add_sub_cancel_left (ht x) (adelicCost F)).symm
  obtain ⟨b,hb,h⟩ := Conjectures.Goldbach.BsdClosurePlaceDivisorSmall (HeightLift.divisor x t) hd
  have pair := fun v => HeightLift.local_pair v (h v)
  have hf (p : ℕ) [hp : Fact p.Prime] (v : F →+* PadicComplex p) :
      ‖v (b*x)‖ ≤ 1 ∧ ‖v b‖ ≤ 1 := by
    have hv := pair (.fin ⟨⟨p,hp.out⟩, v⟩)
    change ‖v (b*x)‖ ≤ Real.exp 0 ∧ ‖v b‖ ≤ Real.exp 0 at hv
    rw [Real.exp_zero] at hv
    exact hv
  have ha : IsIntegral ℤ (b*x) := Conjectures.Bsd.ClosurePlaceIntegralOfFin (fun p _ v => (hf p v).1)
  have hi : IsIntegral ℤ b := Conjectures.Bsd.ClosurePlaceIntegralOfFin (fun p _ v => (hf p v).2)
  refine ⟨⟨b*x,ha⟩,⟨b,hi⟩,?_,rfl,fun σ => (pair (.arch σ)).1,fun σ => (pair (.arch σ)).2⟩
  exact fun he => hb (congrArg (fun z : NumberField.RingOfIntegers F => (z : F)) he)
