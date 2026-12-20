import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDivDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDTrans

/- TopDDiv -/
section
/-! Divided directional derivatives on arbitrary relative scalar coordinates. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family

variable (A : Family n K N)

lemma wide_exists (f : A.ScalarP) : ∃ m : ℕ, A.WideBound f m m := by
  choose m hm using fun a => MonicBase.tame_exists (f a)
  refine ⟨univ.sup m,fun a => ?_⟩
  have h : m a ≤ univ.sup m := Finset.le_sup (f:=m) (mem_univ _)
  exact (hm a).mono (by exact_mod_cast h) h

lemma expanded_rank_sum {J : Type} (s : Finset J) (x : J → Rat n)
    (c : ℝ) (m r : ℕ) (hc : 0 ≤ c)
    (h : ∀ j ∈ s, A.Expanded (x j) c m ∧ A.rankGe r (A.repack (x j))) :
    A.Expanded (∑ j ∈ s, x j) c m ∧ A.rankGe r (A.repack (∑ j ∈ s, x j)) := by
  refine ⟨Expanded.sum s x hc (fun j hj => (h j hj).1),?_⟩
  rw [map_sum]
  exact (A.rankSpace r).sum_mem fun j hj => (h j hj).2

def normalizedDirection (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2]) (k : ℕ) :
    A.ScalarP →ₗ[ℂ_[2]] Rat n :=
  (k.factorial:ℂ_[2])⁻¹ • ((A.direction w γ ^ k).comp A.unpackScalar)

lemma normalizedDirection_atom (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2]) (k : ℕ)
    (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n)) :
    A.normalizedDirection w γ k (atom (s,a) u) =
      (k.factorial:ℂ_[2])⁻¹ • ((A.direction w γ)^k) (A.scalar s a u) := by
  rw [normalizedDirection,LinearMap.smul_apply,LinearMap.comp_apply,unpackScalar_atom]

lemma expand_direction_full (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2])
    (hw : ∀ i, ‖w i‖ ≤ 1) (hγ : ∀ j, ‖γ j‖ ≤ 1)
    (r k : ℕ) (f : A.ScalarP) (hf : A.rankGe r f) (m : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (ht : A.WideBound f c m) :
    let x := (k.factorial:ℂ_[2])⁻¹ • ((A.direction w γ)^k) (A.unpackScalar f)
    A.Expanded x c (orderCost K N * (m+k) + orderCost K N) ∧
      A.rankGe r (A.repack x) := by
  change A.Expanded (A.normalizedDirection w γ k f) _ _ ∧
    A.rankGe r (A.repack (A.normalizedDirection w γ k f))
  rw [on_columns (A.normalizedDirection w γ k)]
  apply A.expanded_rank_sum _ _ _ _ _ hc
  rintro ⟨s,a⟩ _
  apply A.expanded_rank_sum _ _ _ _ _ hc
  intro u hu
  have hs : r ≤ s.val.card := by
    by_contra! he
    rw [hf s a he] at hu
    simp at hu
  have hm : total (⇑u) ≤ m := by
    have hm' := (ht (s,a)).order hu
    rwa [Finsupp.degree_eq_sum] at hm'
  obtain ⟨hex,hr⟩ := A.expand_direction s a u w γ hw hγ k m hm
  rw [A.normalizedDirection_atom]
  refine ⟨(hex.smul _).mono (by rw [mul_one];exact (ht (s,a)).size _) le_rfl,?_⟩
  rw [map_smul]
  intro t z htz
  rw [Pi.smul_apply,hr t z (htz.trans_le hs),smul_zero]

lemma γ_norm_le (j : Fin K) : ‖A.γ j‖ ≤ 1 := by
  by_cases h : A.γ j = 0
  · simp [h]
  exact (A.normγ j h).le

lemma single_norm_le (i j : Fin n) : ‖(Pi.single i 1 : Fin n → ℂ_[2]) j‖ ≤ 1 := by
  by_cases h : j=i <;> simp [h]

theorem divided : A.DividedBound := by
  refine ⟨orderCost K N,0,?_⟩
  intro r i k f hf
  have he := A.expand_direction_full (Pi.single i 1) A.γ (single_norm_le i) A.γ_norm_le r k f hf
  rw [A.direction_single] at he
  obtain ⟨m,hm⟩ := A.wide_exists f
  obtain ⟨hx,hr⟩ := he m m (by positivity) hm
  refine ⟨_,hr,hx.exact_eq,?_⟩
  intro l c hc ht a
  refine ((he l c hc ht).1.bound a).mono ?_ le_rfl
  rw [pow_zero,mul_one]
  apply le_mul_of_one_le_left hc
  have h : 1 ≤ orderCost K N := by unfold orderCost;omega
  exact_mod_cast h

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDTrans -/
section
/-! Compatibility of rational directional derivatives with scalar coordinates. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family

variable (A : Family n K N) (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2])
    (hw : ∀ i, ‖w i‖ ≤ 1) (hγ : ∀ j, ‖γ j‖ ≤ 1)

lemma all_zero_rank (f : A.ScalarP) : A.rankGe 0 f :=
  fun _ _ h => False.elim (Nat.not_lt_zero _ h)

include hw hγ

theorem unpack_derive (f : A.ScalarP) :
    A.unpackScalar (A.derive w γ f) = A.direction w γ (A.unpackScalar f) := by
  obtain ⟨m,ht⟩ := A.wide_exists f
  have he := A.expand_direction_full w γ hw hγ 0 1 f (A.all_zero_rank f) m m (by positivity) ht
  simpa [derive] using he.1.exact_eq

theorem rank_derive (r : ℕ) (f : A.ScalarP) (hf : A.rankGe r f) : A.rankGe r (A.derive w γ f) := by
  obtain ⟨m,ht⟩ := A.wide_exists f
  have he := A.expand_direction_full w γ hw hγ r 1 f hf m m (by positivity) ht
  simpa [derive] using he.2

theorem unpack_derive_pow (k : ℕ) (f : A.ScalarP) :
    A.unpackScalar ((A.derive w γ ^ k) f) = (A.direction w γ ^ k) (A.unpackScalar f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ' (A.direction w γ),mul_apply_eq_comp,mul_apply_eq_comp,
      A.unpack_derive w γ hw hγ,ih]

theorem wide_divided (k : ℕ) (f : A.ScalarP) (m : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (ht : A.WideBound f c m) :
    A.WideBound ((k.factorial:ℂ_[2])⁻¹ • ((A.derive w γ ^ k) f))
      c (orderCost K N * (m+k) + orderCost K N) := by
  have he := A.expand_direction_full w γ hw hγ 0 k f (A.all_zero_rank f) m c hc ht
  have hp : A.repack ((k.factorial:ℂ_[2])⁻¹ • ((A.direction w γ ^ k) (A.unpackScalar f))) =
      (k.factorial:ℂ_[2])⁻¹ • ((A.derive w γ ^ k) f) := by
    rw [map_smul,← A.unpack_derive_pow w γ hw hγ,A.repack_unpack]
  rw [← hp]
  exact he.1.bound

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
