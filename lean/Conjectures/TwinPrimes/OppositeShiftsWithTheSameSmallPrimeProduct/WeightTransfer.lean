import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Lift

open ProductiveT70
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

variable {W m X : ℕ} {r s : Bool} {S : Finset (Fin m → ℕ)}

lemma signed_sign (r s : Bool) : signed r s = -2 ∨ signed r s = 2 := by
  unfold signed
  split <;> simp

lemma img_sum (H : Regime m X) (hs : S ⊆ box m (Real.log X))
    (f : ℕ → ℕ → ℝ) (W : ℕ) (r s : Bool) :
    (∑ a ∈ S.image mult, ∑ q ∈ combined W X r s, f a q) =
      ∑ a ∈ S, ∑ p ∈ pairs W X r s, f (mult a) (p.1*p.2) := by
  have hi : Set.InjOn mult S := (mult_inj H.hm H.hL).mono hs
  rw [sum_image hi]
  apply sum_congr rfl
  intro a _
  rw [combined,sum_image (join_injective H W r s)]
  rfl

lemma all_rows (H : Regime m X) (hs : S ⊆ box m (Real.log X)) (W : ℕ) (r s : Bool) :
    ∀ a ∈ S.image mult, ∀ q ∈ combined W X r s,
      4*paramX m X^(3/4:ℝ) ≤ (a:ℝ)*q + signed r s ∧
      (a:ℝ)*q + signed r s ≤ paramX m X := by
  intro a ha q hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨_,_,_,hl,hh⟩ := join_props H hq
  obtain ⟨h₁,h₂,_⟩ := output_bounds H (mult_pos H.hm H.hL (hs hu))
    (mult_le H.hm H.hL (hs hu)) hl hh
  rcases signed_sign r s with h|h <;> rw [h] <;> push_cast <;> constructor <;> linarith

lemma typeII_sets (vh : Vaughan75) (W : ℕ) (hW : 2 ≤ W) (h3 : 3 ∣ W)
    (hm : 1000000000000 ≤ m) (r s : Bool) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset (Fin m → ℕ),
      S ⊆ boxW W m (Real.log X) →
      |∑ a ∈ S, (weighted W X r s (mult a) - phis W X m r s (mult a))| ≤
        D * paramX m X / Real.log X^10 := by
  obtain ⟨D,hD,h⟩ := vh m hm (signed r s) (signed_sign r s)
  refine ⟨D,hD,?_⟩
  filter_upwards [(par_tends m).eventually h,regime_eventually (show 1 ≤ m by omega),
    par_lam m,par_log m] with X hX H hl hg
  intro S hs
  have hs' := hs.trans (boxW_sub hW h3)
  have hA : S.image mult ⊆ Aset71 m (lam m (Real.log X)) := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact mult_aset H.hm H.hL (hs' hu)
  have hQ : ∀ q ∈ combined W X r s, q.Coprime 2 ∧ 1 ≤ q ∧ (q:ℝ) ≤ paramX m X + 2 := by
    intro q hq
    obtain ⟨h₁,h₂,h₃,_⟩ := join_props H hq
    exact ⟨h₁,h₂,h₃⟩
  specialize hX (lam m (Real.log X)) hl.1 hl.2 (fun i hi _ => lam_growth H.hL i hi)
    _ _ hA hQ (all_rows H hs' W r s)
  dsimp only at hX
  rw [img_sum H hs',img_sum H hs'] at hX
  have hp : 0 < paramX m X := by linarith [H.par]
  have hL : 0 < Real.log X := by linarith [H.hL]
  have hx : 0 < Real.log (paramX m X) := hL.trans_le hg.1
  rw [Real.rpow_neg hx.le,show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv] at hX
  rw [sum_sub_distrib]
  exact hX.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hL.le hg.1 _))

lemma sum_abs_from_subsets {ι : Type*} (A : Finset ι) (f : ι → ℝ) (B : ℝ)
    (hf : ∀ S : Finset ι, S ⊆ A → |∑ a ∈ S, f a| ≤ B) :
    (∑ a ∈ A, |f a|) ≤ 2 * B := by
  let P := fun a => 0 ≤ f a
  have h₁ := abs_le.mp (hf (A.filter P) (filter_subset _ _))
  have h₂ := abs_le.mp (hf (A.filter (fun a => ¬ P a)) (filter_subset _ _))
  have hsum : (∑ a ∈ A, |f a|) = (∑ a ∈ A.filter P, f a) -
      ∑ a ∈ A.filter (fun a => ¬ P a), f a := by
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    by_cases h : 0 ≤ f a
    · simp [P,h,abs_of_nonneg h]
    · simp [P,h,abs_of_neg (lt_of_not_ge h)]
  rw [hsum]
  linarith

lemma typeII_abs (vh : Vaughan75) (W : ℕ) (hW : 2 ≤ W) (h3 : 3 ∣ W)
    (hm : 1000000000000 ≤ m) (r s : Bool) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      (∑ a ∈ boxW W m (Real.log X), |weighted W X r s (mult a) - phis W X m r s (mult a)|) ≤
        D * paramX m X / Real.log X^10 := by
  obtain ⟨D,hD,h⟩ := typeII_sets vh W hW h3 hm r s
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [h] with X hX
  exact (sum_abs_from_subsets _ _ _ hX).trans (le_of_eq (by ring))

end OppositeT75
