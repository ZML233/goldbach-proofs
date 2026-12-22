import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.Finish

/- The ordered-to-distinct argument uses Five.Collision.five and Five.Collision.loss
from RedTeamBLinnikFiveShortFirstMoment. The residue condition is imposed on
the full ordered tuple before repeated exponents are discarded. -/
noncomputable section
open Finset Filter
namespace LagBalanced
open Five

def mask (n r d : ℕ) : ℝ := if d % 3 = r then rep (n-d) else 0

def ordered (n l r : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 l, ∑ b ∈ Icc 1 l, ∑ c ∈ Icc 1 l, ∑ i ∈ Icc 1 l, ∑ j ∈ Icc 1 l,
    mask n r (2^a + 2^b + 2^c + 2^i + 2^j)

def mass (n l r : ℕ) : ℝ :=
  ∑ d ∈ ((((Icc 1 l).powersetCard 5).image Collision.code).filter (· < n)).filter (· % 3 = r),
    rep (n-d)

lemma mask_nonneg (n r d : ℕ) : 0 ≤ mask n r d := by
  unfold mask
  split
  · exact rep_nonneg _
  · exact le_rfl

lemma mask_le (n r d : ℕ) : mask n r d ≤ rep (n-d) := by
  unfold mask
  split
  · exact le_rfl
  · exact rep_nonneg _

lemma masked_sum (n r l : ℕ) :
    ∑ d ∈ ((Icc 1 l).powersetCard 5).image Collision.code, mask n r d = mass n l r := by
  unfold mass
  rw [sum_filter]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro d hd hn
  have h : n ≤ d := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hd,h⟩)
  simp [mask,Nat.sub_eq_zero_of_le h,rep_zero]

theorem remove_repeats {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r : ℕ,
      let l := Nat.log 2 n / 20
      ordered n l r ≤ 120 * mass n l r + 10 * (δ * n * (l:ℝ)^5) := by
  filter_upwards [Collision.loss hδ] with n hn he r
  let l := Nat.log 2 n / 20
  have ht := Collision.five (Icc 1 l) (mask n r) (mask_nonneg _ _)
  rw [masked_sum] at ht
  refine ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine le_trans ?_ (hn he l rfl)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => mask_le _ _ _

def OrderedEstimate : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∀ r : ℕ, r < 3 → r ≠ n % 3 →
      c * (n:ℝ) * ((Nat.log 2 n / 20:ℕ):ℝ)^5 ≤ ordered n (Nat.log 2 n / 20) r

theorem from_ordered (h : OrderedEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ r ∈ range 3, r ≠ n % 3 →
      c * (n:ℝ) * ((Nat.log 2 n / 20:ℕ):ℝ)^5 ≤ mass n (Nat.log 2 n / 20) r := by
  obtain ⟨c,hc,hh⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.and (remove_repeats (show 0 < c/20 by positivity)))
  refine ⟨c/240,by positivity,N,?_⟩
  intro n hn he r hr hne
  obtain ⟨hmain,herr⟩ := hN n hn
  have hl := hmain he r (mem_range.mp hr) hne
  have hu := herr he r
  dsimp only at hu
  linarith only [hl,hu]

end LagBalanced
