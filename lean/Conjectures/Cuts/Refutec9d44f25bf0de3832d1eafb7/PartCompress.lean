import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxBase
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem runningMax (F : ℝ → ℝ) (hF : Monotone F) (h0 : ∀ t, 0 ≤ F t) :
    ∃ g : ℝ → ℝ, (∀ t, t - F t ≤ g t ∧ g t ≤ t) ∧
      (∀ t v, |g t - g v| ≤ |t - v|) ∧
      ∀ a b, a ≤ b → (∀ r, a ≤ r → r ≤ b → r - a ≤ F r - F a) → g b = g a := by
  let S := fun t : ℝ => (fun r => r - F r) '' Set.Iic t
  let g := fun t => sSup (S t)
  have mem (t : ℝ) : t - F t ∈ S t := ⟨t, Set.mem_Iic.mpr le_rfl, rfl⟩
  have upper (t : ℝ) : t ∈ upperBounds (S t) := by
    rintro _ ⟨r, hr, rfl⟩
    exact (sub_le_self r (h0 r)).trans hr
  have below (t : ℝ) : t - F t ≤ g t :=
    le_csSup ⟨t, upper t⟩ (mem t)
  have mono : Monotone g := by
    intro a b hab
    exact csSup_le_csSup ⟨b, upper b⟩ ⟨_, mem a⟩
      (Set.image_mono (Set.Iic_subset_Iic.mpr hab))
  have bound (a b c : ℝ) (ha : g a ≤ c)
      (h : ∀ r, a ≤ r → r ≤ b → r - F r ≤ c) : g b ≤ c := by
    apply csSup_le ⟨_, mem b⟩
    rintro _ ⟨r, hr, rfl⟩
    rcases le_total r a with hra | har
    · exact (below r).trans ((mono hra).trans ha)
    · exact h r har hr
  have step (a b : ℝ) (hab : a ≤ b) : |g b - g a| ≤ |b - a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (mono hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
    apply sub_le_iff_le_add.mpr
    apply bound a b _ (le_add_of_nonneg_left (sub_nonneg.mpr hab))
    intro r har hrb
    linarith only [hrb, hF har, below a]
  refine ⟨g, fun t => ⟨below t, csSup_le ⟨_, mem t⟩ (upper t)⟩, ?_, ?_⟩
  · intro t v
    rcases le_total v t with h | h
    · exact step v t h
    · rw [abs_sub_comm, abs_sub_comm t v]
      exact step t v h
  · intro a b hab h
    refine le_antisymm (bound a b _ le_rfl ?_) (mono hab)
    intro r har hrb
    linarith only [h r har hrb, below a]

theorem compress (s : Finset ℕ) (U : ℕ → ℝ) (W : ℝ) (hw : 0 < W) (R : ℕ) (hr : 0 < R) :
 ∃ φ : ℝ → ℝ, (∀ t, |φ t| ≤ 8 * W * (s.card:ℝ) / R) ∧
 (∀ t v, |(t-v)-(φ t-φ v)| ≤ |t-v|) ∧
 ∀ i ∈ s, R ≤ (s.filter fun j => |U j - U i| ≤ 2*W).card → ∀ v, |U i - v| ≤ W → φ (U i) - φ v = U i - v := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast hr
  let f := fun (j : ℕ) (t : ℝ) => max 0 (min (6 * W) (t - U j + 3 * W))
  let F := fun t => (∑ j ∈ s, f j t) / (R : ℝ)
  have hf (j : ℕ) : Monotone (f j) := by
    intro a b hab
    dsimp [f]
    gcongr
  have hF : Monotone F := by
    intro a b hab
    exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => hf j hab) hR.le
  have h0 (t : ℝ) : 0 ≤ F t :=
    div_nonneg (sum_nonneg fun _ _ => le_max_left _ _) hR.le
  obtain ⟨g, hg, hdist, hflat⟩ := runningMax F hF h0
  refine ⟨fun t => t - g t, ?_, ?_, ?_⟩
  · intro t
    rw [abs_of_nonneg (sub_nonneg.mpr (hg t).2)]
    calc
      t - g t ≤ F t := by linarith only [(hg t).1]
      _ ≤ (∑ _j ∈ s, 8 * W) / (R : ℝ) := by
        apply div_le_div_of_nonneg_right _ hR.le
        apply sum_le_sum
        intro j _
        exact max_le (by positivity) ((min_le_left _ _).trans (by linarith only [hw]))
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm (s.card : ℝ)]
  · intro t v
    rw [show t - v - (t - g t - (v - g v)) = g t - g v by ring]
    exact hdist t v
  · intro i _ hi v hv
    let A := s.filter fun j => |U j - U i| ≤ 2 * W
    let a := U i - W
    have linear (j : ℕ) (hj : j ∈ A) (r : ℝ) (har : a ≤ r) (hrb : r ≤ U i + W) :
        f j r = r - U j + 3 * W := by
      obtain ⟨hl, hu⟩ := abs_le.mp (mem_filter.mp hj).2
      dsimp [a] at har
      exact (congrArg (max (0 : ℝ)) (min_eq_right (by linarith only [hl, hrb]))).trans
        (max_eq_right (by linarith only [hu, har]))
    have flat (b : ℝ) (hab : a ≤ b) (hb : b ≤ U i + W) : g b = g a := by
      apply hflat a b hab
      intro r har hrb
      have hcard : (R : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hi
      have hr' := hrb.trans hb
      unfold F
      rw [← sub_div, le_div_iff₀ hR, ← sum_sub_distrib]
      calc
        (r - a) * (R : ℝ) ≤ (r - a) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (sub_nonneg.mpr har)
        _ = ∑ _j ∈ A, (r - a) := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ j ∈ A, (f j r - f j a) := by
          apply sum_congr rfl
          intro j hj
          rw [linear j hj r har hr', linear j hj a le_rfl (har.trans hr')]
          ring
        _ ≤ ∑ j ∈ s, (f j r - f j a) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          exact fun j _ _ => sub_nonneg.mpr (hf j har)
    obtain ⟨hl, hu⟩ := abs_le.mp hv
    dsimp [a] at flat
    change U i - g (U i) - (v - g v) = U i - v
    rw [flat (U i) (by linarith only [hw]) (by linarith only [hw]),
        flat v (by linarith only [hu]) (by linarith only [hl])]
    ring

end Mx
