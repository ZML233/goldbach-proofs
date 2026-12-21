import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Base
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Defs

namespace V16
open V17 Finset MeasureTheory Filter
open Am16.Small
open scoped Real
noncomputable section

lemma f_single {K p : ℕ} (G : ℂ → ℂ) (hG : LG G) (g : ℕ → ℝ) (a : ℝ)
    (hp : p ≤ K) (hpk : K < 2*p) (hpr : p.Prime) :
    Single (fun x => (f G K g x (a:ℂ)).re) p (phase G a p + g p) := by
  intro z
  let y := ins (idxP K p) z
  let T (u : ℝ) (n : ℕ) := 2 * Complex.cos (theta G (a:ℂ) +
    ((2*π*xg K (y u) g (idxP K n):ℝ):ℂ) - (a:ℂ) * (Real.log n:ℂ)) / (Real.sqrt n:ℂ)
  refine ⟨(rr K (a:ℂ) + ∑ n ∈ (Icc 1 K).erase p, T 0 n).re, fun u => ?_⟩
  change (rr K (a:ℂ) + ∑ n ∈ Icc 1 K, T u n).re = _
  have he : (∑ n ∈ (Icc 1 K).erase p, T u n) = ∑ n ∈ (Icc 1 K).erase p, T 0 n := by
    apply sum_congr rfl
    intro n hn
    obtain ⟨hne, hmem⟩ := mem_erase.mp hn
    obtain ⟨hn1, hnK⟩ := mem_Icc.mp hmem
    have hi : (idxP K n).val = n := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hnK)
    have hd : ¬ p ∣ n := fun h => hne (Nat.eq_of_dvd_of_lt_two_mul (Nat.ne_of_gt hn1) h (by omega))
    simp only [T, xg, y, hi, arg_other hp hd z u]
  rw [← sum_erase_add _ _ (mem_Icc.mpr ⟨hpr.one_le,hp⟩ : p ∈ Icc 1 K),
    he, ← add_assoc, Complex.add_re]
  have ht : theta G (a:ℂ) = ((theta G (a:ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [theta_ofReal_im G hG a]
  have hi : (idxP K p).val = p := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hp)
  have ha : 2*π*xg K (y u) g (idxP K p) = 2*π*u + g p := by
    rw [xg, hi, arg_self hp hpr, mul_add, mul_div_cancel₀ _ (by positivity)]
  have hatom : T u p = (atom p (phase G a p + g p) u : ℂ) := by
    unfold T atom phase
    rw [ha, ht, Complex.ofReal_re]
    push_cast
    ring_nf
  rw [hatom, Complex.ofReal_re]

theorem eventually_f_log : ∀ᶠ K : ℕ in atTop, ∀ (G : ℂ → ℂ), LG G →
    ∀ (g : ℕ → ℝ) (a : ℝ),
    (∀ᵐ x ∂μ K, f G K g x (a:ℂ) ≠ 0) ∧
    Integrable (fun x => (max 0 (-Real.log ‖f G K g x (a:ℂ)‖))^2) (μ K) ∧
    (∫ x, (max 0 (-Real.log ‖f G K g x (a:ℂ)‖))^2 ∂μ K) ≤
      256 + 8 * Real.log (100*(16*h K))^2 := by
  filter_upwards [eventually_var] with K hk G hG g a
  have hc : Continuous (fun x => f G K g x (a:ℂ)) := by
    unfold f F xg arg
    fun_prop
  apply log_of_small hc hk.2.1
  apply small (Y := fun x => (f G K g x (a:ℂ)).re) (by fun_prop)
    (upperPrimes K) (fun p => phase G a p + g p)
    (fun p hp => ⟨(upper_spec K p hp).1, (upper_spec K p hp).2.1⟩) hk.1 _ hk.2.1 hk.2.2
  intro p hp
  obtain ⟨hle, hlt, hpr⟩ := upper_spec K p hp
  exact f_single G hG g a hle hlt hpr

end
end V16
