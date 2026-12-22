import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Boundary
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Pnt
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Quad

noncomputable section
open Finset Filter
open scoped Classical
namespace Lay

variable {N p : ℕ} {η C : ℝ} {a b : ℝ → ℝ}

def mass (N : ℕ) (C : ℝ) := ∀ (s : Finset ℕ) (η : ℝ), 0 < η →
    s ⊆ Nat.primesLE N → (∀ q ∈ s, η ≤ X N q) → (∑ q ∈ s, (1:ℝ)/q) ≤ C / η

theorem mass_P (h : large N) (he : 0 < η) (hs : mass N C) :
    (∑ p ∈ P N η, (1:ℝ)/p) ≤ (1+C)/η := by
  refine (hs (P N η) η he ?_ (fun _ hp => (pX h hp).1)).trans ?_
  · exact fun _ hp => Nat.mem_primesLE.mpr ⟨(p_lt hp).le,prime_p hp⟩
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he.le

theorem mass_Q (h : large N) (he : 0 < η) (hs : mass N C) (hp : p ∈ P N η) :
    (∑ q ∈ bigger N p a b, (1:ℝ)/q) ≤ C / η := by
  refine hs _ _ he (fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).1) ?_
  intro q hq
  exact (pX h hp).1.trans (max_le_iff.mp (mem_filter.mp (mem_filter.mp hq).1).2.1).1

private lemma mass_bound (h : large N) (hc : 1 ≤ C) (hQ : QD N C) :
    mass N (1+C) := by
  have hl := h.lp
  have hcp : 0 ≤ C := by linarith
  have hf := hQ 0 1 1 0 (fun _ => 1) le_rfl le_rfl zero_le_one le_rfl
    (by intro _ _; simp) (by intro _ _ _ _; simp)
  have hu : (∑ p ∈ box N 0 1, X N p / p) ≤ 1+C := by
    have h' := (abs_le.mp hf).2
    simp only [mul_one,add_zero] at h'
    have ht : (∫ _x in Set.Icc (0:ℝ) 1, (1:ℝ)) = 1 := by simp
    rw [ht] at h'
    linarith [div_le_self hcp h.2.1]
  intro s η he hs hη
  have hsub : s ⊆ box N 0 1 := by
    intro q hq
    obtain ⟨hlq,hp⟩ := Nat.mem_primesLE.mp (hs hq)
    refine mem_filter.mpr ⟨hs hq,he.le.trans (hη q hq),?_⟩
    rw [X,div_le_iff₀ hl,one_mul]
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hlq)
  rw [le_div_iff₀ he,sum_mul]
  refine le_trans ?_ hu
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · exact sum_le_sum fun q hq => by
      rw [one_div,← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hη q hq) (by positivity)
  · exact fun _ hq _ => div_nonneg (mem_filter.mp hq).2.1 (by positivity)

private lemma large_eventually : ∀ᶠ N : ℕ in atTop, large N := by
  have hb := (isLittleO_log_rpow_rpow_atTop (8:ℕ) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1),tendsto_natCast_atTop_atTop.eventually hb] with N hn hl hb'
  refine ⟨hn,hl,?_⟩
  simpa [L,Real.norm_of_nonneg] using (le_trans (le_abs_self _)
    (show |Real.log N ^ ((8:ℕ):ℝ)| ≤ 1 * ‖(N:ℝ)^(1:ℝ)‖ from hb'))

theorem inputs : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    large N ∧ PNT N C ∧ QD N C ∧ mass N C := by
  obtain ⟨c,hc,hp⟩ := uniform_pi
  obtain ⟨d,hd,hq⟩ := quadrature
  let C := 1+c+d
  have hcC : c ≤ C := by unfold C; linarith
  have hdC : d ≤ C := by unfold C; linarith
  refine ⟨C,hc.trans hcC,?_⟩
  filter_upwards [large_eventually,hp,hq] with N h hp' hq'
  have hl := h.lp
  have Q : QD N d := hq' h.1
  refine ⟨h,?_,?_,?_⟩
  · intro u hu hu1
    have hu0 : 0 ≤ u := by linarith
    obtain ⟨h₁,h₂⟩ := hp' h.1 u hu hu1
    exact ⟨h₁.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcC hu0) hl.le),fun t ht =>
      (h₂ t ht).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcC hu0) (sq_nonneg _))⟩
  · intro a b M D f h1 h2 h3 h4 h5 h6
    exact (Q a b M D f h1 h2 h3 h4 h5 h6).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdC (add_nonneg h3 h4)) hl.le)
  · intro s η he hs hx
    exact (mass_bound h hd Q s η he hs hx).trans (div_le_div_of_nonneg_right
      (by unfold C; linarith) he.le)

end Lay
