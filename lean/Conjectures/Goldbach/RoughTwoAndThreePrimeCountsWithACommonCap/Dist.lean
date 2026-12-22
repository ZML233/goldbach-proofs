import Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap.Sand

noncomputable section
open Finset Filter
open scoped Classical
namespace CapRow


private theorem cut_lip (b:ℝ) : Lay.lip 1 (cut b) := by
  intro x hx u hu
  rw [one_mul]
  unfold cut
  have h := le_abs_self (x-u)
  have h' := neg_le_abs (x-u)
  rcases le_total (1-b-x) 0 with h₁|h₁ <;>
    rcases le_total (1-b-u) 0 with h₂|h₂ <;>
      simp only [max_eq_left h₁,max_eq_right h₁,max_eq_left h₂,max_eq_right h₂] <;>
      rw [abs_le] <;> constructor <;> linarith [abs_nonneg (x-u)]

private theorem constant_lip (a:ℝ) : Lay.lip 1 (fun _ => a) := by
  intro x hx u hu
  simp

theorem dist {ε:ℝ} (he:0<ε) : ∀ᶠ N:ℕ in atTop, 4 ≤ N → ∀ b:ℝ, 0 ≤ b →
    |mass N b - vol b| ≤ ε := by
  obtain ⟨C,hC,N₀,h⟩ := Lay.total
  filter_upwards [eventually_ge_atTop N₀, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2000*C/ε)] with N hN hl
  intro hn b hb
  have hg : Lay.Good 1 (fun _ => 0) (cut b) (fun _ => 1) (fun _ _ => 1) := by
    intro x hx
    refine ⟨by norm_num,⟨le_max_left ..,max_le (by norm_num) (by linarith [hx.1])⟩,
      ⟨by norm_num,le_rfl⟩,by intros;norm_num,?_⟩
    intro y _ v _
    simp
  have hm := (h N hN (by omega) (1/10) 1 (by norm_num) (by norm_num) (by norm_num)
    _ _ _ _ hg).2 (constant_lip 0) (cut_lip b) (constant_lip 1) (fun _ _ => constant_lip 1)
    1 (by constructor <;> norm_num)
  simp only [zero_div,zero_add,one_mul] at hm
  have lp : 0 < Lay.L N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  change 2000*C/ε ≤ Lay.L N at hl
  refine le_trans hm ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ he).mp hl]
