import Conjectures.TriangleLogSaving.B05bV2.Estimate

/-! Convergence along the prime-index subsequence. -/

noncomputable section
namespace TLSJoin
open Filter Topology Real

theorem center_limit (v : ℕ → ℕ) (hv : StrictMono v) (hp : ∀ j, chosen (v j)) :
    Tendsto (fun j => triangle (X (v j)) / (halfX (v j) * L (v j)^3))
      atTop (𝓝 (1/(4*π))) := by
  have he := (budget_div.comp hv.tendsto_atTop).const_mul errorConstant
  rw [mul_zero] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze' he (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hv.tendsto_atTop.eventually active_event] with j hj
  rw [Real.norm_eq_abs]
  exact relative_error (hj (hp j))

theorem triangle_limit (v : ℕ → ℕ) (hv : StrictMono v) (hp : ∀ j, chosen (v j)) :
    Tendsto (fun j => triangle (X (v j)) / ((X (v j):ℝ) * log (X (v j))^3))
      atTop (𝓝 (1/(8*π))) := by
  have hd := ((((L_top.comp hv.tendsto_atTop).const_div_atTop (log 2)).const_add 1).pow 3).const_mul 2
  rw [add_zero,one_pow,mul_one] at hd
  have ht := (center_limit v hv hp).div hd (by norm_num)
  rw [show 1/(4*π)/2 = 1/(8*π) by ring] at ht
  apply ht.congr'
  filter_upwards with j
  change triangle (X (v j)) / (halfX (v j) * L (v j)^3) /
    (2*(1+log 2/L (v j))^3) = _
  rw [X_log,X_eq]
  have hl := L_pos (v j)
  rw [div_div]
  congr 1
  field_simp

end TLSJoin
