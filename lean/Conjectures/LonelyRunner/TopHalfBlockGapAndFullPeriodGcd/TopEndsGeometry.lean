import Mathlib
namespace LRTop

/-- In phase space, the next safe closed arc is at most 2δ away,
including equality. No assumptions on the sign of the interval endpoints. -/
theorem single_on_interval (left right d w : ℝ) (dw : 0<w)
    (dp : 0<d) (half : 2*d≤1) (wide : 2*d≤w*(right-left)) :
    ∃ t ∈ Set.Icc left right, d ≤ min (Int.fract (w*t)) (1-Int.fract (w*t)) := by
  let k : ℤ := ⌊w*left+d⌋
  have kl : (k:ℝ)≤w*left+d := Int.floor_le _
  have kr : w*left+d<(k:ℝ)+1 := Int.lt_floor_add_one _
  let y := max (w*left) ((k:ℝ)+d)
  have ymin : (k:ℝ)+d ≤ y := le_max_right _ _
  have ymax : y ≤ (k:ℝ)+1-d := max_le (by linarith) (by linarith)
  have ly : w*left≤y := le_max_left _ _
  have yl : y ≤ w*right := max_le (by nlinarith) (by nlinarith)
  have floor : ⌊y⌋=k := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have wy : w*(y/w)=y := mul_div_cancel₀ y dw.ne' |> (by simpa [mul_comm] using ·)
  refine ⟨y/w,⟨(le_div_iff₀ dw).mpr (by simpa [mul_comm] using ly),
    (div_le_iff₀ dw).mpr (by simpa [mul_comm] using yl)⟩,?_⟩
  rw [wy,Int.fract,floor]
  exact le_min (by linarith) (by linarith)

/-- Translating by an integral multiple of 1/g preserves every phase
of speeds divisible by g. A closed interval of width 1/g always contains
such a translate, even if the width bound is exact. -/
theorem period_on_interval (left right tstar : ℝ) (g : ℕ) (gp : 0<g)
    (wide : 1/(g:ℝ) ≤ right-left) :
    ∃ t∈Set.Icc left right,∀ w : ℕ,g∣w→Int.fract ((w:ℝ)*t)=Int.fract ((w:ℝ)*tstar) := by
  have gr : (0:ℝ)<g := by exact_mod_cast gp
  let z : ℤ := ⌈(left-tstar)*(g:ℝ)⌉
  have zl : (left-tstar)*(g:ℝ)≤z := Int.le_ceil _
  have zu : (z:ℝ)<(left-tstar)*(g:ℝ)+1 := Int.ceil_lt_add_one _
  have span := (div_le_iff₀ gr).mp wide
  have low : left-tstar≤(z:ℝ)/g := (le_div_iff₀ gr).mpr zl
  have high : (z:ℝ)/g≤right-tstar := (div_le_iff₀ gr).mpr (by nlinarith)
  refine ⟨tstar+(z:ℝ)/g,⟨by linarith,by linarith⟩,?_⟩
  rintro w ⟨m,rfl⟩
  have eq : ((g*m:ℕ):ℝ)*(tstar+(z:ℝ)/g) =
      ((g*m:ℕ):ℝ)*tstar+(((m:ℤ)*z:ℤ):ℝ) := by
    push_cast
    field_simp
  rw [eq,Int.fract_add_intCast]

end LRTop
