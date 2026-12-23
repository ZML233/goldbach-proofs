import Mathlib

theorem Conjectures.CenterManuscripts.AckTrianglePoint : (by
  classical
  exact ∀ a b c d : ℚ, 0<a → 0<b → 0<c → a^2+b^2=c^2 → a*b/2=d → (let x := d*(c+a)/b; let y := 2*d*x/b; 0<x ∧ 0<y ∧ x*(x^2-d^2)=y^2)) := by
  intro a b c d ha hb hc hp harea
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hd : 0 < d := by
    have hab := mul_pos ha hb
    linarith [harea]
  dsimp only
  have hsum : 0 < c + a := by linarith
  have hx : 0 < d * (c + a) / b := div_pos (mul_pos hd hsum) hb
  refine ⟨hx, div_pos (mul_pos (mul_pos (by norm_num) hd) hx) hb, ?_⟩
  have h2d : a * b = 2 * d := by linarith [harea]
  field_simp
  nlinarith [hp, h2d]
