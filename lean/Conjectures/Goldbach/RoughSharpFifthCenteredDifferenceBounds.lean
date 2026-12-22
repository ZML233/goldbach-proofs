import Conjectures.Goldbach.RoughSharpFifthCenteredDifferenceBounds.Profile
open Sharp

theorem Conjectures.Goldbach.RoughSharpFifthCenteredDifferenceBounds : (by
  classical
  exact
    ∀ a b c d e : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ e →
    let δ := max ((a+b+c+d-e)/2) 0
    let K := -([a,b,c,d,e].foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x))
      (fun t : ℝ => (max t 0)^2) 0)
    8 * min a δ * min b δ ≤ K ∧ K ≤ 16 * min a δ * min b δ ∧
    (δ ≤ a → K = 8*δ^2) ∧ (a+b ≤ δ → K = 16*a*b)) := by
  intro a b c d e ha hab hbc hcd hde
  let u := (a+b+c+d-e)/2
  have hh : 2*u ≤ a+b+c := by unfold u;linarith
  have hb : 0 ≤ b := ha.trans hab
  have hprod := mul_nonneg ha hb
  dsimp only
  simp only [expand a b c d e ha hab hbc hcd hde]
  generalize ht0 : (a+b+c+d-e)/2 = w
  have hu0 : w = u := ht0.symm
  rw [hu0]
  clear ht0 hu0 w
  rcases le_total u 0 with h|h
  · rw [max_eq_right h,min_eq_right ha,min_eq_right hb,low h,
        low (by linarith : u-a ≤ 0),low (by linarith : u-b ≤ 0),
        low (by linarith : u-c ≤ 0),low (by linarith : u-d ≤ 0),
        low (by linarith : u-a-b ≤ 0)]
    refine ⟨by norm_num,by norm_num,fun _ => by norm_num,fun ht => ?_⟩
    rw [show a = 0 by linarith]; ring
  rw [max_eq_left h,high h]
  rcases le_total u a with hu|hu
  · rw [min_eq_right hu,min_eq_right (hu.trans hab),
        low (by linarith : u-a ≤ 0),low (by linarith : u-b ≤ 0),
        low (by linarith : u-c ≤ 0),low (by linarith : u-d ≤ 0),
        low (by linarith : u-a-b ≤ 0)]
    refine ⟨by nlinarith,by nlinarith,fun _ => by ring,fun ht => ?_⟩
    rw [show a = 0 by linarith,show u = 0 by linarith];ring
  rw [min_eq_left hu,high (by linarith : 0 ≤ u-a)]
  rcases le_total u b with hv|hv
  · rw [min_eq_right hv,low (by linarith : u-b ≤ 0),
        low (by linarith : u-c ≤ 0),low (by linarith : u-d ≤ 0),
        low (by linarith : u-a-b ≤ 0)]
    refine ⟨by nlinarith,by nlinarith,fun ht => ?_,fun ht => ?_⟩
    · rw [show u = a by linarith];ring
    · rw [show a = 0 by linarith];ring
  rw [min_eq_left hv,high (by linarith : 0 ≤ u-b)]
  rcases le_total (a+b) u with hw|hw
  · rw [high (by linarith : 0 ≤ u-a-b),low (by linarith : u-c ≤ 0),
        low (by linarith : u-d ≤ 0)]
    refine ⟨by nlinarith,by nlinarith,fun ht => ?_,fun _ => by ring⟩
    rw [show a = 0 by linarith,show u = 0 by linarith,show b = 0 by linarith];ring
  rw [low (by linarith : u-a-b ≤ 0)]
  let x := a+b-u
  let y := max (u-c) 0
  let z := max (u-d) 0
  have hx : 0 ≤ x := by unfold x;linarith
  have hz : 0 ≤ z := le_max_right _ _
  have hzy : z ≤ y := max_le_max (by linarith) le_rfl
  have hy := hz.trans hzy
  have hyx : y ≤ x := max_le (by unfold x;linarith) hx
  have hxy : x+y ≤ a := by
    rw [← le_sub_iff_add_le']
    exact max_le (by unfold x;linarith) (by unfold x;linarith)
  have key : x^2 + y^2 + z^2 ≤ a*b := by
    nlinarith only [mul_self_le_mul_self hz hzy,mul_le_mul_of_nonneg_right hyx hy,
      mul_self_le_mul_self (add_nonneg hx hy) hxy,mul_le_mul_of_nonneg_left hab ha,mul_nonneg hx hy]
  change (a+b-u)^2 + (max (u-c) 0)^2 + (max (u-d) 0)^2 ≤ a*b at key
  unfold p
  refine ⟨by linarith only [key],by nlinarith only [sq_nonneg (a+b-u),sq_nonneg (max (u-c) 0),sq_nonneg (max (u-d) 0)],fun ht => ?_,fun ht => ?_⟩
  · rw [max_eq_right (by linarith : u-c ≤ 0),max_eq_right (by linarith : u-d ≤ 0),
        show u = a by linarith, show b = a by linarith];ring
  · rw [max_eq_right (by linarith : u-c ≤ 0),max_eq_right (by linarith : u-d ≤ 0),
        show u = a+b by linarith];ring
