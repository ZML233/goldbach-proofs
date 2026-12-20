import Conjectures.Erdos.P114.M2498
noncomputable section
open Metric Set
namespace EHP
inductive QuinticPair where
  | ab | ac | ad | bc | bd | cd
  deriving Inhabited, DecidableEq, Repr
def QuinticPair.apply {α β : Type*} (i : QuinticPair) (a b c d : α) (f : α → α → α → α → β) : β :=
  match i with
  | .ab => f a b c d
  | .ac => f a c b d
  | .ad => f a d b c
  | .bc => f b c a d
  | .bd => f b d a c
  | .cd => f c d a b
def quinticValueChord (u v : ℂ) (i : QuinticPair) : ℂ :=
  i.apply 0 (quinticShapeOne u v) (quinticShapeAt u v) (quinticShapeAt v u) fun a b _ _ => b-a
def quinticRawChord (a b c d : ℂ) : ℂ :=
  -(b-a)^3*(5*(a+b-2*c)*(a+b-2*d)+(b-a)^2)
theorem quintic_scaled_chord (s u v : ℂ) (i : QuinticPair) :
    i.apply 0 s (s*u) (s*v) quinticRawChord=24*s^5*quinticValueChord u v i := by
  cases i <;> unfold quinticValueChord <;>
    simp only [QuinticPair.apply,quinticRawChord,quinticShapeOne,quinticShapeAt] <;> ring
theorem quintic_shape_parallel_chords {u v : ℂ} (h : QuinticShapeData u v) (k : ℂ)
    (i j : QuinticPair) :
    (k*quinticValueChord u v i).re*(k*quinticValueChord u v j).im-
      (k*quinticValueChord u v i).im*(k*quinticValueChord u v j).re=0 := by
  obtain ⟨b,a,hcol⟩ := h.collinear
  have diff (z w : ℂ) (hz : z∈quinticShapeValues u v) (hw : w∈quinticShapeValues u v) :
      ∃ t : ℝ, w-z=a*(t:ℂ) := by
    obtain ⟨t,rfl⟩ := hcol hz
    obtain ⟨s,rfl⟩ := hcol hw
    exact ⟨s-t,by push_cast; ring⟩
  have repr (i : QuinticPair) : ∃ t : ℝ, quinticValueChord u v i=a*(t:ℂ) := by
    cases i <;> apply diff <;> simp [quinticShapeValues]
  obtain ⟨s,hs⟩ := repr i
  obtain ⟨t,ht⟩ := repr j
  rw [hs,ht,←mul_assoc,←mul_assoc]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,zero_add]
  ring
theorem quintic_shape_diameter_sq_of_chords (u v : ℂ) (k B : ℝ)
    (h : ∀ i, (k*‖quinticValueChord u v i‖)^2≤B) :
    (k*diam (quinticShapeValues u v))^2≤B := by
  have hB : 0≤B := (sq_nonneg _).trans (h .ab)
  obtain ⟨z,hz,w,hw,hd⟩ := compact_diameter_pair (quinticShapeValues u v)
    (by simp [quinticShapeValues]) ⟨0,by simp [quinticShapeValues]⟩
  rw [←hd]
  simp only [quinticShapeValues,mem_insert_iff,mem_singleton_iff] at hz hw
  have diag (a : ℂ) : (k*‖a-a‖)^2 ≤ B := by simpa using hB
  have rev (a b : ℂ) (hab : (k*‖b-a‖)^2 ≤ B) : (k*‖a-b‖)^2 ≤ B := by
    rw [norm_sub_rev]; exact hab
  rcases hz with rfl|rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl|rfl
  · exact diag _
  · exact rev _ _ (h .ab)
  · exact rev _ _ (h .ac)
  · exact rev _ _ (h .ad)
  · exact h .ab
  · exact diag _
  · exact rev _ _ (h .bc)
  · exact rev _ _ (h .bd)
  · exact h .ac
  · exact h .bc
  · exact diag _
  · exact rev _ _ (h .cd)
  · exact h .ad
  · exact h .bd
  · exact h .cd
  · exact diag _
theorem quintic_shape_bound_of_power_test (f g d s : ℝ)
    (hf : 0≤f) (hg : 0≤g) (hd : 0≤d) (hs : 0≤s)
    (ht : 17^20*((24*s^5*d)^2)^2 < 7^20*48^4*((16*s^2*f)^2)^5 ∨
      17^30*((24*s^5*d)^2)^3 < 2^40*5^30*48^6*((32*s^3*g)^2)^5) :
    17/16*(d/2)^(1/5:ℝ)<max (7/4*Real.sqrt f) (5/2*g^(1/3:ℝ)) := by
  by_contra! H
  replace H := max_le_iff.mp H
  have hr : ((d/2)^(1/5:ℝ))^5=d/2 := by
    rw [←Real.rpow_natCast _ 5,←Real.rpow_mul (by positivity : 0≤d/2)]
    norm_num
  have ht₃ : (g^(1/3:ℝ))^3=g := by
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul hg]
    norm_num
  rcases ht with h|h
  · have hcmp := pow_le_pow_left₀ (by positivity : 0≤7/4*Real.sqrt f) H.1 20
    rw [mul_pow,mul_pow,show (Real.sqrt f)^20=((Real.sqrt f)^2)^10 by ring,
      Real.sq_sqrt hf,show ((d/2)^(1/5:ℝ))^20=(((d/2)^(1/5:ℝ))^5)^4 by ring,hr] at hcmp
    linarith only [mul_le_mul_of_nonneg_right hcmp (pow_nonneg hs 20),h]
  · have hcmp := pow_le_pow_left₀ (by positivity : 0≤5/2*g^(1/3:ℝ)) H.2 30
    rw [mul_pow,mul_pow,show (g^(1/3:ℝ))^30=((g^(1/3:ℝ))^3)^10 by ring,ht₃,
      show ((d/2)^(1/5:ℝ))^30=(((d/2)^(1/5:ℝ))^5)^6 by ring,hr] at hcmp
    linarith only [mul_le_mul_of_nonneg_right hcmp (pow_nonneg hs 30),h]
end EHP
