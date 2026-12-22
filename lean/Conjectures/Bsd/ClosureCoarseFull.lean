import Mathlib
import Conjectures.Bsd.ClosureLaplaceZeroOfMoments
open MeasureTheory
namespace Coarse

def Has (s : ℝ) (f : ℝ → ℝ) (y : ℝ) : Prop :=
  IntegrableOn (fun x => f x * Real.exp (-s*x)) (Set.Ioi 0) ∧
  s^2*(∫ x in Set.Ioi (0:ℝ), f x * Real.exp (-s*x)) = y

variable {s a b : ℝ} {f g : ℝ → ℝ}

lemma Has.plus (h : Has s f a) (k : Has s g b) : Has s (fun x => f x + g x) (a+b) := by
  unfold Has
  simp_rw [add_mul]
  refine ⟨h.1.add k.1,?_⟩
  rw [integral_add h.1 k.1,mul_add,h.2,k.2]

lemma Has.minus (h : Has s f a) (k : Has s g b) : Has s (fun x => f x - g x) (a-b) := by
  unfold Has
  simp_rw [sub_mul]
  refine ⟨h.1.sub k.1,?_⟩
  rw [integral_sub h.1 k.1,mul_sub,h.2,k.2]

lemma Has.scale (h : Has s f a) (r : ℝ) : Has s (fun x => r * f x) (r*a) := by
  unfold Has
  simp_rw [mul_assoc]
  refine ⟨h.1.integrable.const_mul r,?_⟩
  rw [integral_const_mul,mul_left_comm,h.2]

lemma expShift (h : a < s) : Has s (fun x => Real.exp (a*x)) (s^2/(s-a)) := by
  unfold Has
  simp_rw [← Real.exp_add,show ∀ x : ℝ, a*x+-s*x = (a-s)*x by intro x; ring]
  refine ⟨integrableOn_exp_mul_Ioi (by linarith) 0,?_⟩
  rw [integral_exp_mul_Ioi (by linarith),mul_zero,Real.exp_zero]
  rw [show a-s = -(s-a) by ring,div_neg]
  ring

lemma mono (n : ℕ) (h : 0 < s) :
    Has s (fun x => x ^ n) (s^2 * ((1 / s)^(n+1) * n.factorial)) := by
  have t := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (n:ℝ)+1 by positivity) h
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,← Nat.cast_add_one] at t
  simp only [Real.rpow_natCast,← neg_mul] at t
  refine ⟨?_,congrArg (fun v => s^2*v) t⟩
  by_contra hh
  rw [integral_undef hh] at t
  exact (by positivity : (0:ℝ) < (1/s)^(n+1)*n.factorial).ne t


lemma remainder :
    ∀ (T h : ℝ → ℝ) (b η : ℝ) (m : ℕ),
      
      (∀ n : ℕ,
        let s := 2 * ((n : ℝ) + 1)
        let N : (ℝ → ℝ) → ℝ := fun u =>
          s ^ 2 * (∫ x in Set.Ioi (0 : ℝ), u x * Real.exp (-s * x))
        MeasureTheory.IntegrableOn (fun x => T x * Real.exp (-s * x)) (Set.Ioi 0) ∧
        MeasureTheory.IntegrableOn (fun x => h x * Real.exp (-s * x)) (Set.Ioi 0) ∧
        N T = b + N h + η * (1 / (s - 1 / 2) + 1 / (s + 1 / 2)) - (m : ℝ) / s) →

      ∀ n : ℕ, Has (2*((n:ℝ)+1))
        (fun x => T x - h x - b*x - 4*η*(Real.exp (x/2)+Real.exp (-x/2)) + 8*η + (m:ℝ)/2*x^2) 0 := by
  intro T h b η m H n
  let s := 2*((n:ℝ)+1)
  have hs : 1 < s := by unfold s; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0 < s := by linarith
  let z := s^2 * (∫ x in Set.Ioi (0 : ℝ), h x * Real.exp (-s * x))
  have hh : Has s h z := ⟨(H n).2.1,rfl⟩
  have ht : Has s T (b+z+η*(1/(s-1/2)+1/(s+1/2)) - (m:ℝ)/s) := ⟨(H n).1,(H n).2.2⟩
  have h1 : Has s (fun x => x) 1 := by
    convert mono 1 hp using 1
    · ext; simp
    · norm_num [Nat.factorial]; field_simp
  have h2 : Has s (fun x => x^2) (2/s) := by
    convert mono 2 hp using 1
    norm_num [Nat.factorial]; field_simp
  have hc : Has s (fun _ => (1:ℝ)) s := by
    simpa [sq, mul_div_cancel_right₀ _ hp.ne'] using expShift (show 0 < s from hp)
  have he : Has s (fun x => Real.exp (x/2)+Real.exp (-x/2)) (s^2/(s-1/2)+s^2/(s+1/2)) := by
    simpa only [one_div,neg_mul,inv_mul_eq_div,neg_div,sub_neg_eq_add] using
      (expShift (show (1:ℝ)/2 < s by linarith)).plus (expShift (show -((1:ℝ)/2) < s by linarith))
  have hx := ((((ht.minus hh).minus (h1.scale b)).minus (he.scale (4*η))).plus
    (hc.scale (8*η))).plus (h2.scale (m/2))
  have ez : 4*(s^2/(s-1/2)+s^2/(s+1/2)) = 1/(s-1/2)+1/(s+1/2)+8*s := by
    have hs1 : 0 < s - 1/2 := by linarith
    field_simp (disch := linarith)
    ring
  simp only [mul_one] at hx
  convert hx using 1
  linear_combination η*ez

end Coarse

theorem Conjectures.Bsd.ClosureCoarseFull : (by
  classical
  exact
    ∀ (T h : ℝ → ℝ) (b η : ℝ) (m : ℕ),
      Continuous T → Continuous h → (∃ B : ℝ, ∀ x, |h x| ≤ B) →
      (∀ n : ℕ,
        let s := 2 * ((n : ℝ) + 1)
        let N : (ℝ → ℝ) → ℝ := fun u =>
          s ^ 2 * (∫ x in Set.Ioi (0 : ℝ), u x * Real.exp (-s * x))
        MeasureTheory.IntegrableOn (fun x => T x * Real.exp (-s * x)) (Set.Ioi 0) ∧
        MeasureTheory.IntegrableOn (fun x => h x * Real.exp (-s * x)) (Set.Ioi 0) ∧
        N T = b + N h + η * (1 / (s - 1 / 2) + 1 / (s + 1 / 2)) - (m : ℝ) / s) →
      let F : ℝ → ℝ := fun x =>
        T |x| - 4 * η * (Real.exp (x / 2) + Real.exp (-x / 2)) + (m : ℝ) * x ^ 2 / 2
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, |F x - F y| ≤ C * (1 + |x - y|)) := by
  intro T h b η m hT hh hB H F
  obtain ⟨B,hB⟩ := hB
  let f := fun x => T x - h x - b*x - 4*η*(Real.exp (x/2)+Real.exp (-x/2)) + 8*η + (m:ℝ)/2*x^2
  have he (x : ℝ) : F x = h |x| + b*|x| - 8*η := by
    have ht : f |x| = 0 := by
      apply Conjectures.Bsd.ClosureLaplaceZeroOfMoments _ _ (by unfold f; fun_prop) (abs_nonneg x)
      intro n
      have r := Coarse.remainder T h b η m H n
      exact ⟨r.1,(mul_eq_zero.mp r.2).resolve_left (by positivity)⟩
    have eq : Real.exp (|x|/2)+Real.exp (-|x|/2) = Real.exp (x/2)+Real.exp (-x/2) := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,neg_neg,add_comm]
    unfold f at ht
    rw [eq,sq_abs] at ht
    unfold F
    linarith
  have hb := (abs_nonneg _).trans (hB 0)
  refine ⟨2*B+|b|,by positivity,fun x y => ?_⟩
  rw [he,he,show h |x| + b*|x| - 8*η - (h |y| + b*|y| - 8*η) =
    (h |x| - h |y|) + b*(|x|-|y|) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hxy := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg b)
  nlinarith [abs_sub (h |x|) (h |y|),hB |x|,hB |y|,abs_nonneg b,mul_nonneg hb (abs_nonneg (x-y))]
