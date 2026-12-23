import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear

/-! Linear operations on the symmetric discrepancy for community marks. -/
open scoped Classical Polynomial
noncomputable section
namespace FruitG1.Cartier
variable {F : Type} [Field F] [Fintype F]

def mix (a b : ℝ) (f g : Multiset ℕ → ℝ) : Multiset ℕ → ℝ :=
  fun x => a*f x+b*g x

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
omit [Fintype F] in
theorem vanish_congr {H G : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (he : ∀ κ n s h,H κ n s h=G κ n s h) (h : Hat.Vanish G) : Hat.Vanish H := by
  rwa [show H=G from funext fun κ => funext fun n => funext fun s => funext (he κ n s)]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem D_symm (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (f g : Multiset ℕ → ℝ) :
    Hat.D κ n s h f g = Hat.D κ n s h g f := by
  unfold Hat.D
  rw [add_comm]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem model_mix (κ : ℝ) (n : ℕ) (a b : ℝ) (f g : Multiset ℕ → ℝ) :
    Hat.model κ n (mix a b f g)=a*Hat.model κ n f+b*Hat.model κ n g := by
  unfold Hat.model mix
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem emp_mix_left (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (a b : ℝ)
    (f g t : Multiset ℕ → ℝ) :
    Hat.emp κ n s h (mix a b f g) t = a*Hat.emp κ n s h f t + b*Hat.emp κ n s h g t := by
  dsimp only [Hat.emp,mix]
  rw [mul_left_comm a,mul_left_comm b,←mul_add]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split <;> ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem emp_mix_right (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (a b : ℝ)
    (f g t : Multiset ℕ → ℝ) :
    Hat.emp κ n s h t (mix a b f g) = a*Hat.emp κ n s h t f + b*Hat.emp κ n s h t g := by
  dsimp only [Hat.emp,mix]
  rw [mul_left_comm a,mul_left_comm b,←mul_add]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split <;> ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem D_mix_left (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (a b : ℝ)
    (f g t : Multiset ℕ → ℝ) :
    Hat.D κ n s h (mix a b f g) t = a*Hat.D κ n s h f t + b*Hat.D κ n s h g t := by
  simp only [Hat.D,Hat.dir,model_mix,emp_mix_left,emp_mix_right]
  ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem D_add_left (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (f g t : Multiset ℕ → ℝ) :
    Hat.D κ n s h (fun m => f m+g m) t = Hat.D κ n s h f t+Hat.D κ n s h g t := by
  rw [show (fun m => f m+g m) = mix 1 1 f g by funext m; simp [mix],
    D_mix_left,one_mul,one_mul]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem D_add_right (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (f g t : Multiset ℕ → ℝ) :
    Hat.D κ n s h t (fun m => f m+g m) = Hat.D κ n s h t f+Hat.D κ n s h t g := by
  rw [D_symm,D_add_left,D_symm κ n s h f,D_symm κ n s h g]

end FruitG1.Cartier
end
