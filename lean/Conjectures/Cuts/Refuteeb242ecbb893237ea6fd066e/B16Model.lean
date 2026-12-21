import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Defs
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Twist
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17First
noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical
namespace V16
def weight (K j : ℕ) (l : ℝ) (z : ℂ) :=
  ((bump K j z * cut (l*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * l * z)

def locate (K : ℕ) (l : ℝ) (f : ℂ → ℂ) :=
  {z : ℂ | t K < z.re ∧ z.re < t K + len K ∧ |l * z.im| ≤ 2 ∧ f z = 0}

def diag (K j : ℕ) (l : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∑ᶠ z ∈ locate K l f, (analyticOrderNatAt f z : ℝ) * ‖weight K j l z‖^2

def off (K : ℕ) (l : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∑ j ∈ range K, (‖∑ᶠ z ∈ locate K l f, (analyticOrderNatAt f z : ℂ) *
    weight K j l z‖^2 - diag K j l f)

def val (G : ℂ → ℂ) (K : ℕ) (l : ℝ) (g : ℕ → ℝ) (x : X K) :=
  off K l (f G K g x)

def energy (G : ℂ → ℂ) (K : ℕ) (l : ℝ) (x : X K) :=
  ∑ j ∈ range K, ‖Am17.window G K l j x‖^2

def cost (K : ℕ) := len K * h K / Real.pi

def Good (G : ℂ → ℂ) (C : ℝ) (K : ℕ) (l : ℝ) :=
  (∀ x, (roots G K x l).Finite) ∧
  (∀ g, Integrable (val G K l g) (μ K)) ∧
  ∀ g, (∫ x, val G K l g x ∂μ K) - (∫ x, val G K l 0 x ∂μ K) ≤ C*cost K

def Compare (G : ℂ → ℂ) (C : ℝ) :=
  ∀ K : ℕ, 2 ≤ K → ∀ l : ℝ, 10 ≤ l - 2*h K →
    l - 2*h K < 2*h K - 4*Real.log 16 → Good G C K l

def Count (G : ℂ → ℂ) (K : ℕ) :=
  ∀ (g : ℕ → ℝ) (b : ℝ), interval K b →
    ∃ J : X K → ℝ, Integrable J (μ K) ∧ Integrable (fun x => J x ^ 2) (μ K) ∧
    (∫ x, J x^2 ∂μ K) ≤ 10^12 * (rad K)^2 ∧
    ∀ᵐ x ∂μ K, ∀ s, covers G K (xg K x g) s →
      (∑ z ∈ s with |z.re-b| ≤ 100*d K, (ordZ G K (xg K x g) z:ℝ)) ≤ J x

lemma off_eq (G : ℂ → ℂ) (K : ℕ) (l : ℝ) (x : X K) :
    off K l (F G K x) = energy G K l x - ∑ j ∈ range K, diag K j l (F G K x) := by
  unfold off
  rw [sum_sub_distrib]
  rfl

lemma off_le (G : ℂ → ℂ) (K : ℕ) (l : ℝ) (x : X K) :
    off K l (F G K x) ≤ energy G K l x := by
  rw [off_eq]
  apply sub_le_self
  refine sum_nonneg fun j _ => ?_
  unfold diag
  apply finsum_nonneg
  intro z
  exact finsum_nonneg fun _ => by positivity

lemma val_eq_draw (G : ℂ → ℂ) (K : ℕ) (l ε : ℝ) (w : Ω K) :
    val G K l (Am16Twist.drawNoise ε w.2) w.1 =
    off K l (F G K (draw K ε (Am16Twist.shift (Am16Twist.fresh K ε) w))) := by
  unfold val
  apply congrArg (off K l)
  exact (Am16Twist.F16_twist G w.1 (Am16Twist.drawNoise ε w.2)).symm.trans (Am16Twist.F16_draw G ε w)
end V16
end
