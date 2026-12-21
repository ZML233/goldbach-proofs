import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Model
noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical
namespace V16

def Impossible : Prop := ∀ G : ℂ → ℂ, LG G → ∀ C : ℝ, 0 < C → Compare G C → False

def raw (G : ℂ → ℂ) (K : ℕ) (l : ℝ) (g : ℕ → ℝ) (x : X K) :=
  off K l (Am16Twist.F16 G K (Am16Twist.angle K x + g))

lemma raw_eq (G : ℂ → ℂ) (K : ℕ) (l : ℝ) : raw G K l = val G K l := by
  funext g x
  unfold raw
  rw [Am16Twist.F16_twist]
  rfl

def Input (G : ℂ → ℂ) (C : ℝ) (K : ℕ) (l r : ℝ) : Prop :=
  Real.log (2 * Real.pi) - 3/10 ≤ l - 2*r →
  (∀ m : ℕ, 2 ≤ m → l - 2*r ∉ Set.Icc (2*((m:ℝ)-1)*r - 2*(m:ℝ)*Real.log 16)
    (2*((m:ℝ)-1)*r + (m:ℝ)/2)) →
  (∀ a, (locate K l (Am16Twist.F16 G K a)).Finite ∧
    ∀ z ∈ locate K l (Am16Twist.F16 G K a), AnalyticAt ℂ (Am16Twist.F16 G K a) z ∧
    0 < analyticOrderNatAt (Am16Twist.F16 G K a) z) ∧
  (∀ g, Integrable (raw G K l g) (μ K)) ∧
  ∀ g, (∫ x, raw G K l g x ∂μ K) - (∫ x, raw G K l 0 x ∂μ K) ≤ C*(len K * r / Real.pi)

lemma input_good {G : ℂ → ℂ} {C : ℝ} {K : ℕ} {l : ℝ}
    (hlo : 10 ≤ l - 2*h K) (hhi : l - 2*h K < 2*h K - 4*Real.log 16)
    (ht : Input G C K l (Real.log (Am17.start K / (2 * Real.pi)) / 2)) : Good G C K l := by
  rw [Am17.startLog] at ht
  have hsmall : Real.log (2*Real.pi) - 3/10 ≤ l - 2*h K := by
    linarith only [hlo,Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi),Real.pi_lt_four]
  obtain ⟨hf,hi,hm⟩ := ht hsmall (Am17.outsideBands (by linarith only [hlo] : 0 < l - 2*h K) hhi)
  refine ⟨fun x => (hf (Am16Twist.radians x)).1, ?_⟩
  rw [← raw_eq]
  exact ⟨hi,hm⟩

set_option maxHeartbeats 1600000 in
def Statement : Prop := (open MeasureTheory in
open scoped Classical in
let IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

let th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2

let Rr (K : ℕ) : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀

∃ G : ℂ → ℂ, IsLogGamma G ∧
∃ C : ℝ, 0 < C ∧
∀ (K : ℕ) (t L : ℝ), 2 ≤ K →
let ell := 2 * Real.sqrt t
2 * Real.pi * (K:ℝ)^2 ≤ t →
t + ell < 2 * Real.pi * ((K:ℝ)+1)^2 →
let h := Real.log (t / (2 * Real.pi)) / 2
let u := L - 2*h
Real.log (2 * Real.pi) - 3/10 ≤ u →
(∀ m : ℕ, 2 ≤ m →
  u ∉ Set.Icc (2*((m:ℝ)-1)*h - 2*(m:ℝ)*Real.log 16)
    (2*((m:ℝ)-1)*h + (m:ℝ)/2)) →
let X := Fin (K+1) → ℝ
let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
let v := fun n p : ℕ => n.factorization p
let angle := fun (q : ℕ) (x : X) (n : ℕ) =>
  let P := (Finset.range (q+1)).filter Nat.Prime
  let r := n / (∏ p ∈ P, p ^ v n p)
  let b := fun j : ℕ => x (Fin.ofNat (K+1) j)
  2 * Real.pi * ((∑ p ∈ P, (v n p : ℝ) * b p) +
    if r = 1 then 0 else b r)
let F := fun (a : ℕ → ℝ) (z : ℂ) => Rr K z +
  ∑ n ∈ Finset.Icc 1 K,
    2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) /
      (Real.sqrt n : ℂ)
let roots := fun a => {z : ℂ | t < z.re ∧ z.re < t + ell ∧
  |L * z.im| ≤ 2 ∧ F a z = 0}
let cut := fun y : ℝ => if |y| ≤ 1 then (1:ℝ) else
  if |y| < 2 then Real.cos (Real.pi * (|y|-1)/2)^2 else 0
let w := fun (j : ℕ) (z : ℂ) =>
  let lam := ell / K
  let s := (z.re - (t + ((j:ℝ)+1/2)*lam)) / lam
  let b := if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0
  ((b * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)
let off := fun a =>
  ∑ j ∈ Finset.range K,
    let m := fun z => analyticOrderNatAt (F a) z
    let W := ∑ᶠ z ∈ roots a, (m z : ℂ) * w j z
    let D := ∑ᶠ z ∈ roots a, (m z : ℝ) * ‖w j z‖^2
    ‖W‖^2 - D
let n₀ := ell * h / Real.pi
let A := fun (g : ℕ → ℝ) (x : X) => off (angle K x + g)
(∀ a : ℕ → ℝ, (roots a).Finite ∧
  ∀ z ∈ roots a, AnalyticAt ℂ (F a) z ∧ 0 < analyticOrderNatAt (F a) z) ∧
(∀ g, Integrable (A g) μ) ∧
∀ g, (∫ x, A g x ∂μ) - (∫ x, A 0 x ∂μ) ≤ C*n₀)

set_option maxHeartbeats 1600000 in
theorem reduction (himp : Impossible) : ¬ Statement :=
  fun statement => Exists.elim statement fun G hG =>
    Exists.elim hG.2 fun C hC =>
      himp G hG.1 C hC.1 fun K hk l hlo hhi =>
        input_good hlo hhi (hC.2 K (Am17.start K) l hk le_rfl (Am17.timeInterval K))
end V16
end
