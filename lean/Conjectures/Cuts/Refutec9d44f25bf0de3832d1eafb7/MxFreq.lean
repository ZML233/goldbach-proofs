import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxBase
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx
def ph (t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * t) * Complex.I)
def freq (N r : ℕ) := (r:ℝ) / N
def series (s : Finset ℕ) (v : ℕ → ℝ) (t : ℝ) : ℂ := ∑ a ∈ s, (v a : ℂ) * ph (a*t)
def spec (s j : Finset ℕ) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
 ∑ p ∈ j, ‖series s v (p*t)‖ ^ 2
def full (s j : Finset ℕ) (v : ℕ → ℝ) (t : ℝ) : ℂ :=
 ∑ p ∈ j, series s v (p*t)
def u (Y A P : ℕ) := full (Ioc A (4*A)) (pr P) (x Y)
def vq (B Q : ℕ) := full (pr B) (pr Q) (fun _ => 1)
def leftE (Y A P : ℕ) := spec (Ioc A (4*A)) (pr P) (x Y)
def rightE (B Q : ℕ) := spec (pr B) (pr Q) (fun _ => 1)
def major (Y : ℕ) (t : ℝ) : Prop :=
 ∃ d : ℕ, 0 < d ∧ d ≤ Y^226 ∧ ∃ c : ℤ, |d*t - c| ≤ 1 / (Y:ℝ)^4347
def hit (Y J : ℕ) (t : ℝ) (k : ℕ) : Prop :=
 ∃ c : ℤ, |k*t - c| ≤ (Y:ℝ)^224 / J
def Hsmall (Y H J : ℕ) : Prop :=
 10^10 ≤ Y ∧ Y^1596 ≤ H ∧ H ≤ Y^1599 ∧ Y^3201 ≤ J ∧ J ≤ Y^3204 ∧ H*J = Y^4800
def sdev (F : Finset E) (r : E → V) (z : E → ℝ) :=
  ∑ i ∈ F.image r, (∑ e ∈ F.filter (fun e => r e = i), z e)^2
def parseGoal : Prop := ∀ {ι : Type} (S : Finset ι) (n : ι → ℕ) (z : ι → ℝ) (N : ℕ), (∀ i ∈ S, n i < N) →
 (∑ r ∈ range N, ‖∑ i ∈ S, (z i : ℂ) * ph (n i * freq N r)‖^2) =
 (N:ℝ) * ∑ a ∈ range N, (∑ i ∈ S.filter (fun j => n j = a), z i)^2
def xBoundGoal : Prop := ∀ {Y A B P Q : ℕ}, Scale Y A B P Q → ∀ e ∈ box A B P Q, |weight Y e| ≤ 10
end Mx
