import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Bound
import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Weighted
open Finset
open scoped Classical
namespace Rhe
noncomputable section

theorem result (an : ∀ ε : ℝ, 0 < ε → ∃ C, 0 < C ∧ Estimate ε C) :
  (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q n L X M Y : ℕ) (f h : ℕ → ℝ), 1 < q →
    let g := Nat.gcd n q
    let Q := q / g
    let V := fun (a b : ℕ) (u : ℕ → ℝ) =>
      |u (a+b)| + ∑ i ∈ Finset.Ico (a+1) (a+b), |u (i+1) - u i|
    |∑ x ∈ Finset.Ioc L (L+X), ∑ y ∈ Finset.Ioc M (M+Y),
      f x * h y * ((if (x*y) % q = n % q then (1:ℝ) else 0) -
      (if Nat.gcd (x*y) q = g then (1:ℝ) else 0) / (Q.totient:ℝ))| ≤
    C * (g.divisors.card:ℝ)^2 * (Q:ℝ)^((1/2:ℝ)+ε) * V L X f * V M Y h) := by
  intro ε he
  obtain ⟨C,hc,est⟩ := an ε he
  refine ⟨4*C, by positivity, ?_⟩
  intro q n L X M Y f h hq
  let g := n.gcd q
  let Q := q/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_right n (by omega)
  have gd : g ∣ q := Nat.gcd_dvd_right n q
  have qp : 0 < Q := Nat.div_pos (Nat.le_of_dvd (by omega) gd) gp
  have cop : (n/g).Coprime Q := Nat.coprime_div_gcd_div_gcd gp
  have bd := twice L (L+X) M (M+Y) f h (fun x y => big g Q (n/g) (x*y))
    (4*C*(g.divisors.card:ℝ)^2*(Q:ℝ)^((1/2:ℝ)+ε)) (by positivity)
    (fun t r => rectBound hc est g Q (n/g) gp qp cop L t M r)
  have eq1 : g*Q = q := Nat.mul_div_cancel' gd
  have eq2 : g*(n/g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  simp only [big,eq1,eq2] at bd
  exact bd

end
end Rhe
