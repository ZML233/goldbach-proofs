import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Assembly
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Twist

noncomputable section
namespace L4Edge
open Finset Filter Goldbach.Dyadic2k.HighModulus

theorem high_error (hgrh : DirichletGRH) {m : ℝ} (hm : 1/3 < m) (hm' : m ≤ 0.361)
    (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ w : Ar, (∀ r ∈ WangS7.r7High k, |w r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      Ready m J k w →
      |weightedError (WangS7.r7Above (49999/100000) k) w (FIGold.apSum L (W L m))| ≤
        ε * ((2^k:ℕ):ℝ)/(Real.log (2^k:ℕ))^2 :=
  high_of_twisted hgrh (twist hgrh) hm hm' J he

end L4Edge
end
