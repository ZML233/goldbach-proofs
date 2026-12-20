import Conjectures.Erdos.P334.Weights
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs

noncomputable section
open Finset
open scoped Classical
namespace PD334

def arcsum (N M B : ℕ) (A : Finset ℕ) (α β c : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc B (2*B), α m * β n *
    ∑ a ∈ A.filter (fun a => a ∣ N - m*n), c ((N-m*n)/a)

end PD334
