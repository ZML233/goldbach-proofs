import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Coverage
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.MainTerm
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualSum0
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualSum1
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualSum2
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualSum3
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualSum4
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualSum5
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualSum6
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualSum7
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualSum8
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ResidualSum9

/- The main term exceeds the upper bound for the residual sum. Pass from density to a pair of primes. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island
open Aero Screen

theorem reduction {e : Breeze.Item} (hp : e.ok) (hpay : Breeze.Charged ledger.rates e.use)
    (hs : e.price < profitTotal) : Shared.Common 1323 1000 :=
  Breeze.resolve consistent (pureAngle_ok nonnegative).1 limited all_visible
    (fun _ h => h) collected hp hpay hs

end Island
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island
open Aero Screen

theorem via_cost {s : List Breeze.Order} (hs : Breeze.complete s)
    (h : (Breeze.portfolio ledger.rates s).price < profitTotal) : Shared.Common 1323 1000 :=
  reduction (Breeze.priced_portfolio no_fifth hs)
    (Breeze.charged_portfolio (pureAngle_ok nonnegative).1 no_fifth hs) h

end Island
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island
open Aero Screen

open Breeze Bolt

theorem close_account {t : Tables} {p : Rack} (ht : tables_ok t) (hp : p.ok)
    {s : List Breeze.Order} (hs : Breeze.complete s) (hL : s.all (stocked p))
    (htotal : cert ⟨ledger.rates,library,t,p⟩ s 33446505242309) :
    Shared.Common 1323 1000 := by
  have hsafe : (Method.mk ledger.rates library t p).safe := ⟨arrangement,ht,hp⟩
  have he := portfolio_le hsafe hs hL htotal
  exact via_cost hs (he.trans_lt (by norm_num [profitTotal]))

theorem final_pair (h : Shared.Common 1323 1000) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p m q : ℕ,
      X < n ∧ n ≤ 2*X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
      n^2 + 1 = p*m ∧ Squarefree (n^2+1) ∧ n^1323 < p^1000 ∧
      q.Prime ∧ q ∣ m ∧ n < q^5 := by
  obtain ⟨X₀,h₀,hX⟩ := Shared.common_pair h
  refine ⟨X₀,h₀,fun X hx => ?_⟩
  obtain ⟨n,p,m,q,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,_⟩ := hX X hx
  exact ⟨n,p,m,q,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩

end Island
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Breeze
namespace Bolt

set_option maxRecDepth 48000 in
set_option maxHeartbeats 80000000 in
theorem invoiceTotal : cert agency allOrders 33446505242309 :=
  (cert_join (cert_join (cert_join (cert_join (cert_join (cert_join (cert_join invoice0 invoice1) (cert_join invoice2 invoice3)) (cert_join (cert_join invoice4 invoice5) (cert_join invoice6 invoice7))) (cert_join (cert_join (cert_join invoice8 invoice9) (cert_join invoice10 invoice11)) (cert_join (cert_join invoice12 invoice13) (cert_join invoice14 invoice15)))) (cert_join (cert_join (cert_join (cert_join invoice16 invoice17) (cert_join invoice18 invoice19)) (cert_join (cert_join invoice20 invoice21) (cert_join invoice22 invoice23))) (cert_join (cert_join (cert_join invoice24 invoice25) (cert_join invoice26 invoice27)) (cert_join (cert_join invoice28 invoice29) (cert_join invoice30 invoice31))))) (cert_join (cert_join (cert_join (cert_join (cert_join invoice32 invoice33) (cert_join invoice34 invoice35)) (cert_join (cert_join invoice36 invoice37) (cert_join invoice38 invoice39))) (cert_join (cert_join (cert_join invoice40 invoice41) (cert_join invoice42 invoice43)) (cert_join (cert_join invoice44 invoice45) (cert_join invoice46 invoice47)))) (cert_join (cert_join (cert_join (cert_join invoice48 invoice49) (cert_join invoice50 invoice51)) (cert_join (cert_join invoice52 invoice53) (cert_join invoice54 invoice55))) (cert_join (cert_join (cert_join invoice56 invoice57) (cert_join invoice58 invoice59)) (cert_join (cert_join invoice60 invoice61) (cert_join invoice62 (cert_join invoice63 invoice64))))))) (cert_join (cert_join (cert_join (cert_join (cert_join (cert_join invoice65 invoice66) (cert_join invoice67 invoice68)) (cert_join (cert_join invoice69 invoice70) (cert_join invoice71 invoice72))) (cert_join (cert_join (cert_join invoice73 invoice74) (cert_join invoice75 invoice76)) (cert_join (cert_join invoice77 invoice78) (cert_join invoice79 invoice80)))) (cert_join (cert_join (cert_join (cert_join invoice81 invoice82) (cert_join invoice83 invoice84)) (cert_join (cert_join invoice85 invoice86) (cert_join invoice87 invoice88))) (cert_join (cert_join (cert_join invoice89 invoice90) (cert_join invoice91 invoice92)) (cert_join (cert_join invoice93 invoice94) (cert_join invoice95 invoice96))))) (cert_join (cert_join (cert_join (cert_join (cert_join invoice97 invoice98) (cert_join invoice99 invoice100)) (cert_join (cert_join invoice101 invoice102) (cert_join invoice103 invoice104))) (cert_join (cert_join (cert_join invoice105 invoice106) (cert_join invoice107 invoice108)) (cert_join (cert_join invoice109 invoice110) (cert_join invoice111 invoice112)))) (cert_join (cert_join (cert_join (cert_join invoice113 invoice114) (cert_join invoice115 invoice116)) (cert_join (cert_join invoice117 invoice118) (cert_join invoice119 invoice120))) (cert_join (cert_join (cert_join invoice121 invoice122) (cert_join invoice123 invoice124)) (cert_join (cert_join invoice125 invoice126) (cert_join invoice127 (cert_join invoice128 invoice129))))))))

end Bolt
end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island
open Aero Screen

open Breeze Bolt

theorem simultaneous : Shared.Common 1323 1000 :=
  close_account goodPowder bank_ok complete_book present invoiceTotal

theorem confirmed :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p m q : ℕ,
      X < n ∧ n ≤ 2*X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
      n^2 + 1 = p*m ∧ Squarefree (n^2+1) ∧ n^1323 < p^1000 ∧
      q.Prime ∧ q ∣ m ∧ n < q^5 := final_pair simultaneous

end Island
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
