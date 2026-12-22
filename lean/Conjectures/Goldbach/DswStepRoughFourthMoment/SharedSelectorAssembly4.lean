import Conjectures.Goldbach.DswStepRoughFourthMoment.SelectorTriangle4
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedAtoms3

section
-- SharedSelectorAssembly4
open Finset Polynomial DSWSharedEnd SharedRecip3
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def lawPairs (ψ:K→ℂ) : Prop := ∀ f:K[X]→ℂ, ∀ b:K→ℂ, ∀ a H r j:ℕ,∀ ds:Multiset ℕ,∀cost:ℝ,0≤cost→
  (∀g:Score5Pool.pool (K:=K) a→ℂ,(∀p,‖g p‖=5) →
   (∑o∈Seat6Conclude.sample K r j,∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p,‖pairValue ψ f b a H r ds o i l p g‖)≤
    cost*(Fintype.card K:ℝ)^(4*(a+H)+r+j)) →
  |DSWSharedReal.sample (fun x=>¬DSWSharedReal.pairwise x) ψ f b a H ds r j| ≤ (24*ds.card+1:ℕ)*cost
theorem selector_of_pairNorm (ψ:K→ℂ) (hLaw:lawPairs ψ)
 (rowF:(a:ℕ)→(K[X]→ℂ)→(Score5Pool.pool (K:=K) a→ℂ)→Fin 4→K[X]→ℂ)
 (hF:∀a f g,(∀p,‖f p‖≤1)→(∀p,‖g p‖=5)→∀k p,‖rowF a f g k p‖≤1)
 (hV:∀(f:K[X]→ℂ)(b:K→ℂ)(a H r j:ℕ)(ds:Multiset ℕ), ds.sum=a →
  ∀o∈Seat6Conclude.sample K r j,∀i l:Fin 4,∀p:Score5Pool.pool (K:=K) a,∀g:Score5Pool.pool (K:=K) a→ℂ,
   ‖pairValue ψ f b a H r ds o i l p g‖ = (5:ℝ)^(4*ds.card)*pairNorm ψ b a H p.val.natDegree r ds (rowF a f g) i l p.val o) :
  DSWSharedEnd.selector ψ :=by
  intro f b a H r j ds hd hf Z hZ hM
  let cost:ℝ:=6*5^(4*ds.card)*(max 1 ds.card:ℕ)*Z
  have hc:0≤cost:=by dsimp [cost];positivity
  refine (hLaw f b a H r j ds cost hc ?_).trans_eq (cost_shift ds.card Z)
  intro g hg
  exact pairNorm_cost ψ b a H r j ds (fun o i l p=>pairValue ψ f b a H r ds o i l p g)
    (rowF a f g) (hF a f g hf hg) Z hZ hM (fun o ho i l _ p=>(hV f b a H r j ds hd o ho i l p g).le)
end Score4DSW
end
end
