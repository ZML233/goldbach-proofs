import Conjectures.Goldbach.DswStepRoughFourthMoment.CoprimeCertified
import Conjectures.Goldbach.DswStepRoughFourthMoment.MarkedIntegral4
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedElementary
import Conjectures.Goldbach.DswStepRoughFourthMoment.StrongAssembly

section
-- SharedFinalData
open Finset Polynomial DSWWeak DSWStrong
namespace DSWSharedEnd
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def primes (K:Type) [Field K] [Fintype K] [DecidableEq K] (d:ℕ) :=
  (Mi.M K d).filter Irreducible
def degreeMoment (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ) : ℝ :=
    (∑ x∈Seat6Conclude.sample K r j,
     (∑ P∈primes K d, ‖Score4DSW.markedRow ψ f β a H d ds P x.1 x.2.1 x.2.2‖^2)^2) /
      (Fintype.card K:ℝ)^(4*(a+H)+r+j)
def degreeBound (long : Bool) (ψ:K→ℂ) (κ:ℝ) : Prop :=
  ∀ η:ℝ,0<η→η<1→∀ δ:ℝ,0<δ→∃ N:ℕ,∀ n≥N,∀ D:Datum K κ n,
   let t:=tauN D.a D.H D.r D.j
   let q:ℝ:=Fintype.card K
   D.ds.sum=D.a→D.j<t→∀j,D.j≤j→j<t→∀r∈win D.a D.H t j,∀e≤1,∀d∈D.ds,
    (if long then D.a-D.H<d else d≤D.a-D.H) →
    ∀F:K[X]→ℂ,(∀P,‖F P‖≤1) →
      q^((1-η)*(t:ℝ))*degreeMoment ψ F D.b D.a D.H d r (j+e) D.ds ≤
       q^(δ*(n:ℝ))*(1+q^(-(2*η*κ)*(n:ℝ))*Mstar ψ κ η n)
end
end DSWSharedEnd
end
