import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part30

/- TrialTerms -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Dial

variable {L M A₁ A₂ B₁ B₂ : Block} {j d : ℕ}


open Coin

def trial (L : Block) := road (arm Gleam.Probe.V (Gleam.Probe.near 1)) L
def massTrial (L : Block) := Jet.dot (speed L)*trial L
def rho (i : ℕ) := U^i * (1-U^i)⁻¹
def samples (L : Block) : FieldU⟦X⟧ :=
  (L.map (fun i => 1+C (-rho i)*X)).prod

lemma samples_add (L M : Block) : samples (L+M) = samples L * samples M :=
  by simp only [samples,Multiset.map_add,Multiset.prod_add]

lemma samples_rate (L : Block) : Spin.Rate (samples L) 1 (-speed L) := by
  induction L using Multiset.induction_on with
  | empty => simpa [speed,samples] using (Spin.Rate.one (K:=FieldU))
  | cons j L ih =>
    simpa only [samples,Multiset.map_cons,Multiset.prod_cons,one_mul,speed,Multiset.sum_cons,
      neg_add,rho] using (Spin.Rate.linear (-rho j)).times ih

lemma trial_fraction {F : Type} [Field F] (x z : F) (h : 1-x ≠ 0) :
    1 + -(x*(1-x)⁻¹)*z = (1-(1+z)*x)/(1-x) := by
  apply (eq_div_iff h).mpr
  rw [add_mul,one_mul,mul_right_comm (-(x*(1-x)⁻¹)) z (1-x),
    neg_mul,mul_assoc x,inv_mul_cancel₀ h,mul_one]
  ring

end Dial


end Atlas
end LeafSplit
end
