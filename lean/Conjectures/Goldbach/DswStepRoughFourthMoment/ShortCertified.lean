import Conjectures.Goldbach.DswStepRoughFourthMoment.ShortDegreeBudget
import Conjectures.Goldbach.DswStepRoughFourthMoment.ShortMoment4

section
-- ShortCertified
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWSharedEnd
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem short_degree (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1) (κ:ℝ) (hκ:0<κ) :
    degreeBound false ψ κ := by
  apply short_degree_from_mark_reindex ψ hadd hnorm hne κ hκ
  intro F b a H d r j ds P hP hd hH hshort hf
  obtain ⟨hmon,hi⟩:=Finset.mem_filter.mp hP
  obtain ⟨hm,hpd⟩:=Mi.miff.mp hmon
  exact Score4DSW.short_P_moment ψ F b a H d r j ds P hf hm hi hpd hd hH hshort
end DSWSharedEnd
end
end
