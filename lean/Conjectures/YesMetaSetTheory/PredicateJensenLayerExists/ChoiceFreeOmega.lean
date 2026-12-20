import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Closure

/-! # KPi 中内部自然数的存在性与唯一性

用模型中已知的对象解释闭无穷公理的自由变量环境，再对归纳集作有界分离。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}}

namespace KP

theorem exists_inductive_choice_free_l (K : M.Models KP) : ∃ I, M.IsInductive I := by
  obtain ⟨anchor⟩ := M.nonempty
  let free : FreeVarId → M.Domain := fun _ => anchor
  exact (Axioms.satisfies_infinity_iff free).mp (K.2 Axioms.infinity Axiom.infinity free)

end KP

namespace KPi

theorem exists_omega_choice_free_l (K : M.Models KPi) :
    ∃ ω, M.IsOmega ω ∧ ∀ n, M.mem n ω ↔ KP.N0_d n := by
  let hKP := (models_iff_l.mp K).1
  obtain ⟨I, hI⟩ := KP.exists_inductive_choice_free_l hKP
  obtainₛ ω, separated := ⟪n ∈ I | KP.N0_d(n)⟫ via₀ hKP
  have members n : M.mem n ω ↔ KP.N0_d n := by
    rw [separated n]
    exact ⟨And.right, fun hn => ⟨n0_in_inductive_l K hI hn, hn⟩⟩
  refine ⟨ω, ⟨⟨?_, ?_⟩, fun J hJ n hn => n0_in_inductive_l K hJ ((members n).mp hn)⟩, members⟩
  · obtain ⟨e, he, _⟩ := hI.1
    exact ⟨e, he, (members e).mpr (KP.n0_empty_l he)⟩
  · intro n hn
    have finite := (members n).mp hn
    obtain ⟨s, hs, _⟩ := hI.2 n (n0_in_inductive_l K hI finite)
    exact ⟨s, hs, (members s).mpr (KP.n0_succ_l hKP.1 finite hs)⟩

end KPi

namespace InnerModel

theorem omega0_exists_choice_free_l (K : M.Models KPi) : ∃ ω : M.Domain, Omega0_d ω := by
  obtain ⟨ω, hω, members⟩ := KPi.exists_omega_choice_free_l K
  exact ⟨ω, hω.1, fun n hn => (members n).mp hn⟩

theorem omega0_unique_choice_free_l (K : M.Models KPi) {ω ν : M.Domain}
    (hω : Omega0_d ω) (hν : Omega0_d ν) : ω = ν :=
  (KPi.models_iff_l.mp K).1.1.eq_of_same_members ω ν fun n =>
    ⟨fun hn => KPi.n0_in_inductive_l K hν.1 (hω.2 n hn),
      fun hn => KPi.n0_in_inductive_l K hω.1 (hν.2 n hn)⟩

end InnerModel
end YesMetaZFC.SetTheory
