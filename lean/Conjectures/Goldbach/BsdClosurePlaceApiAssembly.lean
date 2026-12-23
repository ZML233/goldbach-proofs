import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Goldbach.BsdClosurePlaceCompleteApprox
import Conjectures.Goldbach.BsdClosurePlaceUnramLeInvP
import Conjectures.Goldbach.BsdClosurePlaceApiDifflog
import Conjectures.Goldbach.BsdClosurePlacePadExistsSplit

/-! PlaceAPI 的组装：九个字段取自已验证的社区模块 CompleteApprox、UnramLeInvP
（其辅助引理同时给出分歧判别与 Frobenius 的存在、唯一、保范）、ApiDifflog、PadExistsSplit。 -/

namespace Conjectures.Goldbach

theorem BsdClosurePlaceApiAssembly : (by classical exact Conjectures.Bsd.SeedPlace.PlaceAPI) := by
  classical
  exact
    { approx := fun a ha b hb hb' => by
        obtain ⟨x, hx, h⟩ := BsdClosurePlaceCompleteApprox a ha b hb hb'
        exact ⟨x, hx, h⟩
      unram_iff := fun v => Conjectures.Bsd.SeedPlace.unram_iff_inertia v
      unram_norm := by
        intro K _ _ _ p h v x hx
        exact BsdClosurePlaceUnramLeInvP h v hx
      frobeniusAt_spec := fun v => Conjectures.Bsd.SeedPlace.pad_frob_spec v
      eq_frobeniusAt := by
        intro K _ _ _ p h v σ hσ
        exact Conjectures.Bsd.SeedPlace.pad_frob_unique h hσ
      frobeniusAt_norm := fun v x => DFunLike.congr_fun (Conjectures.Bsd.SeedPlace.pad_frob_spec v).av x
      diffLog_le := fun K _ _ _ p => BsdClosurePlaceApiDifflog.{0, 0}.1 K p
      rdLog_le := fun K _ _ _ s hs => BsdClosurePlaceApiDifflog.{0, 0}.2 K s hs
      exists_split := fun K _ _ n => BsdClosurePlacePadExistsSplit K n }

end Conjectures.Goldbach
