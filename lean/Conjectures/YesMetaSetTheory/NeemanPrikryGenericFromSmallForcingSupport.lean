import Conjectures.YesMetaSetTheory.NeemanPrikryBranchGenericOfTail.PrikryBranchFilter
import Conjectures.YesMetaSetTheory.NeemanPrikryRankedControlHitsDenseStem.PrikrySupportGround
import Conjectures.YesMetaSetTheory.NeemanPrikryGenericFromSmallForcingSupport.PrikrySupportChain
import Conjectures.YesMetaSetTheory.NeemanPrikryGenericFromSmallForcingSupport.PrikryGameDenseStem
import Conjectures.YesMetaSetTheory.NeemanPrikryGenericFromSmallForcingSupport.PrikryGenericSmallForcing

theorem Conjectures.YesMetaSetTheory.NeemanPrikryGenericFromSmallForcingSupport :
  ∀ {K : YesMetaZFC.SetTheory.Structure} (C : K.Models YesMetaZFC.SetTheory.ZFC)
    {A R z : K.Domain} {H : K.Domain → Prop}
    (small : YesMetaZFC.Model.Forcing.Internal.Cond_order_d K A R z)
    (generic : YesMetaZFC.Model.Forcing.Internal.Generic_d K A R z H),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let M := YesMetaZFC.Model.Forcing.Internal.extension_l K Z A R z H
  let ZE := YesMetaZFC.Model.Forcing.Internal.preserves_zf_l small Z generic
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP ZE)
  let Ground := YesMetaZFC.Model.Forcing.Internal.Gval_d K A R z H
  ∀ {cut : K.Domain} (transitive : K.TransitiveSet cut)
    (lowA : K.mem A cut) (lowR : K.mem R cut) (lowZero : K.mem z cut)
    (wf : WellFounded K.mem)
    (L : Nat → YesMetaZFC.SetTheory.Structure) (ZL : ∀ n, (L n).Models YesMetaZFC.SetTheory.ZF)
    (j : (n : Nat) → (L n).Domain → K.Domain) (elementary : ∀ n, YesMetaZFC.SetTheory.Pe_d (j n))
    (support : Nat → K.Domain → Prop)
    (supportRead : ∀ n a, (∃ b, j n b = a) ↔ support n a)
    (supportStart : Nat)
    (lowSupported : ∀ n, supportStart ≤ n → ∀ a, K.mem a cut → support n a)
    (monotone : ∀ m n, m ≤ n → ∀ a, support m a → support n a)
    (cover : ∀ a, ∃ n, support n a)
    {ω X S T B U P Q : M.Domain} {path : M.Domain → Prop}
    (hw : M.IsOmega ω) (space : YesMetaZFC.SetTheory.Fseq_space_d I ω X S)
    (pair : YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d I ω S T B U)
    (branch : YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d S T path)
    (order : YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P Q P)
    (members : ∀ p, M.mem p P ↔ ∃ c E, YesMetaZFC.SetTheory.KPair_d M p c E ∧
      YesMetaZFC.SetTheory.LargeCardinal.PrikryCondition_d I ω S T U c E)
    (below : ∀ p q, YesMetaZFC.Model.Forcing.Internal.Entry_d M p q Q ↔
      M.mem p P ∧ M.mem q P ∧ YesMetaZFC.SetTheory.LargeCardinal.PrikryLe_d p q)
    (prefixAt value : Nat → M.Domain)
    (pathRead : ∀ s, path s ↔ ∃ n, prefixAt n = s)
    (step : ∀ n, YesMetaZFC.SetTheory.Fseq_end_d I ω (prefixAt (n + 1)) (prefixAt n) (value n))
    (first : Nat)
    (oldPrefix : ∀ n, first ≤ n → ∃ a, support n a ∧ Ground a (prefixAt n))
    (oldMeasure : ∀ s, M.mem s T → ∃ a V, Ground a V ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s V U)
    (complete : ∀ s Y V, M.mem s T → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s V U →
      YesMetaZFC.SetTheory.LargeCardinal.PrikrySucc_d I ω T s Y →
      YesMetaZFC.SetTheory.LargeCardinal.PrikryMeasureComplete_d Y V)
    (hit : ∀ n a V W Y, first ≤ n → Ground a V →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (prefixAt n) V U →
      K.mem W a → support n W → Ground W Y → M.mem (value n) Y),
  YesMetaZFC.Model.Forcing.Internal.Generic_d M P Q P
    (YesMetaZFC.SetTheory.LargeCardinal.PrikryBranchFilter_d P path) := by
  intro K C A R z H small generic
  exact @YesMetaZFC.SetTheory.LargeCardinal.prikry_branch_generic_in_supported_extension_l K C A R z H small generic
