import Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor.CertificationAssembly
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.PredicateHeightCardinal
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPredicatePullback

theorem Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω κ lam α η A E ECert H D V T a b E₀ E₁ C c R d S p q e : M.Domain},
  YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_collapse_cert_d Z ω κ lam α A ECert H →
  M.mem α lam →
  M.IsOrdinal η →
  (∀ (δ : M.Domain),
  M.mem α δ →
  M.mem δ η →
  YesMetaZFC.SetTheory.Structure.CardinalLessOrEqual
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) δ α) →
  M.IsOrdinal a →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d E a A →
  M.IsOrdinal b →
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d E₀ b V →
  YesMetaZFC.SetTheory.InnerModel.Ra_height_d η V →
  (∀ (p : M.Domain),
  M.mem p E₀ → ∃ i x y, M.IsOrdinal i ∧ YesMetaZFC.SetTheory.InnerModel.Rd_triple_d p i x y) →
  (∀ (p : M.Domain),
  M.mem p E₁ → ∃ i x y, M.IsOrdinal i ∧ YesMetaZFC.SetTheory.InnerModel.Rd_triple_d p i x y) →
  (∀ (i x y t : M.Domain),
  M.mem i lam →
  YesMetaZFC.SetTheory.InnerModel.Rd_triple_d t i x y → (M.mem t E₀ ↔ M.mem t E₁)) →
  M.TransitiveSet T →
  YesMetaZFC.SetTheory.InnerModel.Ra_cut_d E₀ T C →
  ∀
  (src :
  YesMetaZFC.SetTheory.Internal.Spred_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c A
  E R)
  (full :
  YesMetaZFC.SetTheory.Internal.Spred_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d T
  C S),
  YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c R
  d S q src.left full.left →
  YesMetaZFC.SetTheory.Structure.IsSetInjectionFromTo
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) p
  A V →
  YesMetaZFC.SetTheory.Structure.IsSetInjectionFromTo
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  e V T →
  (∀ {x u v : M.Domain},
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u p →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x v q →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u v e) →
  (∀ {x u y v : M.Domain},
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y e →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u v e →
  (M.mem x u ↔ M.mem y v)) →
  (∀ (x y : M.Domain),
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y e →
  (M.mem x E₀ ↔ M.mem y E₀)) →
  (∀ {n : Nat} {φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n},
  φ.IsDelta0 →
  YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed φ →
  ∀ (ρ σ : YesMetaZFC.SetTheory.Env M n),
  (∀ (i : Fin n),
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (ρ.bound i)
  (σ.bound i) p) →
  (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ
  φ ↔
  YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies σ
  φ)) →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ α p →
  (∀ (x : M.Domain),
  M.mem x κ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x p) →
  (∀ (x : M.Domain), M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ) →
  YesMetaZFC.SetTheory.Structure.IsRestrictionOf
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  H p D →
  ∃ P B c' S',
  ∃ dst : YesMetaZFC.SetTheory.Internal.Spred_d
    (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c' V B S',
  YesMetaZFC.SetTheory.InnerModel.Ja_value_d E₁ b V ∧
  (∀ (p : M.Domain),
  M.mem p P ↔
  M.mem p E₁ ∧
  ∃ i,
  M.mem i η ∧
  ∃ x y,
  YesMetaZFC.SetTheory.InnerModel.Rd_triple_d p i
  x y) ∧
  (∀ t, M.mem t B ↔ M.mem t V ∧ M.mem t P) ∧
  YesMetaZFC.SetTheory.InnerModel.Spred_s0map_d
  (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
  (YesMetaZFC.SetTheory.ZF.modelsKP Z))
  c R c' S' p src.left dst.left ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ α p ∧
  (∀ (x : M.Domain),
  M.mem x κ →
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x
  p) ∧
  (∀ (x y : M.Domain),
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y
  H ↔
  M.mem x A ∧
  M.MemberSubset x κ ∧
  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d
  x y p) ∧
  YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_collapse_cert_d
  Z ω κ lam α A ECert H := by
  intro M Z ω κ lam α η A E ECert H D V T a b E₀ E₁ C c R d S p q e
  intro cert cut oη below oa levA ob levV height indexed₀ indexed₁ agree trT fullTrace
  intro src full qMap inj factor commute eMem eMark delta critical fixed dom restrict
  obtain ⟨P, B, c', S', dst, levW, passive, trace, rest⟩ :=
    @YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_certified_short_map_to_core_prefix_l M Z ω κ lam α η A E ECert H D V T a b E₀ E₁ C c R d S p q e
      cert cut oη below oa levA ob levV height indexed₀ indexed₁ agree trT fullTrace
      src full qMap inj factor commute eMem eMark delta critical fixed dom restrict
  have read := (YesMetaZFC.SetTheory.InnerModel.ra_cut_iff_l (M := M) (A := P) (x := V) (y := B)).mp trace
  exact ⟨P, B, c', S', dst, levW, passive, read, rest⟩
