import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredRealStages
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.SeedBlueprintCode
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalUltrapowerDiagonal
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedNormalOrbitCode.NamedSeedClassBitImage
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedNormalOrbitCode.NamedSeedNormalCodeReadback

theorem Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedNormalOrbitCode :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (hZFC : M.Models YesMetaZFC.SetTheory.ZFC)
  {ω B S u₀ D Vκ : M.Domain},
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l hZFC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let L := YesMetaZFC.SetTheory.InnerModel.Relative.la_model_l S (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let Formula := YesMetaZFC.SetTheory.Definitional.Project.Formula 1
  let env {n m : Nat} (a : Fin n → L.Domain) (r : Fin m → L.Domain) (base : L.Domain) :
      YesMetaZFC.SetTheory.Env L (n + m + 1) :=
    ⟨Fin.lastCases base (Fin.addCases a r), fun _ => base⟩
  let truth {n : Nat} (ρ : YesMetaZFC.SetTheory.Env L n) (φ : Formula n) :=
    YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ
  ∀ {window : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredWindow_m Z ω B S u₀}
    (blue : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredBlueprint_d Z window D)
    (hw : M.IsOmega ω) (above : M.mem ω window.height) (ts : M.TransitiveSet S)
    (rank : YesMetaZFC.SetTheory.V_d I window.height Vκ)
    (sRank : M.mem S Vκ) (namesRank : M.MemberSubset B Vκ) (point : M.mem u₀ B)
    (reflect : YesMetaZFC.SetTheory.Pe_d (N := L) (window.toClass_m Z))
    (j : L.Domain → L.Domain)
    (diagonal : ∀ x : L.Domain, YesMetaZFC.SetTheory.LargeCardinal.Nu_diagonal_value_d
      Z window.measure.ultra x.val (j x).val),
    let X := YesMetaZFC.SetTheory.InnerModel.rt_model_l window.target window.fullChart.layer.target_nonempty
    let inX : M.MemberSubset B window.target :=
      fun x hx => window.fullTerms.subset x ((window.seedUnion x).mpr (Or.inl hx))
    ∃ s : Nat → L.Domain, YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) j ∧
      (s 0).val = window.height ∧
      (∀ k, s (k + 1) = j (s k)) ∧ (∀ k, M.IsOrdinal (s k).val) ∧
      (∀ k l, k < l → M.mem (s k).val (s l).val) ∧
      (∀ x : L.Domain, x.val = S ∨ M.mem x.val S ∨ M.mem x.val window.height → j x = x) ∧
      ∀ {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B),
        let names (i : Fin m) : L.Domain := window.toClass_m Z (⟨r i, inX _ (rb i)⟩ : X.Domain)
        let base : L.Domain := window.toClass_m Z (⟨u₀, window.fullTerms.point⟩ : X.Domain)
        ∃ p V, YesMetaZFC.SetTheory.Internal.Wt_seq_d I r p ∧
          YesMetaZFC.SetTheory.InnerModel.Sharp_seed_code_d I ω D p V ∧
          ∀ {n : Nat} (φ : Formula (n + m + 1)), φ.FreeClosed →
            ∃ b, M.mem b ω ∧
              (∀ a : Fin n → L.Domain, (∀ i, M.mem (a i).val window.indiscernibles) →
                (∀ i k, i < k → M.mem (a i).val (a k).val) →
                (M.mem b V ↔ truth (env a names base) φ)) ∧
              ∀ t : Fin n → Nat, (∀ i k, i < k → t i < t k) →
                (M.mem b V ↔ truth (env (s ∘ t) names base) φ) := by
  intro M hZFC ω B S u₀ D Vκ
  dsimp only
  intro window blue hw above ts rank sRank namesRank point reflect j diagonal
  exact YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredBlueprint_d.normal_class_orbit_code_l
    hZFC blue hw above ts rank sRank namesRank point reflect j diagonal
