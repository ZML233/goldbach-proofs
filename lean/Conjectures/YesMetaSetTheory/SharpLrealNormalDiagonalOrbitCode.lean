import Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure.NormalUltrapowerCollapse
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalUltrapowerDiagonal
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalMeasureReal
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.OrbitRankClosure
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.OrbitCode
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.DiagonalOrbitBound
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.DiagonalOrbitCode

theorem Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let R := YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l Z
  ∀ {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U)
    (wf : WellFounded M.mem),
    let Q := YesMetaZFC.SetTheory.LargeCardinal.nu_structure_l I measure.ultra.1 Z
    let a : R.Domain := ⟨κ, YesMetaZFC.SetTheory.InnerModel.Relative.lr_ordinal_l Z hκ⟩
    ∃ B S, YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S ∧
      ∃ (i : Q.Domain → M.Domain) (f : M.Domain → Q.Domain) (e : R.Domain → R.Domain),
        YesMetaZFC.SetTheory.Pe_d (M := M) (N := Q) f ∧ Function.Injective i ∧
        (∀ q y, M.mem y (i q) ↔ ∃ r, Q.mem r q ∧ i r = y) ∧
        (∀ α, M.IsOrdinal α → ∃ q, M.mem α (i q)) ∧
        YesMetaZFC.SetTheory.Pe_d (M := R) (N := R) e ∧
        (∀ x, (e x).val = i (f x.val)) ∧ M.mem κ (e a).val ∧
        (∀ x : R.Domain, M.mem x.val B → e x = x) ∧
        (∀ x : R.Domain, x.val = S ∨ M.mem x.val S ∨ M.mem x.val κ → e x = x) ∧
        (∀ x, ∃ q,
          YesMetaZFC.SetTheory.LargeCardinal.Nu_image_d I measure.ultra.1 x q ∧
          YesMetaZFC.SetTheory.LargeCardinal.Nu_collapse_value_d Z measure.ultra q (i (f x))) ∧
        let s : Nat → R.Domain := Nat.rec a (fun _ x => e x)
        (∀ n, M.IsOrdinal (s n).val) ∧
        (∀ n, s (n + 1) = e (s n)) ∧
        (∀ n, M.mem (s n).val (s (n + 1)).val) ∧
        ∃ δ V A F G,
          YesMetaZFC.SetTheory.V_d I δ V ∧ M.IsLimitOrdinal δ ∧
          (∀ n, M.mem (s n).val δ) ∧
          (∀ c, M.mem c δ → ∃ n, M.mem c (s n).val) ∧
          YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d Z A ∧
          (∀ x, M.mem x A ↔ M.mem x V ∧ YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d Z x) ∧
          M.TransitiveSet A ∧ M.IsSetFunctionFromTo I F A A ∧
          (∀ (x : R.Domain) y,
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y F ↔
              M.mem x.val A ∧ y = (e x).val) ∧
          M.IsSetFunctionFromTo I G ω A ∧
          (∀ n b, YesMetaZFC.SetTheory.Internal.Num_d n b →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b (s n).val G) ∧
          (∀ x, M.mem x B → M.mem x A) := by
  intro M C
  dsimp only
  intro ω κ U hw wκ hκ measure wf
  obtain ⟨B, S, seed, i, f, e, diagonalElementary, collapseInjective, collapseFull, collapseCofinal,
      elementary, same, moved, realFixed, fixed, values, ord, inc, δ, V, A, F, G,
      window, contains, _⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_normal_diagonal_orbit_code_l C hw wκ hκ measure wf
  exact ⟨B, S, seed, i, f, e, diagonalElementary, collapseInjective, collapseFull, collapseCofinal,
    elementary, same, moved, realFixed, fixed, values, ord, window.next, inc, δ, V, A, F, G,
    window.rank, window.limit, window.below, window.cofinal, window.belongs, window.cut,
    window.transitive, window.restriction, window.agrees, window.graph, window.orbit, contains⟩
