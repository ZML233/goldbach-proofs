import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredCode
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalUltrapowerDiagonal
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredShortCodeNormalOrbitImage.NormalOrbitImage
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredShortCodeNormalOrbitImage.WindowParameterBit
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredShortCodeNormalOrbitImage.NormalOrbitImageTruth

theorem Conjectures.YesMetaSetTheory.SharpLrealMeasuredShortCodeNormalOrbitImage :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  ∀ {ω B S D : M.Domain}
    (seed : YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S)
    (W : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredWindow_m Z ω B S B)
    (blueprint : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredBlueprint_d Z W D)
    {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) {p V o x : M.Domain}
    (measured : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredRealCode_d Z seed W D r rb p V o x)
    (above : M.mem ω W.height) (d : M.Domain → M.Domain)
    (values : ∀ a, YesMetaZFC.SetTheory.LargeCardinal.Nu_diagonal_value_d Z W.measure.ultra a (d a))
    {n : Nat} (φ : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula (n + m)) (closed : φ.FreeClosed),
    let iterAt (t : Nat) (a : M.Domain) := Nat.rec a (fun _ y => d y) t
    let bit (v : M.Domain) := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v o x
    ∃ v, M.mem v ω ∧
      (∀ (t : Nat) (idx : Fin n → Nat), (∀ i, idx i < t) → (∀ i j, i < j → idx i < idx j) →
        let a (i : Fin n) := iterAt (idx i) W.height
        let X := iterAt t W.target
        ∃ (bX : M.mem B X) (aX : ∀ i, M.mem (a i) X) (rX : ∀ i, M.mem (r i) X),
          (∀ i, M.mem (a i) (iterAt t W.indiscernibles)) ∧
          (∀ i j, i < j → M.mem (a i) (a j)) ∧
          let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l X ⟨⟨B, bX⟩⟩
          bit v ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l (A := N)
            (fun y : N.Domain => M.mem y.val B)
            ⟨Fin.addCases (fun i => ⟨a i, aX i⟩) (fun i => ⟨r i, rX i⟩), fun _ => ⟨B, bX⟩⟩ φ) ∧
      ∀ {δ A k E L : M.Domain}
        (stage : YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredStage_d Z W δ A k E L)
        (idx : Fin n → M.Domain), (∀ i, M.mem (idx i) δ) →
        (∀ i j, i < j → M.mem (idx i) (idx j)) →
        ∃ (a s : Fin n → M.Domain) (edges : ∀ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (s i) (a i) k),
          (∀ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (idx i) (a i) E ∧
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (idx i) (a i) W.enumeration) ∧
          (∀ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (s i) (a i) W.inverse) ∧
          (∀ i t, iterAt t (a i) = a i) ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x k ∧
          ∃ (bA : M.mem B A) (sA : ∀ i, M.mem (s i) A) (rA : ∀ i, M.mem (r i) A),
            let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l A ⟨⟨B, bA⟩⟩
            bit v ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l (A := N)
              (fun y : N.Domain => M.mem y.val B)
              ⟨Fin.addCases (fun i => ⟨s i, sA i⟩) (fun i => ⟨r i, rA i⟩), fun _ => ⟨B, bA⟩⟩ φ := by
  intro M C
  dsimp only
  intro ω B S D seed W blueprint m r rb p V o x measured above d values n φ closed
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let orbit := W.normal_orbit_image_l C seed above d values
  obtain ⟨v, hv, atImage, atShort⟩ :=
    measured.normal_orbit_image_read_l C blueprint above d values φ closed
  refine ⟨v, hv, ?_, ?_⟩
  · intro t idx inside inc
    let a (i : Fin n) :=
      YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_diagonal_iter_l d (idx i) W.height
    have aH (i : Fin n) := orbit.orbit (idx i) t (inside i)
    have aX (i : Fin n) := orbit.subset t (a i) (aH i)
    have bX := orbit.containsName t
    have rX (i : Fin m) := orbit.transitive t B bX (r i) (rb i)
    exact ⟨bX, aX, rX, aH, fun i j ij => orbit.increasing (idx i) (idx j) (inc i j ij),
      atImage t idx inside inc⟩
  · intro δ A k E L stage idx inside inc
    obtain ⟨a, s, edges, enumeration, original, fixed, codeFixed, readBit⟩ := atShort stage idx inside inc
    let layer := stage.stage.layer_l Z
    have bA := layer.graph.input_mem_of_pairMember (layer.seed_members B seed.2.2.1)
    have sA (i : Fin n) := layer.graph.input_mem_of_pairMember (edges i)
    have rA (i : Fin m) := layer.source_transitive B bA (r i) (rb i)
    exact ⟨a, s, edges, enumeration, original, fixed, codeFixed, bA, sA, rA, readBit⟩
