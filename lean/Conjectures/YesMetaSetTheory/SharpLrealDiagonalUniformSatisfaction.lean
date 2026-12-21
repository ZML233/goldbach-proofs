import Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure.NormalUltrapowerCollapse
import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.FullRankReflection
import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.CanonicalCriticalReal
import Conjectures.YesMetaSetTheory.SharpLrealDiagonalUniformSatisfaction.DiagonalFullReflection
import Conjectures.YesMetaSetTheory.SharpLrealDiagonalUniformSatisfaction.DiagonalUniformCode

theorem Conjectures.YesMetaSetTheory.SharpLrealDiagonalUniformSatisfaction :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let R := YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l Z
  let Query := YesMetaZFC.SetTheory.InnerModel.HodCriticalQuery
  ∀ {ω κ U : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U)
    (wf : WellFounded M.mem) (bounded : YesMetaZFC.SetTheory.InnerModel.HodCountableOrdBound_d M),
    let Q := YesMetaZFC.SetTheory.LargeCardinal.nu_structure_l I measure.ultra.1 Z
    let a : R.Domain := ⟨κ, YesMetaZFC.SetTheory.InnerModel.Relative.lr_ordinal_l Z hκ⟩
    ∃ B S, YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S ∧
      ∃ (i : Q.Domain → M.Domain) (f : M.Domain → Q.Domain) (e : R.Domain → R.Domain),
        YesMetaZFC.SetTheory.Pe_d (M := M) (N := Q) f ∧ Function.Injective i ∧
        (∀ q x, M.mem x (i q) ↔ ∃ p, Q.mem p q ∧ i p = x) ∧
        (∀ α, M.IsOrdinal α → ∃ q, M.mem α (i q)) ∧
        YesMetaZFC.SetTheory.Pe_d (M := R) (N := R) e ∧
        (∀ x, (e x).val = i (f x.val)) ∧ M.mem κ (e a).val ∧
        (∀ x : R.Domain, M.mem x.val B → e x = x) ∧
        (∀ x : R.Domain, x.val = S ∨ M.mem x.val S ∨ M.mem x.val κ → e x = x) ∧
        (∀ x, ∃ q,
          YesMetaZFC.SetTheory.LargeCardinal.Nu_image_d I measure.ultra.1 x q ∧
          YesMetaZFC.SetTheory.LargeCardinal.Nu_collapse_value_d Z measure.ultra q (i (f x))) ∧
        let s : Nat → R.Domain := Nat.rec a (fun _ x => e x)
        ∃ δ V A F G,
          YesMetaZFC.SetTheory.V_d I δ V ∧ M.IsLimitOrdinal δ ∧
          (∀ n, M.IsOrdinal (s n).val) ∧
          (∀ n, M.mem (s n).val (s (n + 1)).val) ∧
          (∀ n, M.mem (s n).val δ) ∧ (∀ α, M.mem α δ → ∃ n, M.mem α (s n).val) ∧
          (∀ x, M.mem x A ↔
            M.mem x V ∧ YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d Z x) ∧
          M.TransitiveSet A ∧ M.IsSetFunctionFromTo I F A A ∧
          (∀ (x : R.Domain) y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y F ↔
            M.mem x.val A ∧ y = (e x).val) ∧
          M.IsSetFunctionFromTo I G ω A ∧
          ∃ η W Y E,
            YesMetaZFC.SetTheory.V_d I η W ∧ M.IsLimitOrdinal η ∧ M.mem δ η ∧
            YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d Z Y ∧ M.TransitiveSet Y ∧
            M.MemberSubset A Y ∧ M.IsSetFunctionFromTo I E Y Y ∧
            (∀ (x : R.Domain) y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y E ↔
              M.mem x.val Y ∧ y = (e x).val) ∧
            M.IsRestrictionOf I F E A ∧ M.IsSetFunctionFromTo I G ω Y ∧
            (∀ n b, YesMetaZFC.SetTheory.Internal.Num_d n b →
              YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b (s n).val G) ∧
            ∃ (ne : Nonempty {x : M.Domain // M.mem x Y})
              (cut : ∀ x, M.mem x Y ↔
                M.mem x W ∧ YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d Z x) (c T : M.Domain),
              let L := YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne
              YesMetaZFC.SetTheory.Pe_d (M := L) (N := R)
                (fun x => ⟨x.val, ((cut x.val).mp x.property).2⟩) ∧
              YesMetaZFC.SetTheory.Internal.Smem_d I c Y T ∧
              ∀ (r : List R.Domain), (∀ x, x ∈ r → M.mem x.val B) →
                let sequence (k : Nat) : Nat → R.Domain :=
                  r.foldr (fun x tail n => Nat.casesOn n x tail) (fun n => s (n + k))
                ∃ H D, M.IsSetFunctionFromTo I H ω Y ∧
                  (∀ n b, YesMetaZFC.SetTheory.Internal.Num_d n b →
                    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b (sequence 0 n).val H) ∧
                  M.MemberSubset D ω ∧
                  (∀ q : Query, ∃ b, M.mem b ω ∧
                    YesMetaZFC.SetTheory.InnerModel.HodCriticalNativeCode_d Z ω q b) ∧
                  (∀ (q : Query) b, YesMetaZFC.SetTheory.InnerModel.HodCriticalNativeCode_d Z ω q b →
                    ∀ k, M.mem b D ↔ q.truth (H := R) (sequence k) 0) ∧
                  (∀ b, M.mem b D ↔ ∃ q : Query,
                    YesMetaZFC.SetTheory.InnerModel.HodCriticalDecodedCode_d Z ω q b ∧
                      q.truth (H := R) (sequence 0) 0) ∧
                  ∀ b, M.mem b D ↔ M.mem b ω ∧ YesMetaZFC.SetTheory.Internal.Sc_sat_d I ω c b H := by
  intro M C
  dsimp only
  intro ω κ U hw wκ hκ measure wf bounded
  obtain ⟨B, S, seed, i, f, e, diagonalElementary, collapseInjective, collapseFull, collapseCofinal,
    elementary, same, moved, realFixed, fixed, values, δ, V, A, F, G, original,
    η, W, Y, E, window, codes⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_normal_diagonal_uniform_code_l C hw wκ hκ measure wf bounded
  obtain ⟨_, _, graphs⟩ := codes List.nil (fun _ h => (List.not_mem_nil h).elim)
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let R := YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l Z
  let a : R.Domain := ⟨κ, YesMetaZFC.SetTheory.InnerModel.Relative.lr_ordinal_l Z hκ⟩
  let s : Nat → R.Domain := Nat.rec a (fun _ x => e x)
  have tr : M.TransitiveSet Y := by
    intro x hx y hy
    obtain ⟨xW, xR⟩ := (window.cut x).mp hx
    exact (window.cut y).mpr ⟨YesMetaZFC.SetTheory.v_transitive_l I window.rank x xW y hy,
      YesMetaZFC.SetTheory.InnerModel.Relative.lr_transitive_l Z xR hy⟩
  have sY : M.mem (s 0).val Y := by
    obtain ⟨b, nb⟩ := YesMetaZFC.SetTheory.Internal.num_exists_l K 0
    exact graphs.orbitGraph.output_mem_of_pairMember (graphs.orbitRows 0 b nb)
  let ne : Nonempty {x : M.Domain // M.mem x Y} := ⟨⟨(s 0).val, sY⟩⟩
  let L := YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne
  let lift (x : L.Domain) : R.Domain := ⟨x.val, ((window.cut x.val).mp x.property).2⟩
  have elemCut : YesMetaZFC.SetTheory.Pe_d (M := L) (N := R) lift :=
    YesMetaZFC.SetTheory.InnerModel.Relative.SharpLRDiagonalFullReflection_d.elementary_l C window ne
  obtain ⟨c, T, mdl, mem⟩ :=
    YesMetaZFC.SetTheory.Internal.smdl_membership_l I Z (X := Y) ⟨(s 0).val, sY⟩
  have source : YesMetaZFC.SetTheory.Internal.Smem_d I c Y T := ⟨mdl, mem⟩
  refine ⟨B, S, seed, i, f, e, diagonalElementary, collapseInjective, collapseFull, collapseCofinal,
    elementary, same, moved, realFixed, fixed, values, δ, V, A, F, G, original.rank,
    original.limit, original.ordinal, original.increasing, original.below, original.cofinal, original.cut,
    original.transitive, original.restriction, original.agrees, original.graph, η, W, Y, E,
    window.rank, window.limit, window.above, window.belongs, tr, graphs.contains, graphs.restriction,
    graphs.agrees, graphs.restrictsToOrbitWindow, graphs.orbitGraph, graphs.orbitRows,
    ne, window.cut, c, T, elemCut, source, ?_⟩
  intro r real
  obtain ⟨H, D, code⟩ := codes r real
  have foldValue (seq : Nat → R.Domain) :
      YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_parameter_sequence_l r seq =
        r.foldr (fun x tail n => Nat.casesOn n x tail) seq := by
    unfold YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_parameter_sequence_l
    apply congrArg (fun step : R.Domain → (Nat → R.Domain) → Nat → R.Domain =>
      r.foldr step seq)
    funext x tail n
    cases n <;> rfl
  have initialValue :
      YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_parameter_sequence_l r s =
        r.foldr (fun x tail n => Nat.casesOn n x tail) (fun n => s (n + 0)) := by
    simpa only [Nat.add_zero] using foldValue s
  let p := YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_parameter_sequence_l r s
  have inside (n : Nat) : M.mem (p n).val Y := by
    obtain ⟨b, nb⟩ := YesMetaZFC.SetTheory.Internal.num_exists_l K n
    exact code.parametersGraph.output_mem_of_pairMember (code.parameterRows n b nb)
  let t (n : Nat) : L.Domain := ⟨(p n).val, inside n⟩
  have rows (n : Nat) (b : M.Domain) (nb : YesMetaZFC.SetTheory.Internal.Num_d n b) :
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b (t n).val H := code.parameterRows n b nb
  have reflect (q : YesMetaZFC.SetTheory.InnerModel.HodCriticalQuery) :
      q.truth (H := L) t 0 ↔ q.truth (H := R) p 0 := by
    let ρ : YesMetaZFC.SetTheory.Env L q.indices.length :=
      ⟨fun j => t (q.indices.get j + 0), fun _ => t 0⟩
    let τ : YesMetaZFC.SetTheory.Env R q.indices.length :=
      ⟨fun j => p (q.indices.get j + 0), fun _ => p 0⟩
    exact (elemCut q.formula q.closed ρ).trans
      (YesMetaZFC.SetTheory.lr_env_congr_l q.formula q.closed
        (YesMetaZFC.SetTheory.image_env_l lift ρ) τ (fun _ => Subtype.ext rfl))
  have replay (b : M.Domain) :
      M.mem b D ↔ M.mem b ω ∧ YesMetaZFC.SetTheory.Internal.Sc_sat_d I ω c b H := by
    constructor
    · intro hb
      obtain ⟨q, decoded, truth⟩ := (code.fullCode.members b).mp hb
      have read := decoded.2 tr t code.parametersGraph rows source
      exact ⟨code.small b hb, read.mpr ((reflect q).mpr truth)⟩
    · rintro ⟨_, sat⟩
      obtain ⟨number, encoding⟩ : ∃ n, YesMetaZFC.SetTheory.Internal.Sc_num_d I ω n b := by
        obtain ⟨n, h, _⟩ := sat
        exact ⟨n, h⟩
      obtain ⟨q, decoded⟩ :=
        YesMetaZFC.SetTheory.InnerModel.HodCriticalDecodedCode_d.of_decode_l Z hw wf encoding
      have read := decoded.2 tr t code.parametersGraph rows source
      exact (code.fullCode.members b).mpr ⟨q, decoded, (reflect q).mp (read.mp sat)⟩
  refine ⟨H, D, code.parametersGraph, ?_, code.small, code.codes, ?_, ?_, replay⟩
  · intro n b nb
    have row := code.parameterRows n b nb
    rw [initialValue] at row
    exact row
  · intro q b native k
    have read := code.fullRead q b native k
    rw [foldValue (fun n => s (n + k))] at read
    exact read
  · intro b
    have members := code.fullCode.members b
    rw [initialValue] at members
    exact members
