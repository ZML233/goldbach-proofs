import Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure.NormalUltrapowerCollapse
import Conjectures.YesMetaSetTheory.SharpHodEmbeddingBackgroundCriticalReal.InternalCode
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalFiniteReflection.DiagonalReflectionRank
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalFiniteReflection.DiagonalReflectionCode
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalFiniteReflection.DiagonalQueryPatch

theorem Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalFiniteReflection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let R := YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l Z
  let Query := YesMetaZFC.SetTheory.InnerModel.HodCriticalQuery
  ∀ {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U)
    (wf : WellFounded M.mem),
    let Q := YesMetaZFC.SetTheory.LargeCardinal.nu_structure_l I measure.ultra.1 Z
    let a : R.Domain := ⟨κ, YesMetaZFC.SetTheory.InnerModel.Relative.lr_ordinal_l Z hκ⟩
    ∃ B S, YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S ∧
      ∃ (i : Q.Domain → M.Domain) (f : M.Domain → Q.Domain) (e : R.Domain → R.Domain),
        YesMetaZFC.SetTheory.Pe_d (M := M) (N := Q) f ∧ Function.Injective i ∧
        (∀ q y, M.mem y (i q) ↔ ∃ p, Q.mem p q ∧ i p = y) ∧
        (∀ α, M.IsOrdinal α → ∃ q, M.mem α (i q)) ∧
        YesMetaZFC.SetTheory.Pe_d (M := R) (N := R) e ∧
        (∀ x, (e x).val = i (f x.val)) ∧
        M.mem κ (e a).val ∧
        (∀ x : R.Domain, M.mem x.val B → e x = x) ∧
        (∀ x : R.Domain, x.val = S ∨ M.mem x.val S ∨ M.mem x.val κ → e x = x) ∧
        (∀ x, ∃ q,
          YesMetaZFC.SetTheory.LargeCardinal.Nu_image_d I measure.ultra.1 x q ∧
          YesMetaZFC.SetTheory.LargeCardinal.Nu_collapse_value_d Z measure.ultra q (i (f x))) ∧
        let s : Nat → R.Domain := Nat.rec a (fun _ x => e x)
        (∀ n, M.IsOrdinal (s n).val) ∧
        (∀ n, M.mem (s n).val (s (n + 1)).val) ∧
        ∃ δ V A F G,
          YesMetaZFC.SetTheory.V_d I δ V ∧ M.IsLimitOrdinal δ ∧
          (∀ n, M.mem (s n).val δ) ∧
          (∀ c, M.mem c δ → ∃ n, M.mem c (s n).val) ∧
          (∀ x, M.mem x A ↔
            M.mem x V ∧ YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d Z x) ∧
          M.TransitiveSet A ∧
          M.IsSetFunctionFromTo I F A A ∧
          (∀ (x : R.Domain) y,
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y F ↔
              M.mem x.val A ∧ y = (e x).val) ∧
          M.IsSetFunctionFromTo I G ω A ∧
          (∀ n b, YesMetaZFC.SetTheory.Internal.Num_d n b →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b (s n).val G) ∧
          (∀ x, M.mem x B → M.mem x A) ∧
          ∀ (r : List R.Domain), (∀ x, x ∈ r → M.mem x.val B) →
            ∀ (first second : List (Query × M.Domain)),
              (∀ q b, (q, b) ∈ first ++ second →
                YesMetaZFC.SetTheory.InnerModel.HodCriticalNativeCode_d Z ω q b) →
              let sequence (k : Nat) : Nat → R.Domain :=
                r.foldr (fun x tail n => match n with
                  | .zero => x
                  | .succ j => tail j) (fun n => s (n + k))
              let window (queries : List (Query × M.Domain))
                  (η W Y E H D T P : M.Domain) : Prop :=
                YesMetaZFC.SetTheory.V_d I η W ∧ M.IsLimitOrdinal η ∧ M.mem δ η ∧
                (∀ y, M.mem y Y ↔
                  M.mem y W ∧ YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d Z y) ∧
                M.MemberSubset A Y ∧
                M.IsSetFunctionFromTo I E Y Y ∧
                (∀ (x : R.Domain) y,
                  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y E ↔
                    M.mem x.val Y ∧ y = (e x).val) ∧
                M.IsRestrictionOf I F E A ∧
                M.IsSetFunctionFromTo I G ω Y ∧ M.IsSetFunctionFromTo I H ω Y ∧
                M.MemberSubset D ω ∧ M.MemberSubset T ω ∧
                (∀ b, M.mem b T ↔ ∃ q : Query, (q, b) ∈ queries) ∧
                (∀ b, M.mem b P ↔ M.mem b T ∧ M.mem b D) ∧
                (∀ q b, (q, b) ∈ queries → ∀ k, M.mem b P ↔ q.truth (H := R) (sequence k) 0) ∧
                ∃ (ne : Nonempty {x : M.Domain // M.mem x Y})
                  (t : Nat → (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne).Domain),
                  (∀ n, (t n).val = (sequence 0 n).val) ∧
                  (∀ n b, YesMetaZFC.SetTheory.Internal.Num_d n b →
                    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b (t n).val H) ∧
                  ∀ q b, (q, b) ∈ queries →
                    (M.mem b D ↔ q.truth (H := YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne) t 0)
              ∃ η₁ W₁ Y₁ E₁ H₁ D₁ T₁ P₁ η₂ W₂ Y₂ E₂ H₂ D₂ T₂ P₂ η W Y E H D T P,
                window first η₁ W₁ Y₁ E₁ H₁ D₁ T₁ P₁ ∧
                window second η₂ W₂ Y₂ E₂ H₂ D₂ T₂ P₂ ∧
                window (first ++ second) η W Y E H D T P ∧
                M.IsUnionOfTwo T T₁ T₂ ∧ M.IsUnionOfTwo P P₁ P₂ ∧
                (∀ b, M.mem b P₁ ↔ M.mem b T₁ ∧ M.mem b P) ∧
                (∀ b, M.mem b P₂ ↔ M.mem b T₂ ∧ M.mem b P) ∧
                ∀ b, M.mem b T₁ → M.mem b T₂ → (M.mem b P₁ ↔ M.mem b P₂) := by
  intro M C Z I R Query ω κ U hw wκ hκ measure wf Q a
  obtain ⟨B, S, seed, i, f, e, diagonalElementary, collapseInjective, collapseFull, collapseCofinal,
    elementary, same, moved, realFixed, fixed, values, ord, inc, δ, V, A, F, G, original, contains, _⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_normal_diagonal_orbit_code_l C hw wκ hκ measure wf
  refine ⟨B, S, seed, i, f, e, diagonalElementary, collapseInjective, collapseFull, collapseCofinal,
    elementary, same, moved, realFixed, fixed, values, ?_⟩
  intro s
  refine ⟨ord, inc, δ, V, A, F, G, original.rank, original.limit, original.below, original.cofinal,
    original.cut, original.transitive, original.restriction, original.agrees, original.graph,
    original.orbit, contains, ?_⟩
  intro r real first second native sequence window
  have coordinates (n : Nat) :
      YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_parameter_sequence_l r s n = sequence 0 n := by
    simp only [sequence, YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_parameter_sequence_l,
      Nat.add_zero] <;>
      apply congrArg (fun step => r.foldr step s n) <;>
      funext x tail k <;> cases k <;> rfl
  have leftNative (q : YesMetaZFC.SetTheory.InnerModel.HodCriticalQuery) (b : M.Domain)
      (row : (q, b) ∈ first) :=
    native q b (List.mem_append_left second row)
  have rightNative (q : YesMetaZFC.SetTheory.InnerModel.HodCriticalQuery) (b : M.Domain)
      (row : (q, b) ∈ second) :=
    native q b (List.mem_append_right first row)
  obtain ⟨η₁, W₁, Y₁, E₁, H₁, D₁, leftWindow⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_diagonal_reflected_query_code_l C hw wκ measure
      wf (fun x => i (f x)) values elementary same original contains realFixed r real (first.map Prod.fst)
  obtain ⟨η₂, W₂, Y₂, E₂, H₂, D₂, rightWindow⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_diagonal_reflected_query_code_l C hw wκ measure
      wf (fun x => i (f x)) values elementary same original contains realFixed r real (second.map Prod.fst)
  obtain ⟨T₁, P₁, left, leftAnswers⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_query_patch_of_reflection_l C hw first leftNative leftWindow
  obtain ⟨T₂, P₂, right, rightAnswers⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_query_patch_of_reflection_l C hw second rightNative rightWindow
  obtain ⟨η, W, Y, E, H, D, T, P, joinedWindow, joined, domainUnion, positiveUnion, answers,
      restrictLeft, restrictRight, overlap⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lr_diagonal_join_query_patches_l C hw wκ measure
      wf (fun x => i (f x)) values elementary same original contains realFixed r real left right
  refine ⟨η₁, W₁, Y₁, E₁, H₁, D₁, T₁, P₁, η₂, W₂, Y₂, E₂, H₂, D₂, T₂, P₂, η, W, Y, E, H, D, T, P,
    ?_, ?_, ?_, domainUnion, positiveUnion, restrictLeft, restrictRight, overlap⟩
  · obtain ⟨ne, t, sameValues, rows, localRead, _⟩ := leftWindow.localRead
    exact ⟨leftWindow.window.rank, leftWindow.window.limit, leftWindow.window.above, leftWindow.window.cut,
      leftWindow.contains, leftWindow.restriction, leftWindow.agrees, leftWindow.restrictsToOrbitWindow,
      leftWindow.orbitGraph, leftWindow.parametersGraph, leftWindow.small, left.natural, left.domain,
      leftAnswers, left.read, ne, t,
      fun n => (sameValues n).trans (congrArg (fun x : R.Domain => x.val) (coordinates n)),
      rows, fun q b row => localRead q b (left.native q b row)⟩
  · obtain ⟨ne, t, sameValues, rows, localRead, _⟩ := rightWindow.localRead
    exact ⟨rightWindow.window.rank, rightWindow.window.limit, rightWindow.window.above, rightWindow.window.cut,
      rightWindow.contains, rightWindow.restriction, rightWindow.agrees, rightWindow.restrictsToOrbitWindow,
      rightWindow.orbitGraph, rightWindow.parametersGraph, rightWindow.small, right.natural, right.domain,
      rightAnswers, right.read, ne, t,
      fun n => (sameValues n).trans (congrArg (fun x : R.Domain => x.val) (coordinates n)),
      rows, fun q b row => localRead q b (right.native q b row)⟩
  · obtain ⟨ne, t, sameValues, rows, localRead, _⟩ := joinedWindow.localRead
    exact ⟨joinedWindow.window.rank, joinedWindow.window.limit, joinedWindow.window.above, joinedWindow.window.cut,
      joinedWindow.contains, joinedWindow.restriction, joinedWindow.agrees, joinedWindow.restrictsToOrbitWindow,
      joinedWindow.orbitGraph, joinedWindow.parametersGraph, joinedWindow.small, joined.natural, joined.domain,
      answers, joined.read, ne, t,
      fun n => (sameValues n).trans (congrArg (fun x : R.Domain => x.val) (coordinates n)),
      rows, fun q b row => localRead q b (joined.native q b row)⟩
