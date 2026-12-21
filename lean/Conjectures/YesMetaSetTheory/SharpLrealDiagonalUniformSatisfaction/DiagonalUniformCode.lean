import Conjectures.YesMetaSetTheory.SharpLrealDiagonalUniformSatisfaction.DiagonalFullReflection

/-! # 全公式反射给出的同一实参数轨道码 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

/-- 同一原对角、原轨道和固定实参数给出的一个实数。其全部原生位在全类中读回。 -/
structure SharpLRDiagonalUniformCode_d (ω : M.Domain)
    (e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain)
    (δ A F G η V Y E H D : M.Domain) : Prop where
  window : SharpLRDiagonalFullReflection_d hZFC e δ η V Y
  contains : M.MemberSubset A Y
  restriction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) E Y Y
  agrees : ∀ (x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) y, Rd_entry_d x.val y E ↔ M.mem x.val Y ∧ y = (e x).val
  restrictsToOrbitWindow : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) F E A
  orbitGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) G ω Y
  orbitRows : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G
  parametersGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) H ω Y
  parameterRows : ∀ n a, Num_d n a → Rd_entry_d a (sharp_lr_parameter_sequence_l r s n).val H
  small : M.MemberSubset D ω
  codes : ∀ q, ∃ b, M.mem b ω ∧ HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b
  fullCode : SharpLRDiagonalOrbitCode_d hZFC ω (sharp_lr_parameter_sequence_l r s) D
  fullRead : ∀ (q : HodCriticalQuery) b, HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b → ∀ k,
    M.mem b D ↔ q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC)))
      (sharp_lr_parameter_sequence_l r (fun n => s (n + k))) 0

/-- 扩展原轨道窗并保持其限制图和轨道图。先在扩展窗分离出一个实数，再从实际
    见证闭性证明该实数对全部公式及原轨道的每次有限移位成立。 -/
theorem sharp_lr_diagonal_uniform_code_l {ω κ U B δ V A F G : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (wf : WellFounded M.mem) (bounded : HodCountableOrdBound_d M)
    (d : M.Domain → M.Domain) (values : ∀ a, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra a (d a))
    {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain} (elem : Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e)
    (same : ∀ x, (e x).val = d x.val) {s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    (source : SharpLRDiagonalWindow_d hZFC ω e s δ V A F G)
    (inA : ∀ x, M.mem x B → M.mem x A)
    (fixed : ∀ x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, M.mem x.val B → e x = x) :
    ∃ η W Y E, SharpLRDiagonalFullReflection_d hZFC e δ η W Y ∧
      ∀ (r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain), (∀ x, x ∈ r → M.mem x.val B) →
        ∃ H D, SharpLRDiagonalUniformCode_d hZFC ω e s r δ A F G η W Y E H D := by
  obtain ⟨η, W, Y, window⟩ := sharp_lr_diagonal_full_reflection_rank_l hZFC hw wκ
    measure wf bounded d values e elem same source.limit.1
  have sub : M.MemberSubset A Y := by
    intro x hx
    obtain ⟨xV, xR⟩ := (source.cut x).mp hx
    exact (window.cut x).mpr ⟨ZF.v_mono_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) source.rank window.rank
      (window.limit.1.transitive.memberSubset window.above) x xV, xR⟩
  have tr : M.TransitiveSet Y := by
    intro x hx y hy
    obtain ⟨xV, xR⟩ := (window.cut x).mp hx
    exact (window.cut y).mpr ⟨v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) window.rank x xV y hy,
      lr_transitive_l (ZFC.models_zf_l hZFC) xR hy⟩
  obtain ⟨E, fn, agree⟩ := sharp_lr_diagonal_restrict_l hZFC hw wκ measure d values e same
    (fun x hx => ((window.cut x).mp hx).2) window.closed
  have extendsF : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) F E A := by
    refine ⟨source.restriction.1.1, fun x y => ⟨?_, ?_⟩⟩
    · intro row
      have xA := source.restriction.input_mem_of_pairMember row
      let z : (lr_model_l (ZFC.models_zf_l hZFC)).Domain := ⟨x, ((source.cut x).mp xA).2⟩
      exact ⟨xA, (agree z y).mpr ⟨sub x xA, ((source.agrees z y).mp row).2⟩⟩
    · rintro ⟨xA, row⟩
      let z : (lr_model_l (ZFC.models_zf_l hZFC)).Domain := ⟨x, ((source.cut x).mp xA).2⟩
      exact (source.agrees z y).mpr ⟨xA, ((agree z y).mp row).2⟩
  have graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) G ω Y :=
    ⟨source.graph.1, source.graph.2.1, fun i hi =>
      (source.graph.2.2 i hi).imp (fun y hy => ⟨sub y hy.1, hy.2⟩)⟩
  have sY (n : Nat) : M.mem (s n).val Y := by
    obtain ⟨a, na⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) n
    exact graph.output_mem_of_pairMember (source.orbit n a na)
  let ne : Nonempty {x : M.Domain // M.mem x Y} := ⟨⟨(s 0).val, sY 0⟩⟩
  let L := rt_model_l Y ne
  let lift (x : L.Domain) : (lr_model_l (ZFC.models_zf_l hZFC)).Domain := ⟨x.val, ((window.cut x.val).mp x.property).2⟩
  let t (n : Nat) : L.Domain := ⟨(s n).val, sY n⟩
  have aligned (n : Nat) : lift (t n) = s n := Subtype.ext rfl
  refine ⟨η, W, Y, E, window, ?_⟩
  intro r real
  have liftList (xs : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (rx : ∀ x, x ∈ xs → M.mem x.val B) :
      ∃ ys : List L.Domain, ys.map lift = xs := by
    induction xs with
    | nil => exact ⟨List.nil, rfl⟩
    | cons x xs ih =>
      obtain ⟨ys, hy⟩ := ih (fun y ys => rx y (List.mem_cons_of_mem x ys))
      let y : L.Domain := ⟨x.val, sub x.val (inA x.val (rx x (List.mem_cons_self ..)))⟩
      have sameX : lift y = x := Subtype.ext rfl
      exact ⟨y :: ys, by rw [List.map_cons, sameX, hy]⟩
  obtain ⟨names, realEq⟩ := liftList r real
  let p := sharp_lr_parameter_sequence_l names t
  have align (n : Nat) : lift (p n) = sharp_lr_parameter_sequence_l r s n := by
    exact (sharp_lr_parameter_map_l lift names t n).trans
      (by rw [realEq, funext aligned])
  obtain ⟨H, hH, rows⟩ := sharp_lr_parameter_graph_l hZFC hw t graph source.orbit names
  obtain ⟨D, small, read, canonical⟩ := sharp_lr_local_orbit_code_l hZFC hw wf tr p hH rows
  have reflect (q : HodCriticalQuery) :
      q.truth (H := L) p 0 ↔ q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l r s) 0 := by
    let ρ : Env L q.indices.length := ⟨fun i => p (q.indices.get i + 0), fun _ => p 0⟩
    let τ : Env (lr_model_l (ZFC.models_zf_l hZFC)) q.indices.length := ⟨
      fun i => sharp_lr_parameter_sequence_l r s (q.indices.get i + 0),
      fun _ => sharp_lr_parameter_sequence_l r s 0⟩
    have reflectFormula :=
      SharpLRDiagonalFullReflection_d.elementary_l hZFC window ne q.formula q.closed ρ
    exact reflectFormula.trans
      (lr_env_congr_l q.formula q.closed (image_env_l lift ρ) τ (fun i => align (q.indices.get i + 0)))
  have paramRows (n : Nat) (a : M.Domain) (na : Num_d n a) :
      Rd_entry_d a (sharp_lr_parameter_sequence_l r s n).val H := by
    have eq : (p n).val = (sharp_lr_parameter_sequence_l r s n).val :=
      congrArg (fun x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain => x.val) (align n)
    rw [← eq]
    exact rows n a na
  refine ⟨H, D, window, sub, fn, agree, extendsF, graph, source.orbit, hH,
    paramRows, small, HodCriticalNativeCode_d.exists_l (ZFC.models_zf_l hZFC) hw,
    sharp_lr_orbit_code_read_l hZFC p (sharp_lr_parameter_sequence_l r s) canonical reflect, ?_⟩
  intro q b code k
  have shift : q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l r s) 0 ↔
      q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l r (fun n => s (n + k))) 0 := by
    simpa only [Nat.add_zero, Nat.zero_add] using
      sharp_lr_fixed_parameter_truth_l hZFC elem s source.next r
        (fun x hx => fixed x (real x hx)) q 0 k
  exact (read q b code).trans ((reflect q).trans shift)

/-- 从同一个原正规超幂的完整坍塌得到非平凡初等自嵌入、原临界轨道及
    每一固定有限实参数列的一个全类实数码。 -/
theorem sharp_lr_normal_diagonal_uniform_code_l {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : Nm_measure_d κ U) (wf : WellFounded M.mem)
    (bounded : HodCountableOrdBound_d M) :
    let Q := nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) measure.ultra.1 (ZFC.models_zf_l hZFC)
    let a : (lr_model_l (ZFC.models_zf_l hZFC)).Domain := ⟨κ, lr_ordinal_l (ZFC.models_zf_l hZFC) hκ⟩
    ∃ B S, Lr_seed_d (ZFC.models_zf_l hZFC) ω B S ∧
      ∃ (i : Q.Domain → M.Domain) (f : M.Domain → Q.Domain) (e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain),
        Pe_d (M := M) (N := Q) f ∧ Function.Injective i ∧
        (∀ q y, M.mem y (i q) ↔ ∃ r, Q.mem r q ∧ i r = y) ∧
        (∀ α, M.IsOrdinal α → ∃ q, M.mem α (i q)) ∧
        Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e ∧ (∀ x, (e x).val = i (f x.val)) ∧
        M.mem κ (e a).val ∧
        (∀ x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, M.mem x.val B → e x = x) ∧
        (∀ x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, x.val = S ∨ M.mem x.val S ∨ M.mem x.val κ → e x = x) ∧
        (∀ x, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra x (i (f x))) ∧
        let s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain := Nat.rec a (fun _ x => e x)
        ∃ δ V A F G, SharpLRDiagonalWindow_d hZFC ω e s δ V A F G ∧
          ∃ η W Y E, SharpLRDiagonalFullReflection_d hZFC e δ η W Y ∧
            ∀ (r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain), (∀ x, x ∈ r → M.mem x.val B) →
              ∃ H D, SharpLRDiagonalUniformCode_d hZFC ω e s r δ A F G η W Y E H D := by
  obtain ⟨B, S, seed, i, f, e, ef, inj, full, cofinal, elem, same, moved, realFixed, fixed,
    values, _, _, δ, V, A, F, G, source, reals, _⟩ :=
    sharp_lr_normal_diagonal_orbit_code_l hZFC hw wκ hκ measure wf
  refine ⟨B, S, seed, i, f, e, ef, inj, full, cofinal, elem, same, moved, realFixed,
    fixed, values, δ, V, A, F, G, source, ?_⟩
  exact sharp_lr_diagonal_uniform_code_l hZFC hw wκ measure wf bounded (fun x => i (f x))
    values elem same source reals realFixed

end YesMetaZFC.SetTheory.InnerModel.Relative
