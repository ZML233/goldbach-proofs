import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalFiniteReflection.DiagonalReflectionRank
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalFiniteReflection.DiagonalOrbitCode
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax

/-! # 同一正规对角、固定实参数与有限查询族 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

private theorem sharp_lr_reflection_transitive_l {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    {Φ : Lr_family} {β η V Y : M.Domain}
    (window : SharpLRDiagonalReflectionRank_d hZFC e Φ β η V Y) : M.TransitiveSet Y := by
  intro x hx y hy
  obtain ⟨xV, xR⟩ := (window.cut x).mp hx
  exact (window.cut y).mpr ⟨v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) window.rank x xV y hy, lr_transitive_l (ZFC.models_zf_l hZFC) xR hy⟩

/-- 见证闭性同时搬运原未相对化公式的真值和全类赋值。 -/
private theorem sharp_lr_reflection_truth_l {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    {Φ : Lr_family} {β η V Y : M.Domain}
    (window : SharpLRDiagonalReflectionRank_d hZFC e Φ β η V Y)
    (ne : Nonempty {x : M.Domain // M.mem x Y})
    {n : Nat} (φ : Formula 1 n) (hc : φ.FreeClosed)
    (sup : ∀ q, q ∈ lr_queries_l φ hc → q ∈ Φ)
    (ρ : Env (rt_model_l Y ne) n) :
    Formula.satisfies ρ φ ↔
      Formula.satisfies (image_env_l (N := (lr_model_l (ZFC.models_zf_l hZFC))) (fun x : (rt_model_l Y ne).Domain =>
        ⟨x.val, ((window.cut x.val).mp x.property).2⟩) ρ) φ := by
  let L := rt_model_l Y ne
  let lift (x : L.Domain) : (lr_model_l (ZFC.models_zf_l hZFC)).Domain := ⟨x.val, ((window.cut x.val).mp x.property).2⟩
  let A : (lr_model_l (ZFC.models_zf_l hZFC)).Domain := ⟨Y, window.belongs⟩
  have tr := sharp_lr_reflection_transitive_l hZFC window
  have trR : (lr_model_l (ZFC.models_zf_l hZFC)).TransitiveSet A := fun x hx y hy => tr x.val hx y.val hy
  let nr : Nonempty {x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain // (lr_model_l (ZFC.models_zf_l hZFC)).mem x A} := ne.elim fun x => ⟨⟨lift x, x.property⟩⟩
  let S := rt_model_l A nr
  let k (x : L.Domain) : S.Domain := ⟨lift x, x.property⟩
  have onto : Function.Surjective k := fun x =>
    ⟨⟨x.val.val, x.property⟩, Subtype.ext (Subtype.ext rfl)⟩
  let σ : Env S n := image_env_l k ρ
  let τ : Env (lr_model_l (ZFC.models_zf_l hZFC)) n := image_env_l lift ρ
  have inside (i : Fin n) : (lr_model_l (ZFC.models_zf_l hZFC)).mem (τ.bound i) A := (ρ.bound i).property
  have read := sc_relative_sat_l trR nr φ hc σ (τ.push A) .newest
    (fun i => .bound i.succ) rfl (fun _ => rfl)
  have refl := lr_reflect_core_l φ hc (fun q hq => window.witnesses q (sup q hq))
    τ (τ.push A) .newest (fun i => .bound i.succ) rfl (fun _ => rfl) inside
  exact (formula_image_l k onto (fun _ _ => Iff.rfl) φ ρ).trans
    (read.symm.trans refl.symm)

/-- 一个查询族需要的全部存在见证与全称反例。 -/
noncomputable def sharp_lr_query_witnesses_l (queries : List HodCriticalQuery) : Lr_family :=
  queries.flatMap (fun q => lr_queries_l q.formula q.closed)

/-- 同一对角在实际反射窗的限制。原对象 ω 轨道图保留，实参数列与轨道进入
    原生程序满足公式构造的同一个码。 -/
structure SharpLRDiagonalReflectedQueryCode_d {ω : M.Domain}
    (e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain)
    (r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (queries : List HodCriticalQuery)
    (δ A F G η V Y E H D : M.Domain) : Prop where
  window : SharpLRDiagonalReflectionRank_d hZFC e (sharp_lr_query_witnesses_l queries) δ η V Y
  contains : M.MemberSubset A Y
  restriction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) E Y Y
  agrees : ∀ (x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) y, Rd_entry_d x.val y E ↔ M.mem x.val Y ∧ y = (e x).val
  restrictsToOrbitWindow : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) F E A
  orbitGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) G ω Y
  orbitRows : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G
  parametersGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) H ω Y
  small : M.MemberSubset D ω
  codes : ∀ q, ∃ b, M.mem b ω ∧ HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b
  localRead :
    ∃ (ne : Nonempty {x : M.Domain // M.mem x Y}) (t : Nat → (rt_model_l Y ne).Domain),
      (∀ n, (t n).val = (sharp_lr_parameter_sequence_l r s n).val) ∧
      (∀ n a, Num_d n a → Rd_entry_d a (t n).val H) ∧
      (∀ q b, HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b →
        (M.mem b D ↔ q.truth (H := rt_model_l Y ne) t 0)) ∧
      ∀ b, M.mem b D ↔
        ∃ q : HodCriticalQuery, HodCriticalDecodedCode_d (ZFC.models_zf_l hZFC) ω q b ∧
          q.truth (H := rt_model_l Y ne) t 0
  fullRead : ∀ (q : HodCriticalQuery), q ∈ queries → ∀ b,
    HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b → ∀ k,
      M.mem b D ↔ q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC)))
        (sharp_lr_parameter_sequence_l r (fun n => s (n + k))) 0

/-- 扩大原轨道窗并保留原图。一个实际分离码同时在反射窗和全类中读回
    给定查询族，并由原对角搬运到每个有限移位。 -/
theorem sharp_lr_diagonal_reflected_query_code_l {ω κ U B δ V A F G : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (wf : WellFounded M.mem)
    (d : M.Domain → M.Domain) (values : ∀ a, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra a (d a))
    {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain} (elem : Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e)
    (same : ∀ a, (e a).val = d a.val) {s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    (source : SharpLRDiagonalWindow_d hZFC ω e s δ V A F G)
    (inA : ∀ x, M.mem x B → M.mem x A)
    (fixed : ∀ x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, M.mem x.val B → e x = x)
    (r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (real : ∀ x, x ∈ r → M.mem x.val B)
    (queries : List HodCriticalQuery) :
    ∃ η W Y E H D, SharpLRDiagonalReflectedQueryCode_d hZFC (ω := ω)
      e s r queries δ A F G η W Y E H D := by
  obtain ⟨η, W, Y, window⟩ := sharp_lr_diagonal_reflection_rank_l hZFC hw wκ measure wf
    d values e elem same source.limit.1 (sharp_lr_query_witnesses_l queries)
  have sub : M.MemberSubset A Y := by
    intro x hx
    obtain ⟨xV, xR⟩ := (source.cut x).mp hx
    exact (window.cut x).mpr ⟨ZF.v_mono_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) source.rank window.rank
      (window.limit.1.transitive.memberSubset window.above) x xV, xR⟩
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
  obtain ⟨D, small, read, canonical⟩ :=
    sharp_lr_local_orbit_code_l hZFC hw wf (sharp_lr_reflection_transitive_l hZFC window)
      p hH rows
  refine ⟨η, W, Y, E, H, D, window, sub, fn, agree, extendsF, graph, source.orbit, hH, small,
    HodCriticalNativeCode_d.exists_l (ZFC.models_zf_l hZFC) hw, ?_, ?_⟩
  · exact ⟨ne, p, fun n => congrArg (fun x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain => x.val) (align n), rows, read, canonical⟩
  · intro q hq b code k
    let ρ : Env L q.indices.length := ⟨fun i => p (q.indices.get i + 0), fun _ => p 0⟩
    let τ : Env (lr_model_l (ZFC.models_zf_l hZFC)) q.indices.length := ⟨
      fun i => sharp_lr_parameter_sequence_l r s (q.indices.get i + 0),
      fun _ => sharp_lr_parameter_sequence_l r s 0⟩
    have reflect := sharp_lr_reflection_truth_l hZFC window ne q.formula q.closed
      (fun z hz => List.mem_flatMap.mpr ⟨q, hq, hz⟩) ρ
    have atStart : q.truth (H := L) p 0 ↔ q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l r s) 0 :=
      reflect.trans (lr_env_congr_l q.formula q.closed (image_env_l lift ρ) τ
        (fun i => align (q.indices.get i + 0)))
    have shift : q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l r s) 0 ↔
        q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l r (fun n => s (n + k))) 0 := by
      simpa only [Nat.add_zero, Nat.zero_add] using
        sharp_lr_fixed_parameter_truth_l hZFC elem s source.next r
          (fun x hx => fixed x (real x hx)) q 0 k
    exact (read q b code).trans (atStart.trans shift)

/-- 同一原测度的完整坍塌对角同时给出原轨道和任意指定有限查询族的实际反射窗。 -/
theorem sharp_lr_normal_diagonal_reflection_code_l {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (measure : Nm_measure_d κ U) (wf : WellFounded M.mem) :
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
          ∀ (r : List (lr_model_l (ZFC.models_zf_l hZFC)).Domain), (∀ x, x ∈ r → M.mem x.val B) →
            ∀ queries : List HodCriticalQuery, ∃ η W Y E H D,
              SharpLRDiagonalReflectedQueryCode_d hZFC (ω := ω)
                e s r queries δ A F G η W Y E H D := by
  obtain ⟨B, S, seed, i, f, e, ef, inj, full, cofinal, elem, same, moved, realFixed, fixed,
    values, _, _, δ, V, A, F, G, source, reals, _⟩ :=
    sharp_lr_normal_diagonal_orbit_code_l hZFC hw wκ hκ measure wf
  refine ⟨B, S, seed, i, f, e, ef, inj, full, cofinal, elem, same, moved, realFixed,
    fixed, values, δ, V, A, F, G, source, ?_⟩
  intro r real queries
  exact sharp_lr_diagonal_reflected_query_code_l hZFC hw wκ measure wf (fun x => i (f x))
    values elem same source reals realFixed r real queries

end YesMetaZFC.SetTheory.InnerModel.Relative
