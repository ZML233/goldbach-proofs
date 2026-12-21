import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.OrbitRankClosure
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalFiniteReflection.OrbitCode
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.DiagonalOrbitBound

/-! # 同一正规复合坍塌的闭合窗、内部轨道与实参数查询

同一坍塌逐点证书的一阶定义先产生实际轨道界，再构造窗口上的限制图。
对象 ω 迭代和有限实参数前缀图共同进入统一满足公式。
无界全类读回的反射义务在出口中保留。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

/-- 限制图和 ω 轨道图共同读取给定的全 L(ℝ) 映射。 -/
structure SharpLRDiagonalWindow_d (ω : M.Domain)
    (e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain)
    (δ V A F G : M.Domain) : Prop where
  ordinal : ∀ n, M.IsOrdinal (s n).val
  next : ∀ n, s (n + 1) = e (s n)
  increasing : ∀ n, M.mem (s n).val (s (n + 1)).val
  rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V
  limit : M.IsLimitOrdinal δ
  below : ∀ n, M.mem (s n).val δ
  cofinal : ∀ c, M.mem c δ → ∃ n, M.mem c (s n).val
  belongs : Lr_d (ZFC.models_zf_l hZFC) A
  cut : ∀ x, M.mem x A ↔ M.mem x V ∧ Lr_d (ZFC.models_zf_l hZFC) x
  transitive : M.TransitiveSet A
  restriction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) F A A
  agrees : ∀ (x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) y, Rd_entry_d x.val y F ↔ M.mem x.val A ∧ y = (e x).val
  graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) G ω A
  orbit : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G

/-- 原正规坍塌的一阶证书产生轨道界，再取得同一图的闭合限制和内部轨道。 -/
theoremₛ sharp_lr_closed_diagonal_window_l {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (wf : WellFounded M.mem)
    (d : M.Domain → M.Domain) (values : ∀ a, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra a (d a))
    (e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (elem : Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e)
    (same : ∀ a, (e a).val = d a.val)
    (s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (ord : ∀ n, M.IsOrdinal (s n).val)
    (next : ∀ n, s (n + 1) = e (s n))
    (inc : ∀ n, M.mem (s n).val (s (n + 1)).val) :
    ∃ δ V A F G, SharpLRDiagonalWindow_d hZFC ω e s δ V A F G := by
  obtain ⟨b, ob, upper⟩ := nu_diagonal_orbit_bound_l hZFC measure.ultra hw wκ measure.complete
    d values (fun n => (s n).val) ord
    (fun n => (congrArg (fun x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain => x.val) (next n)).trans (same (s n)))
  obtain ⟨δ, V, rank, limit, below, cofinal, closed⟩ :=
    sharp_lr_closed_rank_of_orbit_l (ZFC.models_zf_l hZFC) wf elem s ord next inc ob upper
  have ZR : (rc_model_l (ZFC.models_zf_l hZFC) (Lr_d (ZFC.models_zf_l hZFC)) (fun _ ho => lr_ordinal_l (ZFC.models_zf_l hZFC) ho)).Models ZF :=
    lr_model_zf_l (ZFC.models_zf_l hZFC)
  obtain ⟨A, belongs, cut⟩ := rc_rank_cut_l (ZFC.models_zf_l hZFC)
    (fun _ ho => lr_ordinal_l (ZFC.models_zf_l hZFC) ho) (fun hx hy => lr_transitive_l (ZFC.models_zf_l hZFC) hx hy) ZR rank
  have tr : M.TransitiveSet A := by
    intro x hx y hy
    obtain ⟨xV, xR⟩ := (cut x).mp hx
    exact (cut y).mpr ⟨v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) rank x xV y hy, lr_transitive_l (ZFC.models_zf_l hZFC) xR hy⟩
  have cover (x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (hx : M.mem x.val A) : M.mem (e x).val A :=
    (cut _).mpr ⟨closed x ((cut _).mp hx).1, (e x).property⟩
  obtain ⟨F, fn, read⟩ := sharp_lr_diagonal_restrict_l hZFC hw wκ measure d values e same
    (fun x hx => ((cut x).mp hx).2) cover
  have inside (n : Nat) : M.mem (s n).val A :=
    (cut _).mpr ⟨ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank (below n), (s n).property⟩
  have edge (n : Nat) : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (s n).val (s (n + 1)).val F := by
    rw [next n]
    exact (read (s n) _).mpr ⟨inside n, rfl⟩
  obtain ⟨G, graph, _, orbit⟩ :=
    sharp_lr_internal_orbit_graph_l hZFC hw fn (inside 0) s rfl edge
  exact ⟨δ, V, A, F, G,
    ord, next, inc, rank, limit, below, cofinal, belongs, cut, tr, fn, read, graph, orbit⟩

/-- 全部实参数都进入该窗口，因为种子的秩已低于轨道上确界。 -/
private theorem sharp_lr_window_reals_l {ω κ B S δ V A F G : M.Domain}
    {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain} {s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    (window : SharpLRDiagonalWindow_d hZFC ω e s δ V A F G)
    (seed : Lr_seed_d (ZFC.models_zf_l hZFC) ω B S) (start : (s 0).val = κ) (wκ : M.mem ω κ) :
    ∀ x, M.mem x B → M.mem x A := by
  have κδ : M.mem κ δ := start ▸ window.below 0
  have wδ := window.limit.1.transitive κ κδ ω wκ
  obtain ⟨bV, _, _⟩ := sharp_lr_seed_rank_l (ZFC.models_zf_l hZFC) seed window.rank window.limit wδ
  intro x hx
  exact (window.cut x).mpr ⟨v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) window.rank B bV x hx, lr_real_l (ZFC.models_zf_l hZFC) seed.1 hx⟩

/-- 给定窗口的局部查询实数，同时保留有界全类读回及全部无界反射义务。 -/
theoremₛ sharp_lr_window_parameter_code_l {ω B δ V A F G : M.Domain}
    {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain} {s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (window : SharpLRDiagonalWindow_d hZFC ω e s δ V A F G)
    (elem : Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e)
    (realFixed : ∀ x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, M.mem x.val B → e x = x)
    (ne : Nonempty {x : M.Domain // M.mem x A})
    (r : List (rt_model_l A ne).Domain) (real : ∀ x, x ∈ r → M.mem x.val B) :
    let L := rt_model_l A ne
    let lift : L.Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain := fun x => ⟨x.val, ((window.cut x.val).mp x.property).2⟩
    ∃ (t : Nat → L.Domain) (H D : M.Domain),
      (∀ n, (t n).val = (s n).val) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) H ω A ∧
      (∀ n a, Num_d n a → Rd_entry_d a (sharp_lr_parameter_sequence_l r t n).val H) ∧
      M.MemberSubset D ω ∧
      (∀ q, ∃ b, M.mem b ω ∧ HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b) ∧
      (∀ q b, HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b →
        (M.mem b D ↔ q.truth (H := L) (sharp_lr_parameter_sequence_l r t) 0)) ∧
      (∀ b, M.mem b D ↔ ∃ q : HodCriticalQuery, HodCriticalDecodedCode_d (ZFC.models_zf_l hZFC) ω q b ∧
        q.truth (H := L) (sharp_lr_parameter_sequence_l r t) 0) ∧
      (∀ q b, HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b → q.formula.IsDelta0 →
        ∀ k, M.mem b D ↔
          q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l (r.map lift) (fun n => s (n + k))) 0) ∧
      ((∀ q : HodCriticalQuery,
          q.truth (H := L) (sharp_lr_parameter_sequence_l r t) 0 ↔
            q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l (r.map lift) s) 0) →
        SharpLRDiagonalOrbitCode_d hZFC ω
          (sharp_lr_parameter_sequence_l (r.map lift) s) D ∧
        ∀ q b, HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b → ∀ k,
          M.mem b D ↔
            q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l (r.map lift) (fun n => s (n + k))) 0) := by
  let L := rt_model_l A ne
  let lift : L.Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain := fun x => ⟨x.val, ((window.cut x.val).mp x.property).2⟩
  have inside (n : Nat) : M.mem (s n).val A := by
    obtain ⟨a, na⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) n
    exact window.graph.output_mem_of_pairMember (window.orbit n a na)
  let t (n : Nat) : L.Domain := ⟨(s n).val, inside n⟩
  have same (n : Nat) : lift (t n) = s n := Subtype.ext rfl
  obtain ⟨H, graph, rows⟩ := sharp_lr_parameter_graph_l hZFC hw t window.graph window.orbit r
  obtain ⟨D, sub, read, canonical⟩ :=
    sharp_lr_local_orbit_code_l hZFC hw wf window.transitive
      (sharp_lr_parameter_sequence_l r t) graph rows
  have prefixed (n : Nat) :
      lift (sharp_lr_parameter_sequence_l r t n) =
        sharp_lr_parameter_sequence_l (r.map lift) s n := by
    exact (sharp_lr_parameter_map_l lift r t n).trans
      (congrArg (fun f : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain =>
        sharp_lr_parameter_sequence_l (r.map lift) f n) (funext same))
  have fixed (x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (hx : x ∈ r.map lift) : e x = x := by
    obtain ⟨y, yr, rfl⟩ := List.mem_map.mp hx
    exact realFixed (lift y) (real y yr)
  have shift (q : HodCriticalQuery) (k : Nat) :
      q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l (r.map lift) s) 0 ↔
        q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l (r.map lift) (fun n => s (n + k))) 0 := by
    simpa only [Nat.add_zero, Nat.zero_add] using
      sharp_lr_fixed_parameter_truth_l hZFC elem s window.next (r.map lift) fixed q 0 k
  have bounded (q : HodCriticalQuery) (hq : q.formula.IsDelta0) :
      q.truth (H := L) (sharp_lr_parameter_sequence_l r t) 0 ↔
        q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l (r.map lift) s) 0 := by
    have inj : Function.Injective lift := fun x y eq =>
      Subtype.ext (congrArg (fun z : (lr_model_l (ZFC.models_zf_l hZFC)).Domain => z.val) eq)
    have full (x : L.Domain) (y : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) :
        (lr_model_l (ZFC.models_zf_l hZFC)).mem y (lift x) ↔ ∃ z, L.mem z x ∧ lift z = y :=
      ⟨fun hy => ⟨⟨y.val, window.transitive x.val x.property y.val hy⟩, hy, Subtype.ext rfl⟩,
        fun ⟨z, hz, eq⟩ => eq ▸ hz⟩
    let ρ : Env L q.indices.length :=
      ⟨fun i => sharp_lr_parameter_sequence_l r t (q.indices.get i + 0),
        fun _ => sharp_lr_parameter_sequence_l r t 0⟩
    exact (delta0_image_l lift inj full hq ρ).trans
      (Formula.closed_env_l q.formula q.closed (funext fun i => prefixed (q.indices.get i + 0)))
  refine ⟨t, H, D, fun _ => rfl, graph, rows, sub,
    HodCriticalNativeCode_d.exists_l (ZFC.models_zf_l hZFC) hw, read, canonical, ?_, ?_⟩
  · intro q b code hq k
    exact (read q b code).trans ((bounded q hq).trans (shift q k))
  · intro reflect
    exact ⟨sharp_lr_orbit_code_read_l hZFC _ _ canonical reflect,
      fun q b code k => (read q b code).trans ((reflect q).trans (shift q k))⟩

/-- 同一正规测度产生全类嵌入、实际轨道界、闭合窗口和固定实参数查询实数。 -/
theoremₛ sharp_lr_normal_diagonal_orbit_code_l {ω κ U : M.Domain}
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
        (∀ n, M.IsOrdinal (s n).val) ∧
        (∀ n, M.mem (s n).val (s (n + 1)).val) ∧
        ∃ δ V A F G, ∃ window : SharpLRDiagonalWindow_d hZFC ω e s δ V A F G,
            (∀ x, M.mem x B → M.mem x A) ∧
            ∀ (ne : Nonempty {x : M.Domain // M.mem x A})
              (r : List (rt_model_l A ne).Domain), (∀ x, x ∈ r → M.mem x.val B) →
              let L := rt_model_l A ne
              let lift : L.Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain := fun x =>
                ⟨x.val, ((window.cut x.val).mp x.property).2⟩
              ∃ (t : Nat → L.Domain) (H D : M.Domain),
                (∀ n, (t n).val = (s n).val) ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) H ω A ∧
                (∀ n a, Num_d n a → Rd_entry_d a (sharp_lr_parameter_sequence_l r t n).val H) ∧
                M.MemberSubset D ω ∧
                (∀ q, ∃ b, M.mem b ω ∧ HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b) ∧
                (∀ q b, HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b →
                  (M.mem b D ↔ q.truth (H := L) (sharp_lr_parameter_sequence_l r t) 0)) ∧
                (∀ b, M.mem b D ↔ ∃ q : HodCriticalQuery,
                  HodCriticalDecodedCode_d (ZFC.models_zf_l hZFC) ω q b ∧
                    q.truth (H := L) (sharp_lr_parameter_sequence_l r t) 0) ∧
                (∀ q b, HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b → q.formula.IsDelta0 → ∀ k,
                  M.mem b D ↔
                    q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l (r.map lift) (fun n => s (n + k))) 0) ∧
                ((∀ q : HodCriticalQuery,
                    q.truth (H := L) (sharp_lr_parameter_sequence_l r t) 0 ↔
                      q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l (r.map lift) s) 0) →
                  SharpLRDiagonalOrbitCode_d hZFC ω
                    (sharp_lr_parameter_sequence_l (r.map lift) s) D ∧
                  ∀ q b, HodCriticalNativeCode_d (ZFC.models_zf_l hZFC) ω q b → ∀ k,
                    M.mem b D ↔
                      q.truth (H := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_parameter_sequence_l (r.map lift) (fun n => s (n + k))) 0) := by
  obtain ⟨B, S, seed, i, f, e, ef, inj, full, cofinal, elem, same, moved,
    realFixed, fixed, values⟩ :=
    sharp_lr_normal_measure_diagonal_l hZFC hw wκ hκ measure
  let a : (lr_model_l (ZFC.models_zf_l hZFC)).Domain := ⟨κ, lr_ordinal_l (ZFC.models_zf_l hZFC) hκ⟩
  have nontrivial : e a ≠ a := by
    intro eq
    have movedA : M.mem κ (e a).val := moved
    have valueEq : (e a).val = κ := congrArg (fun x : ((lr_model_l (ZFC.models_zf_l hZFC))).Domain => x.val) eq
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l hZFC)) κ ((congrArg (M.mem κ) valueEq).mp movedA)
  let s : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain := Nat.rec a (fun _ x => e x)
  have next (n : Nat) : s (n + 1) = e (s n) := rfl
  obtain ⟨ord, inc⟩ := sharp_lr_moved_ordinal_orbit_l (ZFC.models_zf_l hZFC) wf elem a hκ nontrivial
  refine ⟨B, S, seed, i, f, e, ef, inj, full, cofinal, elem, same, moved,
    realFixed, fixed, values, ord, inc, ?_⟩
  obtain ⟨δ, V, A, F, G, window⟩ := sharp_lr_closed_diagonal_window_l hZFC hw wκ measure wf
    (fun x => i (f x)) values e elem same s ord next inc
  refine ⟨δ, V, A, F, G, window, sharp_lr_window_reals_l hZFC window seed rfl wκ, ?_⟩
  intro ne r real
  exact sharp_lr_window_parameter_code_l hZFC hw wf window elem realFixed ne r real

end YesMetaZFC.SetTheory.InnerModel.Relative
