import Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows.TopExtenderPredicateHistory
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveMeasureRows.TopExtenderPredicate

/-! # 线性顶迭代的主动极限

沿规范入腿读取每个测度测试的较早代表。阶段间的顶谓词相容性和纯隶属锥
的交换律保证任意两个代表给出相同判定。对极限载体分离得到集合谓词。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 阶段的顶扩张子接受这个配对测试。测度行直接取自操作列。 -/
set_predicate Nd_top_stage_accept_d / nd_top_stage_accept_m (E i x) in M :=
  ⟪∃ p κ L F a B U, Rd_entry_d(i, p, E) ∧ It_payload_d(p, κ, L, F) ∧
    kpair_sat_l(x, a, B) ∧ Rd_entry_d(a, U, F) ∧ B ∈ U⟫

/-- 接受的极限测试由某条规范入腿上的阶段测试给出。 -/
set_predicate Nd_top_limit_accept_d / nd_top_limit_accept_m (E P y) in M :=
  ⟪∃ i f x, Rd_entry_d(i, f, P) ∧ Rd_entry_d(x, y, f) ∧ Nd_top_stage_accept_d(E, i, x)⟫

private theoremₛ nd_top_limit_move_l {ω c₀ α T Q G E C i}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (hi : M.mem i α) : ∃ p, Rd_entry_d i p E := by
  have oi := lim.1.mem hi
  obtain_dep ⟨k, ok, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oi
  obtain_dep ⟨j, hj, ij⟩ := lim.2.2 i hi
  have hk : M.mem k α := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ok (lim.1.mem hj) with eq | lt | gt
    · exact eq.symm ▸ hj
    · exact lim.1.transitive j hj k lt
    · rcases (succ j).mp gt with ji | eq
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (oi.transitive j ji i ij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members j i eq ▸ ij)).elim
  exact (h.tree.move_domain i).mpr ⟨k, hk, succ⟩

private theoremₛ nd_top_stage_accept_read_l {E i κ L X F A x : M.Domain}
    (hasMove : ∃ p, Rd_entry_d i p E) (trace : Nd_top_predicate_d X F A)
    (payload : ∀ p, Rd_entry_d i p E → It_payload_d p κ L F)
    (hx : M.mem x X) : Nd_top_stage_accept_d E i x ↔ M.mem x A := by
  constructor
  · intro accepted
    obtain_dep ⟨p, κ', L', F', a, B, U, hp, actual, test, row, yes⟩ := accepted
    have eq := (actual.unique_l (payload p hp)).2.2
    exact (trace x).mpr ⟨hx, a, B, U, test, eq ▸ row, yes⟩
  · intro accepted
    obtain_dep ⟨p, hp⟩ := hasMove
    obtain_dep ⟨_, a, B, U, test, row, yes⟩ := (trace x).mp accepted
    exact ⟨p, κ, L, F, a, B, U, hp, payload p hp, test, row, yes⟩

private theoremₛ nd_top_limit_accept_edge_l {ω c₀ α T Q G E C d N W P i j f g σ x y z}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (edge : It_map_d G i j σ) (hf : Rd_entry_d i f P) (hg : Rd_entry_d j g P)
    (xz : Rd_entry_d x z f) (yz : Rd_entry_d y z g) :
    Nd_top_stage_accept_d E i x ↔ Nd_top_stage_accept_d E j y := by
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  have hj := (cone.domain j).mpr ⟨g, hg⟩
  obtain_dep ⟨a, ia⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨b, jb⟩ := (h.criticals.1.2.2 j).mp hj
  obtain_dep ⟨c, e, X, R, Y, S, _, _, L, L', F, F', A, B, ic, je, mx, my, _, _, _, _, _, _, _, _,
    trace, trace', payload, payload', map⟩ := h.predicate_maps i j σ a b edge ia jb
  obtain_dep ⟨c', R', e', S', active, active', elem⟩ := map
  have left := cone.elementary i f c X R hf ic mx.1
  have right := cone.elementary j g e Y S hg je my.1
  have hx := left.1.1.input_mem_of_pairMember xz
  have hy := right.1.1.input_mem_of_pairMember yz
  obtain_dep ⟨v, hv, xv⟩ := elem.1.1.2.2 x hx
  obtain_dep ⟨w, _, vw⟩ := right.1.1.2.2 v hv
  have xw := cone.commute i j σ f g edge hf hg x v w xv vw
  have wz := left.1.1.1.2 x w z xw xz
  have vy := right.1.2 v y z (wz ▸ vw) yz
  have xy : Rd_entry_d x y σ := vy ▸ xv
  have marked : M.mem x A ↔ M.mem y B :=
    (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) active x x).1.symm.trans
      ((elem.relation_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega active.1 active'.1 xy xy).trans
        (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) active' y y).1)
  exact (nd_top_stage_accept_read_l (nd_top_limit_move_l Z h lim hi) trace payload hx).trans
    (marked.trans (nd_top_stage_accept_read_l (nd_top_limit_move_l Z h lim hj) trace' payload' hy).symm)

/-- 每个规范代表都读出同一个极限谓词判定。 -/
theoremₛ Nd_top_predicate_history_d.limit_predicate_l {ω c₀ α T Q G E C d N W P}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) :
    ∃ A e V, Spred_d (kp_pair_l (ZF.modelsKP Z)) e N A V ∧
      (∀ y, M.mem y A ↔ M.mem y N ∧ Nd_top_limit_accept_d E P y) ∧
      ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
        (Nd_top_stage_accept_d E i x ↔ M.mem y A) := by
  obtainₛ A, read := ⟪y ∈ N | Nd_top_limit_accept_d(E, P, y)⟫
  obtain_dep ⟨e, V, active⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z mn.1.2.1 (fun y hy => ((read y).mp hy).1)
  refine ⟨A, e, V, active, read, ?_⟩
  intro i f x y hf xy
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  obtain_dep ⟨c, X, R, ic, mx⟩ := h.tree.diagram.model_l Z hi
  have leg := cone.elementary i f c X R hf ic mx
  constructor
  · intro accepted
    exact (read y).mpr ⟨leg.1.1.output_mem_of_pairMember xy, i, f, x, hf, xy, accepted⟩
  · intro accepted
    obtain_dep ⟨_, j, g, v, hg, vy, hv⟩ := (read y).mp accepted
    have hj := (cone.domain j).mpr ⟨g, hg⟩
    rcases h.linear.chain i j hi hj with ij | ji
    · obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z ij
      exact (nd_top_limit_accept_edge_l Z h lim cone edge hf hg xy vy).mpr hv
    · obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z ji
      exact (nd_top_limit_accept_edge_l Z h lim cone edge hg hf vy xy).mp hv

/-- 载体内的测试集合属于测度行，当且仅当极限谓词接受相应有序对。 -/
set_predicate Nd_top_limit_row_d / nd_top_limit_row_m (N A a U) in M :=
  ⟪∀ B, B ∈ U ↔ B ∈ N ∧ ∃ p ∈ A, kpair_sat_l(p, a, B)⟫

private set_predicate Nd_top_limit_supported_d / nd_top_limit_supported_m (ω ν p) in M :=
  ⟪∃ n ∈ ω, ∃ a B, kpair_sat_l(p, a, B) ∧ Fn0_d(n, ν, a)⟫

include Z in
theoremₛ Nd_top_limit_row_d.read_l {N A a U B p : M.Domain}
    (row : Nd_top_limit_row_d N A a U) (hB : M.mem B N) (pair : KPair_d M p a B) :
    M.mem B U ↔ M.mem p A := by
  constructor
  · intro hBU
    obtain_dep ⟨_, q, hq, tag⟩ := (row B).mp hBU
    exact kpair_unique_l M Z.1 tag pair ▸ hq
  · intro hp
    exact (row B).mpr ⟨hB, p, hp, pair⟩

include Z in
private theoremₛ nd_top_limit_trace_l {ω ν N A F : M.Domain}
    (tn : M.TransitiveSet N) (sub : M.MemberSubset A N)
    (domain : ∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n ν a)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U) :
    ∃ B, Nd_top_predicate_d N F B ∧
      ∀ p, M.mem p B ↔ M.mem p A ∧ Nd_top_limit_supported_d ω ν p := by
  obtainₛ B, read := ⟪p ∈ A | Nd_top_limit_supported_d(ω, ν, p)⟫
  refine ⟨B, ?_, read⟩
  intro p
  constructor
  · intro hp
    obtain_dep ⟨hA, n, hn, a, V, pair, ha⟩ := (read p).mp hp
    have hN := sub p hA
    obtain_dep ⟨U, au⟩ := (domain a).mpr ⟨n, hn, ha⟩
    exact ⟨hN, a, V, U, pair, au, ((rows a U au).read_l Z (pair.mem_l M tn hN).2 pair).mpr hA⟩
  · intro hp
    obtain_dep ⟨hN, a, V, U, pair, au, hU⟩ := hp
    obtain_dep ⟨n, hn, ha⟩ := (domain a).mp ⟨U, au⟩
    exact (read p).mpr ⟨((rows a U au).read_l Z (pair.mem_l M tn hN).2 pair).mp hU, n, hn, a, V, pair, ha⟩

private theoremₛ nd_top_support_mem_l {ω ν J N W n a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (hn : M.mem n ω) (ha : Fn0_d n ν a) :
    M.mem a N :=
  source.transitive J source.finite.mem_l a (((source.finite_l (ZF.modelsKP Z)) a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ha⟩)

/-- 一次替换收集临界点下全部内部有限支撑的实际测度行。 -/
private theoremₛ nd_top_limit_rows_l {ω ν J N W A : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) :
    ∃ F, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F ∧
      (∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧
      ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U := by
  obtainₛ D, support := ⟪a ∈ N | ∃ n ∈ ω, Fn0_d(n, ν, a)⟫
  obtainₛ V, _range, F, graph, spec := ⟪a ∈ D ↦ U | Nd_top_limit_row_d(N, A, a, U)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro a _
    obtainₛ U, read := ⟪B ∈ N | ∃ p ∈ A, kpair_sat_l(p, a, B)⟫
    exact ⟨U, read⟩
  case unique =>
    intro a _ U V hu hv
    exact Z.1.eq_of_same_members U V (fun B => (hu B).trans (hv B).symm)
  refine ⟨F, graph.1, fun a => (graph.2.1 a).symm.trans ((support a).trans ⟨And.right, ?_⟩),
    fun a U edge => ((spec a U).mp edge).2⟩
  rintro ⟨n, hn, ha⟩
  exact ⟨nd_top_support_mem_l Z source hn ha, n, hn, ha⟩

private theoremₛ nd_top_stage_rows_l {ω c₀ α T Q G E C i κ}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (ik : Rd_entry_d i κ C) :
    ∃ c X R J L F A, Rd_entry_d i c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧
      Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R ∧ Em_source_d ω κ L X F ∧
      M.IsOrdinal L ∧ M.mem κ L ∧ Nd_top_predicate_d X F A ∧
      ∀ p, Rd_entry_d i p E → It_payload_d p κ L F := by
  have hi := (h.criticals.1.2.2 i).mpr ⟨κ, ik⟩
  obtain_dep ⟨f, hf⟩ := h.tree.diagram.map_l Z (h.tree.diagram.order.refl i hi)
  obtain_dep ⟨c, _, X, R, _, _, J, _, L, _, F, _, A, _, ic, _, mx, _, source, _, family, _,
    oL, _, κL, _, trace, _, payload, _, _⟩ := h.predicate_maps i i f κ κ hf ik ik
  exact ⟨c, X, R, J, L, F, A, ic, mx, source, family, oL, κL, trace, payload⟩

private theoremₛ nd_top_limit_row_test_l {ω c₀ α T Q G E C d N W P ν J A a U n B}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (critical : ∀ i κ f c X R, Rd_entry_d i κ C → Rd_entry_d i f P → Rd_entry_d i c Q →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem κ X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A))
    (row : Nd_top_limit_row_d N A a U) (hn : M.mem n ω) (ha : Fn0_d n ν a) (hB : M.mem B N) :
    ∃ i f κ X L F u D a₀ B₀ p, Rd_entry_d i κ C ∧ Rd_entry_d i f P ∧
      Rd_entry_d a₀ a f ∧ Rd_entry_d B₀ B f ∧ Rd_entry_d i p E ∧ It_payload_d p κ L F ∧
      Fn0_d n κ a₀ ∧ Rd_entry_d a₀ u F ∧ Ep_space_d κ n D ∧ Sf_ultra_d X D u ∧
      (M.mem B U ↔ M.mem B₀ u) := by
  have aN := nd_top_support_mem_l Z target hn ha
  obtain_dep ⟨q, qN, pair⟩ := target.kpair_l Z aN hB
  obtain_dep ⟨i, f, x, hf, xq⟩ := cone.cover q qN
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨c, X, R, J₀, L, F, A₀, ic, mx, source, family, oL, κL, trace, payload⟩ :=
    nd_top_stage_rows_l Z h ik
  have leg := cone.elementary i f c X R hf ic mx.1
  have cr := critical i κ f c X R ik hf ic mx source.transitive source.cardinal_mem
  obtain_dep ⟨a₀, B₀, _, _, tag, aa, bb⟩ :=
    leg.kpair_preimage_l Z h.tree.omega source.transitive target.transitive mx mn xq pair
  have nn := leg.natural_l Z h.tree.omega source.transitive target.transitive mx mn source.omega_mem n hn
  have small := (leg.function_l Z h.tree.omega source.transitive target.transitive mx mn nn cr.image aa).mpr ha
  have support := small.mono_target_l (oL.transitive κ κL)
  obtain_dep ⟨u, au⟩ := family.total n a₀ hn support
  obtain_dep ⟨D, _, space⟩ := source.space_l Z hn
  obtain_dep ⟨p, hp⟩ := nd_top_limit_move_l Z h lim hi
  have htest := nd_top_predicate_test_l family trace tag (leg.1.1.input_mem_of_pairMember xq) au
  have stage := nd_top_stage_accept_read_l ⟨p, hp⟩ trace payload (leg.1.1.input_mem_of_pairMember xq)
  exact ⟨i, f, κ, X, L, F, u, D, a₀, B₀, p, ik, hf, aa, bb, hp, payload p hp, small, au,
    space, family.at_l Z.1 au support space,
    (row.read_l Z hB pair).trans ((stable i f x q hf xq).symm.trans (stage.trans htest))⟩

private theoremₛ nd_top_limit_finite_l {ω c₀ α T Q G E C d N W P}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    {n : Nat} (v : Fin n → {x : M.Domain // M.mem x N}) :
    ∃ i f, ∃ u : Fin n → M.Domain, Rd_entry_d i f P ∧ ∀ k, Rd_entry_d (u k) (v k).val f := by
  induction n with
  | zero =>
    obtain_dep ⟨i, hi⟩ := lim.2.1
    obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
    exact ⟨i, f, Fin.elim0, hf, fun k => k.elim0⟩
  | succ n ih =>
    obtain_dep ⟨i, f, u, hf, values⟩ := ih (fun k => v k.succ)
    obtain_dep ⟨j, g, x, hg, first⟩ := cone.cover (v 0).val (v 0).property
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    have hj := (cone.domain j).mpr ⟨g, hg⟩
    rcases h.linear.chain i j hi hj with ij | ji
    · obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z ij
      have comp := cone.toIt_embedding_d.comp_l Z h.tree.diagram (fun _ hs => hs) edge hf hg
      have images k := (comp.2 (u k) (v k.succ).val).mp (values k)
      let w : Fin n → M.Domain := fun k => Classical.choose (images k)
      let u' : Fin (n + 1) → M.Domain := Fin.cases x w
      refine ⟨j, g, u', hg, ?_⟩
      intro k
      refine Fin.cases (motive := fun k => Rd_entry_d (u' k) (v k).val g) ?_ ?_ k
      · simpa only [u', Fin.cases_zero] using first
      · intro r
        simpa only [u', w, Fin.cases_succ] using (Classical.choose_spec (images r)).2
    · obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z ji
      have comp := cone.toIt_embedding_d.comp_l Z h.tree.diagram (fun _ hs => hs) edge hg hf
      obtain_dep ⟨y, _, yv⟩ := (comp.2 x (v 0).val).mp first
      let u' : Fin (n + 1) → M.Domain := Fin.cases y u
      refine ⟨i, f, u', hf, ?_⟩
      intro k
      refine Fin.cases (motive := fun k => Rd_entry_d (u' k) (v k).val f) ?_ ?_ k
      · simpa only [u', Fin.cases_zero] using yv
      · intro r
        simpa only [u', Fin.cases_succ] using values r

private theoremₛ nd_top_space_native_l {ω ν J N W n D c : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N W)
    (hn : M.mem n ω) (space : Ep_space_d ν n D) : Er_space_d (kp_pair_l (ZF.modelsKP Z)) N W ν n D := by
  let U := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) mn.1.2.1
  let a : U.Domain := ⟨ν, source.cardinal_mem⟩
  let m : U.Domain := ⟨n, source.transitive ω source.omega_mem n hn⟩
  let d : U.Domain := ⟨D, source.space_mem_l Z hn space⟩
  have ext := smem_ext_l (kp_pair_l (ZF.modelsKP Z)) mn.1 mn.2 source.transitive Z.1
  refine (er_space_native_l (kp_pair_l (ZF.modelsKP Z)) mn.1.2.1 ext a m d).mpr ?_
  intro s
  let ρ : Env U 3 := ⟨Fin.cases m (Fin.cases a (fun _ => s)), fun _ => s⟩
  have fn : Fn0_d m a s ↔ Fn0_d n ν s.val :=
    (fn0_sat_l ext ρ .newest (.bound 1) (.bound 2)).symm.trans
      ((smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) mn source.transitive (fn0_delta_l ..) ρ).trans (fn0_sat_l Z.1 ..))
  exact (smem_member_l (kp_pair_l (ZF.modelsKP Z)) mn.1 mn.2 s d).trans ((space s.val).trans fn.symm)

private theoremₛ nd_top_limit_stage_filter_l {ω c₀ α T Q G E C d N W P ν J A a U n D i f a₀}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (critical : ∀ i κ f c X R, Rd_entry_d i κ C → Rd_entry_d i f P → Rd_entry_d i c Q →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem κ X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A))
    (row : Nd_top_limit_row_d N A a U) (hn : M.mem n ω) (ha : Fn0_d n ν a)
    (space : Ep_space_d ν n D) (hf : Rd_entry_d i f P) (aa : Rd_entry_d a₀ a f) :
    ∃ c X R D₀ u, Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.TransitiveSet X ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N f ∧
      Rd_entry_d D₀ D f ∧ Sf_ultra_d X D₀ u ∧
      ∀ B₀ B, Rd_entry_d B₀ B f → (M.mem B U ↔ M.mem B₀ u) := by
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  have hw := h.tree.omega
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨c, X, R, J₀, L, F, A₀, ic, mx, source, family, oL, κL, trace, payload⟩ :=
    nd_top_stage_rows_l Z h ik
  have tx := source.transitive
  have tn := target.transitive
  have leg := cone.elementary i f c X R hf ic mx.1
  have cr := critical i κ f c X R ik hf ic mx tx source.cardinal_mem
  have nn := leg.natural_l Z hw tx tn mx mn source.omega_mem n hn
  have small := (leg.function_l Z hw tx tn mx mn nn cr.image aa).mpr ha
  have support := small.mono_target_l (oL.transitive κ κL)
  obtain_dep ⟨u, au⟩ := family.total n a₀ hn support
  obtain_dep ⟨D₀, _, space₀⟩ := source.space_l Z hn
  have extN := smem_ext_l (kp_pair_l (ZF.modelsKP Z)) mn.1 mn.2 tn Z.1
  have native := nd_top_space_native_l Z source mx hn space₀
  have native' := nd_top_space_native_l Z target mn hn space
  have dd := native.image_unique_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 mn.1 leg extN cr.image nn native'
  refine ⟨c, X, R, D₀, u, mx, tx, leg, dd, family.at_l Z.1 au support space₀, ?_⟩
  intro B₀ B bb
  obtain_dep ⟨p, pX, pair⟩ := source.kpair_l Z (leg.1.1.input_mem_of_pairMember aa)
    (leg.1.1.input_mem_of_pairMember bb)
  obtain_dep ⟨q, _, pq⟩ := leg.1.1.2.2 p pX
  have image := (leg.kpair_l Z hw tx tn mx mn pq aa bb).mp pair
  have accepted := nd_top_stage_accept_read_l (nd_top_limit_move_l Z h lim hi) trace payload pX
  have test := nd_top_predicate_test_l family trace pair pX au
  exact (row.read_l Z (leg.1.1.output_mem_of_pairMember bb) image).trans
    ((stable i f p q hf pq).symm.trans (accepted.trans test))

private theoremₛ nd_top_limit_ultra_l {ω c₀ α T Q G E C d N W P ν J A a U n D}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (critical : ∀ i κ f c X R, Rd_entry_d i κ C → Rd_entry_d i f P → Rd_entry_d i c Q →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem κ X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A))
    (row : Nd_top_limit_row_d N A a U) (hn : M.mem n ω) (ha : Fn0_d n ν a)
    (space : Ep_space_d ν n D) : Sf_ultra_d N D U := by
  have aN := nd_top_support_mem_l Z target hn ha
  have hw := h.tree.omega
  have tn := target.transitive
  have owned {B} (hBU : M.mem B U) := ((row B).mp hBU).1
  have stage {i f a₀} (hf : Rd_entry_d i f P) (aa : Rd_entry_d a₀ a f) :=
    nd_top_limit_stage_filter_l Z h lim cone mn target critical stable row hn ha space hf aa
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro B hBU
    let params : Fin 2 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨a, aN⟩ (fun _ => ⟨B, owned hBU⟩)
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have bb : Rd_entry_d (v 1) B f := values 1
    obtain_dep ⟨_, _, _, D₀, u, mx, tx, leg, dd, ultra, test⟩ := stage hf (values 0)
    exact (leg.subset_l Z hw tx tn mx mn bb dd).mp (ultra.base.bounds _ ((test _ _ bb).mp hBU))
  · obtain_dep ⟨i, f, a₀, hf, aa⟩ := cone.cover a aN
    obtain_dep ⟨_, _, _, D₀, u, _, _, _, dd, ultra, test⟩ := stage hf aa
    exact (test D₀ D dd).mpr ultra.base.top
  · intro B C hBU hCU
    let φ : Delta0UnarySchema 1 :=
      { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
    let ρ : Env M 1 := ⟨fun _ => C, fun _ => C⟩
    obtain_dep ⟨V, vN, read⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw tn mn target.theory φ.toUnarySchema
      φ.delta0 ρ (fun _ => owned hCU) (owned hBU)
    have inter x : M.mem x V ↔ M.mem x B ∧ M.mem x C := by
      have parameter : (ρ.push x).bound 1 = C := Term.eval_bound_one_push (depth := 0) ρ x
      simpa only [φ, schema_eval, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
        Term.eval_bound, parameter] using read x
    let params : Fin 4 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨a, aN⟩ (Fin.cases ⟨B, owned hBU⟩ (Fin.cases ⟨C, owned hCU⟩ (fun _ => ⟨V, vN⟩)))
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have bb : Rd_entry_d (v 1) B f := values 1
    have cc : Rd_entry_d (v 2) C f := values 2
    have vv : Rd_entry_d (v 3) V f := values 3
    obtain_dep ⟨_, X, _, D₀, u, mx, tx, leg, dd, ultra, test⟩ := stage hf (values 0)
    have b := (test _ _ bb).mp hBU
    have c := (test _ _ cc).mp hCU
    obtain_dep ⟨W₀, wU, wb, wc⟩ := ultra.base.meet _ _ b c
    have vb : M.MemberSubset V B := fun x hx => ((inter x).mp hx).1
    have vc : M.MemberSubset V C := fun x hx => ((inter x).mp hx).2
    have inner : M.MemberSubset W₀ (v 3) := by
      intro x hx
      obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x
        (tx _ (leg.1.1.input_mem_of_pairMember bb) x (wb x hx))
      apply (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy vv).mpr
      exact (inter y).mpr ⟨(leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy bb).mp (wb x hx),
        (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy cc).mp (wc x hx)⟩
    have vd := (leg.subset_l Z hw tx tn mx mn vv bb).mpr vb
    have yes := ultra.upward W₀ (v 3) wU (leg.1.1.input_mem_of_pairMember vv)
      (fun x hx => ultra.base.bounds _ b x (vd x hx)) inner
    exact ⟨V, (test _ _ vv).mpr yes, vb, vc⟩
  · intro B hBU
    let params : Fin 2 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨a, aN⟩ (fun _ => ⟨B, owned hBU⟩)
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have bb : Rd_entry_d (v 1) B f := values 1
    obtain_dep ⟨_, X, _, _, u, mx, tx, leg, _, ultra, test⟩ := stage hf (values 0)
    obtain_dep ⟨x, hx⟩ := ultra.proper _ ((test _ _ bb).mp hBU)
    obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x (tx _ (leg.1.1.input_mem_of_pairMember bb) x hx)
    exact ⟨y, (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy bb).mp hx⟩
  · intro B C hBU hCN hCD hBC
    let params : Fin 3 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨a, aN⟩ (Fin.cases ⟨B, owned hBU⟩ (fun _ => ⟨C, hCN⟩))
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have bb : Rd_entry_d (v 1) B f := values 1
    have cc : Rd_entry_d (v 2) C f := values 2
    obtain_dep ⟨_, _, _, D₀, u, mx, tx, leg, dd, ultra, test⟩ := stage hf (values 0)
    exact (test _ _ cc).mpr (ultra.upward _ _ ((test _ _ bb).mp hBU)
      (leg.1.1.input_mem_of_pairMember cc) ((leg.subset_l Z hw tx tn mx mn cc dd).mpr hCD)
      ((leg.subset_l Z hw tx tn mx mn bb cc).mpr hBC))
  · intro B C hBN hBD hCN complement
    let params : Fin 3 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨a, aN⟩ (Fin.cases ⟨B, hBN⟩ (fun _ => ⟨C, hCN⟩))
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have bb : Rd_entry_d (v 1) B f := values 1
    have cc : Rd_entry_d (v 2) C f := values 2
    obtain_dep ⟨_, X, _, D₀, u, mx, tx, leg, dd, ultra, test⟩ := stage hf (values 0)
    have pulled x : M.mem x (v 2) ↔ M.mem x D₀ ∧ ¬ M.mem x (v 1) := by
      have fromImage (hx : M.mem x X) : M.mem x (v 2) ↔ M.mem x D₀ ∧ ¬ M.mem x (v 1) := by
        obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x hx
        exact (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy cc).trans ((complement y).trans
          (and_congr (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy dd).symm (not_congr (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy bb).symm)))
      exact ⟨fun hx => (fromImage (tx _ (leg.1.1.input_mem_of_pairMember cc) x hx)).mp hx,
        fun hx => (fromImage (tx _ (leg.1.1.input_mem_of_pairMember dd) x hx.1)).mpr hx⟩
    exact (ultra.decides _ _ (leg.1.1.input_mem_of_pairMember bb)
      ((leg.subset_l Z hw tx tn mx mn bb dd).mpr hBD)
      (leg.1.1.input_mem_of_pairMember cc) pulled).imp (test _ _ bb).mpr (test _ _ cc).mpr

/-- 从良基枝的实际隶属商取得极限和入腿。临界点并以下的全部有限支撑
形成相对超滤族，每个测试都由实际早阶段的测度读取，且与所选代表无关。 -/
theoremₛ Nd_top_predicate_history_d.well_founded_limit_rows_l {ω c₀ α T Q G E C}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (wf : It_wf_branch_d Z ω α T Q G α) :
    ∃ d N W P ν A e V F B, It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W ∧
      M.TransitiveSet N ∧ M.mem ν N ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) e N A V ∧
      (∀ y, M.mem y A ↔ M.mem y N ∧ Nd_top_limit_accept_d E P y) ∧
      (∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
        (Nd_top_stage_accept_d E i x ↔ M.mem y A)) ∧
      Em_source_d ω ν ν N F ∧ Nd_top_predicate_d N F B ∧
      (∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧
      ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U ∧
        ∀ n B, M.mem n ω → Fn0_d n ν a → M.mem B N →
          ∃ i f κ X L F₀ u D a₀ B₀ p, Rd_entry_d i κ C ∧ Rd_entry_d i f P ∧
            Rd_entry_d a₀ a f ∧ Rd_entry_d B₀ B f ∧ Rd_entry_d i p E ∧ It_payload_d p κ L F₀ ∧
            Fn0_d n κ a₀ ∧ Rd_entry_d a₀ u F₀ ∧ Ep_space_d κ n D ∧ Sf_ultra_d X D u ∧
            (M.mem B U ↔ M.mem B₀ u) := by
  obtain_dep ⟨b, L, X, p, H, R, q, c, Y, S, _, system, elem, quotient, model, well⟩ := wf
  obtain_dep ⟨i, hi⟩ := lim.2.1
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨c', X', R', _, _, _, _, ic, mx, source, _⟩ := nd_top_stage_rows_l Z h ik
  obtain_dep ⟨_, omegaSource⟩ := source.rebase_l source.omega_mem (fun _ hn => hn)
    (source.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP Z)) mx source.omega_mem source.below)
  obtain_dep ⟨d, N, W, P, _, _, cone, ready, mn, tn, _⟩ :=
    it_limit_model_l Z h.tree.diagram b.subset system elem quotient model well hi ic mx.1
      (it_source_mem_l Z mx omegaSource)
  obtain_dep ⟨ν, νN, cof, readν, critical⟩ := h.critical_sequence_l Z lim cone mn tn
  obtain_dep ⟨N', W', J₀, mn', target₀⟩ := ready.mem_l Z ⟨N, W, mn, tn⟩
  obtain_dep ⟨eqN, eqW⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mn'.1 mn.1
  subst N' W'
  have ωless : M.MemberSubset ω ν := fun n hn => (readν n).mpr ⟨i, κ, ik, source.below n hn⟩
  obtain_dep ⟨J, target⟩ := target₀.rebase_l νN ωless
    (sc_ordinal_small_l Z h.tree.omega tn mn target₀.theory νN cof.1.1)
  obtain_dep ⟨A, e, V, active, readA, stable⟩ := h.limit_predicate_l Z lim cone mn
  obtain_dep ⟨F, func, dom, rows⟩ := nd_top_limit_rows_l (A := A) Z target
  obtain_dep ⟨B, trace, _⟩ := nd_top_limit_trace_l Z tn active.2.1 dom rows
  have family : Em_source_d ω ν ν N F := by
    refine ⟨fun n a hn ha => (dom a).mpr ⟨n, hn, ha⟩, func.2, ?_⟩
    intro a U au
    obtain_dep ⟨n, hn, ha⟩ := (dom a).mp ⟨U, au⟩
    obtain_dep ⟨D, _, space⟩ := target.space_l Z hn
    exact ⟨n, D, hn, ha, space, nd_top_limit_ultra_l Z h lim cone mn target critical stable
      (rows a U au) hn ha space⟩
  refine ⟨d, N, W, P, ν, A, e, V, F, B, cone, mn, tn, νN, cof, active, readA, stable, family, trace, dom, ?_⟩
  intro a U au
  refine ⟨rows a U au, ?_⟩
  intro n B hn ha hB
  exact nd_top_limit_row_test_l Z h lim cone mn target critical stable (rows a U au) hn ha hB

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 极限顶扩张子的支撑长度

一个序数是支撑坐标，当且仅当其单坐标支撑接受整个一维测试空间。
规范入腿保持这一指定测试，即使阶段的支撑长度本身不属于载体。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Nd_top_unit_test_d / nd_top_unit_test_m (z x D p) in M :=
  ⟪∃ r a, kpair_sat_l(r, z, x) ∧ (∀ t, t ∈ a ↔ t = r) ∧ kpair_sat_l(p, a, D)⟫

include Z in
private theoremₛ nd_top_unit_test_unique_l {z x D p q : M.Domain}
    (hp : Nd_top_unit_test_d z x D p) (hq : Nd_top_unit_test_d z x D q) : p = q := by
  obtain_dep ⟨r, a, hr, ha, ht⟩ := hp
  obtain_dep ⟨s, b, hs, hb, hu⟩ := hq
  have same := kpair_unique_l M Z.1 hr hs
  subst s
  have eq := Z.1.eq_of_same_members a b (fun t => (ha t).trans (hb t).symm)
  exact kpair_unique_l M Z.1 (eq ▸ ht) hu

private theoremₛ nd_top_singleton_image_l {ω c d X R N W f a b r s}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (tn : M.TransitiveSet N)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (leg : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N f)
    (ab : Rd_entry_d a b f) (rs : Rd_entry_d r s f)
    (one : ∀ v, M.mem v a ↔ v = r) : ∀ v, M.mem v b ↔ v = s := by
  let φ : Formula 1 2 := Formula.forallMem (.bound 0) (Formula.extensionalEq .newest (.bound 2))
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => r), fun _ => r⟩
  let η : Env M 2 := ⟨Fin.cases b (fun _ => s), fun _ => s⟩
  have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx tn mx mn leg φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) (.forallMem _ (.atom ..))
    ρ η (Fin.cases ab (fun _ => rs))
  have read (a r : M.Domain) :
      Formula.satisfies (⟨Fin.cases a (fun _ => r), fun _ => r⟩ : Env M 2) φ ↔
        ∀ v, M.mem v a → v = r := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_extensionalEq_iff_eq Z.1] <;> rfl
  have all := (read b s).mp (move.mp ((read a r).mpr (fun v hv => (one v).mp hv)))
  exact fun v => ⟨all v, fun eq => eq.symm ▸
    (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn rs ab).mp ((one r).mpr rfl)⟩

private theoremₛ nd_top_limit_length_read_l {ω c₀ α T Q G E C d N W P ν J A z n D i f x y p κ L F}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (critical : ∀ i κ f c X R, Rd_entry_d i κ C → Rd_entry_d i f P → Rd_entry_d i c Q →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem κ X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A))
    (hn : M.mem n ω) (hz : ∀ v, M.mem v z → False) (succ : M.SuccessorOf n z)
    (space : Ep_space_d ν n D) (hf : Rd_entry_d i f P) (xy : Rd_entry_d x y f)
    (ip : Rd_entry_d i p E) (pay : It_payload_d p κ L F) :
    M.mem x L ↔ ∃ q, M.mem q A ∧ Nd_top_unit_test_d z y D q := by
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  obtain_dep ⟨κ₀, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨c, X, R, J₀, L₀, F₀, A₀, ic, mx, source, family, _, _, trace, payload⟩ :=
    nd_top_stage_rows_l Z h ik
  have eL := ((payload p ip).unique_l pay).2.1
  subst L
  have hw := h.tree.omega
  have tx := source.transitive
  have tn := target.transitive
  have leg := cone.elementary i f c X R hf ic mx.1
  have cr := critical i κ₀ f c X R ik hf ic mx tx source.cardinal_mem
  have zω := hw.transitive (ZF.modelsKP Z) n hn z succ.predecessor_mem
  have zz := leg.natural_l Z hw tx tn mx mn source.omega_mem z zω
  have nn := leg.natural_l Z hw tx tn mx mn source.omega_mem n hn
  have onlyZero v : M.mem v n ↔ v = z := (succ v).trans
    ⟨fun hv => hv.elim (fun hzv => (hz v hzv).elim) (Z.1.eq_of_same_members v z),
      fun eq => by subst v; exact Or.inr (fun _ => Iff.rfl)⟩
  have algebra := source.algebra_l (ZF.modelsKP Z)
  obtain_dep ⟨r, rX, tag⟩ := algebra.kpair_l (tx ω source.omega_mem z zω)
    (leg.1.1.input_mem_of_pairMember xy)
  obtain_dep ⟨a, aX, single⟩ := algebra.pair r r rX rX
  have one v : M.mem v a ↔ v = r := (single v).trans ⟨fun hv => hv.elim id id, Or.inl⟩
  have za : Rd_entry_d z x a := ⟨r, tag, (one r).mpr rfl⟩
  obtain_dep ⟨D₀, dX, space₀⟩ := source.space_l Z hn
  have dd := (nd_top_space_native_l Z source mx hn space₀).image_unique_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 mn.1 leg
    (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) mn.1 mn.2 tn Z.1) cr.image nn (nd_top_space_native_l Z target mn hn space)
  obtain_dep ⟨t, tX, pair⟩ := algebra.kpair_l aX dX
  obtain_dep ⟨s, _, rs⟩ := leg.1.1.2.2 r rX
  obtain_dep ⟨b, _, ab⟩ := leg.1.1.2.2 a aX
  obtain_dep ⟨q, _, tq⟩ := leg.1.1.2.2 t tX
  have singleton := nd_top_singleton_image_l Z hw tx tn mx mn leg ab rs one
  have singletonRead v : M.mem v b ↔ ∀ w, M.mem w v ↔ M.mem w s :=
    (singleton v).trans ⟨fun eq => by subst v; exact fun _ => Iff.rfl, Z.1.eq_of_same_members v s⟩
  have unit : Nd_top_unit_test_d z y D q :=
    ⟨s, b, (leg.kpair_l Z hw tx tn mx mn rs zz xy).mp tag, singletonRead,
      (leg.kpair_l Z hw tx tn mx mn tq ab dd).mp pair⟩
  have accepts : M.mem t A₀ ↔ M.mem x L₀ := by
    constructor
    · intro ht
      obtain_dep ⟨_, a', B', U, pair', au, _⟩ := (trace t).mp ht
      obtain_dep ⟨ea, _⟩ := kpair_injective_l M pair' pair
      obtain_dep ⟨_, _, _, ha, _, _⟩ := family.measure a U (ea ▸ au)
      exact (ha.bound_l za).2
    · intro hx
      have fa : Fn0_d n L₀ a := by
        refine ⟨fun v hv => ⟨z, succ.predecessor_mem, x, hx, ((one v).mp hv).symm ▸ tag⟩,
          fun v hv => ⟨x, hx, ((onlyZero v).mp hv).symm ▸ za⟩, ?_⟩
        intro j hj v _ w _ jv jw
        obtain_dep ⟨r₁, tag₁, h₁⟩ := jv
        obtain_dep ⟨r₂, tag₂, h₂⟩ := jw
        have oneTag : KPair_d M r j v := ((one r₁).mp h₁) ▸ tag₁
        have twoTag : KPair_d M r j w := ((one r₂).mp h₂) ▸ tag₂
        exact (kpair_injective_l M oneTag twoTag).2
      obtain_dep ⟨U, au⟩ := family.total n a hn fa
      exact (trace t).mpr ⟨tX, a, D₀, U, pair, au, (family.at_l Z.1 au fa space₀).base.top⟩
  have toLimit := accepts.symm.trans
    ((nd_top_stage_accept_read_l ⟨p, ip⟩ trace payload tX).symm.trans (stable i f t q hf tq))
  refine toLimit.trans ⟨fun yes => ⟨q, yes, unit⟩, ?_⟩
  rintro ⟨q', yes, unit'⟩
  exact nd_top_unit_test_unique_l Z unit' unit ▸ yes

/-- 极限长度由全谓词的单坐标测试给出。每个规范代表读取阶段原支撑长度。 -/
theoremₛ Nd_top_predicate_history_d.limit_support_length_l {ω c₀ α T Q G E C d N W P ν J A}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (critical : ∀ i κ f c X R, Rd_entry_d i κ C → Rd_entry_d i f P → Rd_entry_d i c Q →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem κ X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A)) :
    ∃ Λ, M.IsOrdinal Λ ∧ M.mem ν Λ ∧ M.MemberSubset Λ N ∧
      ∀ i f x y p κ L F, Rd_entry_d i f P → Rd_entry_d x y f → Rd_entry_d i p E →
        It_payload_d p κ L F → (M.mem x L ↔ M.mem y Λ) := by
  obtain_dep ⟨n, ⟨z, hz, succ⟩, hn⟩ := target.omega.exists_ordinalOne_mem
  obtain_dep ⟨D, _, space⟩ := target.space_l Z hn
  obtainₛ Λ, spec := ⟪y ∈ N | ∃ q ∈ A, Nd_top_unit_test_d(z, y, D, q)⟫
  have read {i f x y p κ L F} (hf : Rd_entry_d i f P) (xy : Rd_entry_d x y f)
      (ip : Rd_entry_d i p E) (pay : It_payload_d p κ L F) : M.mem x L ↔ M.mem y Λ := by
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨c, X, R, ic, mx⟩ := h.tree.diagram.model_l Z hi
    have yN := (cone.elementary i f c X R hf ic mx).1.1.output_mem_of_pairMember xy
    exact (nd_top_limit_length_read_l Z h lim cone mn target critical stable hn hz succ space hf xy ip pay).trans
      ⟨fun accepted => (spec y).mpr ⟨yN, accepted⟩, fun accepted => ((spec y).mp accepted).2⟩
  have sub : M.MemberSubset Λ N := fun y hy => ((spec y).mp hy).1
  have lower : M.TransitiveSet Λ := by
    intro y hy x hx
    let params : Fin 2 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨x, target.transitive y (sub y hy) x hx⟩ (fun _ => ⟨y, sub y hy⟩)
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have xx : Rd_entry_d (v 0) x f := values 0
    have yy : Rd_entry_d (v 1) y f := values 1
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
    obtain_dep ⟨c, X, R, _, L, F, _, ic, mx, _, _, ord, _, _, payload⟩ := nd_top_stage_rows_l Z h ik
    obtain_dep ⟨p, ip⟩ := nd_top_limit_move_l Z h lim hi
    have leg := cone.elementary i f c X R hf ic mx.1
    exact (read hf xx ip (payload p ip)).mp (ord.transitive (v 1)
      ((read hf yy ip (payload p ip)).mpr hy) (v 0) ((leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega mx mn xx yy).mpr hx))
  have ordinal : M.IsOrdinal Λ := KP.ordinal_of_transitive_l (ZF.modelsKP Z) lower (by
    intro y hy
    obtain_dep ⟨i, f, x, hf, xy⟩ := cone.cover y (sub y hy)
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
    obtain_dep ⟨c, X, R, _, L, F, _, ic, mx, source, _, ord, _, _, payload⟩ := nd_top_stage_rows_l Z h ik
    obtain_dep ⟨p, ip⟩ := nd_top_limit_move_l Z h lim hi
    exact (cone.elementary i f c X R hf ic mx.1).ordinal_l Z h.tree.omega source.transitive target.transitive
      mx mn xy (ord.mem ((read hf xy ip (payload p ip)).mpr hy)))
  obtain_dep ⟨i, hi⟩ := lim.2.1
  obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨c, X, R, _, L, F, _, ic, mx, source, _, _, below, _, payload⟩ := nd_top_stage_rows_l Z h ik
  obtain_dep ⟨p, ip⟩ := nd_top_limit_move_l Z h lim hi
  have cr := critical i κ f c X R ik hf ic mx source.transitive source.cardinal_mem
  exact ⟨Λ, ordinal, (read hf cr.image ip (payload p ip)).mp below, sub,
    fun _ _ _ _ _ _ _ _ => read⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private def Nd_top_limit_length_read_d (P E Λ : M.Domain) : Prop :=
  ∀ i f x y p κ L F, Rd_entry_d i f P → Rd_entry_d x y f → Rd_entry_d i p E →
    It_payload_d p κ L F → (M.mem x L ↔ M.mem y Λ)

private theoremₛ nd_top_support_in_l {ω ν J N W Λ n a}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (sub : M.MemberSubset Λ N)
    (hn : M.mem n ω) (ha : Fn0_d n Λ a) : M.mem a N :=
  sc_finite_function_l (ZF.modelsKP Z) source.omega source.transitive (source.algebra_l (ZF.modelsKP Z)).pair
    (source.algebra_l (ZF.modelsKP Z)).union source.omega_mem sub hn ha

private theoremₛ nd_top_bounded_function_read_l {c X R n a}
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X) (nX : M.mem n X) (aX : M.mem a X) :
    let U := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1
    let ρ : Env U 2 := ⟨Fin.cases ⟨a, aX⟩ (fun _ => ⟨n, nX⟩), fun _ => ⟨n, nX⟩⟩
    Formula.satisfies ρ (.existsE (fn0_m (.bound 2) .newest (.bound 1))) ↔
      ∃ B, M.mem B X ∧ Fn0_d n B a := by
  let U := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1
  let ρ : Env U 2 := ⟨Fin.cases ⟨a, aX⟩ (fun _ => ⟨n, nX⟩), fun _ => ⟨n, nX⟩⟩
  change Formula.satisfies ρ (.existsE (fn0_m (.bound 2) .newest (.bound 1))) ↔ _
  rw [Formula.satisfies_exists_iff]
  have test (B : U.Domain) : Formula.satisfies (ρ.push B) (fn0_m (.bound 2) .newest (.bound 1)) ↔
      Fn0_d n B.val a := by
    exact (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) mx tx (fn0_delta_l ..) (ρ.push B)).trans (fn0_sat_l Z.1 ..)
  exact ⟨fun ⟨B, hB⟩ => ⟨B.val, B.property, (test B).mp hB⟩,
    fun ⟨B, BX, hB⟩ => ⟨⟨B, BX⟩, (test ⟨B, BX⟩).mpr hB⟩⟩

/-- 有限支撑的长度可由逐坐标读取搬运。域内的每个自然数在同一规范入腿上固定。 -/
private theoremₛ nd_top_support_map_l {ω κ J₀ c X R ν J d N W f n L Λ a b}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J₀ X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (leg : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N f)
    (read : ∀ x y, Rd_entry_d x y f → (M.mem x L ↔ M.mem y Λ))
    (hn : M.mem n ω) (ab : Rd_entry_d a b f) : Fn0_d n L a ↔ Fn0_d n Λ b := by
  have hw := source.omega
  have tx := source.transitive
  have tn := target.transitive
  have natural := leg.natural_l Z hw tx tn mx mn source.omega_mem
  have nn := natural n hn
  have aX := leg.1.1.input_mem_of_pairMember ab
  have bN := leg.1.1.output_mem_of_pairMember ab
  have entry {i x y} (hi : M.mem i n) (xy : Rd_entry_d x y f) :=
    leg.entry_l Z hw tx tn mx mn (natural i (hw.transitive (ZF.modelsKP Z) n hn i hi)) xy ab
  constructor
  · intro ha
    obtain_dep ⟨D, dX, bounds⟩ := (source.algebra_l (ZF.modelsKP Z)).envelope_l aX
    obtain_dep ⟨E, _, de⟩ := leg.1.1.2.2 D dX
    have hb := (leg.function_l Z hw tx tn mx mn nn de ab).mp
      (ha.retarget_l (fun i x ix => (bounds i x ix).2))
    refine hb.retarget_l (fun i y iy => ?_)
    have hi := (hb.bound_l iy).1
    obtain_dep ⟨x, hx, ix⟩ := ha.2.1 i hi
    obtain_dep ⟨y', _, xy⟩ := leg.1.1.2.2 x (rd_entry_transitive_l tx aX ix).2
    have eq := (fn0_function_l (ZF.modelsKP Z) hb).1.2 i y' y ((entry hi xy).mp ix) iy
    exact (read x y (eq ▸ xy)).mp hx
  · intro hb
    obtain_dep ⟨E, eN, bounds⟩ := (target.algebra_l (ZF.modelsKP Z)).envelope_l bN
    let ψ : Formula 1 2 := .existsE (fn0_m (.bound 2) .newest (.bound 1))
    have closed : ψ.FreeClosed := by
      change (fn0_m (.bound 2) .newest (.bound 1) : Formula 1 3).FreeClosed
      exact fn0_m_freeClosed _ _ _ rfl rfl rfl
    have move := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 mn.1 leg ψ closed
      ⟨Fin.cases ⟨a, aX⟩ (fun _ => ⟨n, leg.1.1.input_mem_of_pairMember nn⟩),
        fun _ => ⟨n, leg.1.1.input_mem_of_pairMember nn⟩⟩
      ⟨Fin.cases ⟨b, bN⟩ (fun _ => ⟨n, leg.1.1.output_mem_of_pairMember nn⟩),
        fun _ => ⟨n, leg.1.1.output_mem_of_pairMember nn⟩⟩
      (Fin.cases ab (fun _ => nn))
    have src := nd_top_bounded_function_read_l Z mx tx (leg.1.1.input_mem_of_pairMember nn) aX
    have dst := nd_top_bounded_function_read_l Z mn tn (leg.1.1.output_mem_of_pairMember nn) bN
    have dstSat := dst.mpr ⟨E, eN, hb.retarget_l (fun i y iy => (bounds i y iy).2)⟩
    have sourceSat := move.mpr (by simpa only [ψ] using dstSat)
    obtain_dep ⟨D, _, ha⟩ := src.mp (by simpa only [ψ] using sourceSat)
    refine ha.retarget_l (fun i x ix => ?_)
    obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x (rd_entry_transitive_l tx aX ix).2
    exact (read x y xy).mpr (hb.bound_l ((entry (ha.bound_l ix).1 xy).mp ix)).2

private theoremₛ nd_top_limit_row_map_l {ω κ J₀ c X R ν J d N W E P A i f L F A₀ a₀ a u U}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J₀ X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (leg : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N f)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A))
    (hf : Rd_entry_d i f P) (hasMove : ∃ p, Rd_entry_d i p E)
    (payload : ∀ p, Rd_entry_d i p E → It_payload_d p κ L F)
    (family : Em_source_d ω κ L X F) (trace : Nd_top_predicate_d X F A₀)
    (aa : Rd_entry_d a₀ a f) (au : Rd_entry_d a₀ u F) (row : Nd_top_limit_row_d N A a U) :
    ∀ B₀ B, Rd_entry_d B₀ B f → (M.mem B U ↔ M.mem B₀ u) := by
  intro B₀ B bb
  obtain_dep ⟨p, pX, pair⟩ := source.kpair_l Z (leg.1.1.input_mem_of_pairMember aa)
    (leg.1.1.input_mem_of_pairMember bb)
  obtain_dep ⟨q, _, pq⟩ := leg.1.1.2.2 p pX
  have image := (leg.kpair_l Z source.omega source.transitive target.transitive mx mn pq aa bb).mp pair
  have accepted := nd_top_stage_accept_read_l hasMove trace payload pX
  have test := nd_top_predicate_test_l family trace pair pX au
  exact (row.read_l Z (leg.1.1.output_mem_of_pairMember bb) image).trans
    ((stable i f p q hf pq).symm.trans (accepted.trans test))

private theoremₛ nd_top_limit_long_stage_l {ω c₀ α T Q G E C d N W P ν J A Λ a U n D i f a₀}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (critical : ∀ i κ f c X R, Rd_entry_d i κ C → Rd_entry_d i f P → Rd_entry_d i c Q →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem κ X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A))
    (length : Nd_top_limit_length_read_d P E Λ)
    (row : Nd_top_limit_row_d N A a U) (hn : M.mem n ω) (ha : Fn0_d n Λ a)
    (space : Ep_space_d ν n D) (hf : Rd_entry_d i f P) (aa : Rd_entry_d a₀ a f) :
    ∃ c X R D₀ u, Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.TransitiveSet X ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N f ∧
      Rd_entry_d D₀ D f ∧ Sf_ultra_d X D₀ u ∧
      ∀ B₀ B, Rd_entry_d B₀ B f → (M.mem B U ↔ M.mem B₀ u) := by
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨c, X, R, J₀, L, F, A₀, ic, mx, source, family, _, _, trace, payload⟩ :=
    nd_top_stage_rows_l Z h ik
  obtain_dep ⟨p, ip⟩ := nd_top_limit_move_l Z h lim hi
  have leg := cone.elementary i f c X R hf ic mx.1
  have cr := critical i κ f c X R ik hf ic mx source.transitive source.cardinal_mem
  have nn := leg.natural_l Z source.omega source.transitive target.transitive mx mn source.omega_mem n hn
  have support := (nd_top_support_map_l Z source target mx mn leg
    (fun x y xy => length i f x y p κ L F hf xy ip (payload p ip)) hn aa).mpr ha
  obtain_dep ⟨u, au⟩ := family.total n a₀ hn support
  obtain_dep ⟨D₀, _, space₀⟩ := source.space_l Z hn
  have dd := (nd_top_space_native_l Z source mx hn space₀).image_unique_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mx.1 mn.1 leg
    (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) mn.1 mn.2 target.transitive Z.1) cr.image nn (nd_top_space_native_l Z target mn hn space)
  exact ⟨c, X, R, D₀, u, mx, source.transitive, leg, dd, family.at_l Z.1 au support space₀,
    nd_top_limit_row_map_l Z source target mx mn leg stable hf ⟨p, ip⟩ payload family trace aa au row⟩

private theoremₛ nd_top_limit_long_ultra_l {ω c₀ α T Q G E C d N W P ν J A Λ a U n D}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (critical : ∀ i κ f c X R, Rd_entry_d i κ C → Rd_entry_d i f P → Rd_entry_d i c Q →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem κ X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A))
    (length : Nd_top_limit_length_read_d P E Λ) (sub : M.MemberSubset Λ N)
    (row : Nd_top_limit_row_d N A a U) (hn : M.mem n ω) (ha : Fn0_d n Λ a)
    (space : Ep_space_d ν n D) : Sf_ultra_d N D U := by
  have aN := nd_top_support_in_l Z target sub hn ha
  have hw := h.tree.omega
  have tn := target.transitive
  have owned {B} (hBU : M.mem B U) := ((row B).mp hBU).1
  have stage {i f a₀} (hf : Rd_entry_d i f P) (aa : Rd_entry_d a₀ a f) :=
    nd_top_limit_long_stage_l Z h lim cone mn target critical stable length row hn ha space hf aa
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro B hBU
    let params : Fin 2 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨a, aN⟩ (fun _ => ⟨B, owned hBU⟩)
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have bb : Rd_entry_d (v 1) B f := values 1
    obtain_dep ⟨_, _, _, D₀, u, mx, tx, leg, dd, ultra, test⟩ := stage hf (values 0)
    exact (leg.subset_l Z hw tx tn mx mn bb dd).mp (ultra.base.bounds _ ((test _ _ bb).mp hBU))
  · obtain_dep ⟨i, f, a₀, hf, aa⟩ := cone.cover a aN
    obtain_dep ⟨_, _, _, D₀, u, _, _, _, dd, ultra, test⟩ := stage hf aa
    exact (test D₀ D dd).mpr ultra.base.top
  · intro B C hBU hCU
    let φ : Delta0UnarySchema 1 :=
      { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
    let ρ : Env M 1 := ⟨fun _ => C, fun _ => C⟩
    obtain_dep ⟨V, vN, read⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw tn mn target.theory φ.toUnarySchema
      φ.delta0 ρ (fun _ => owned hCU) (owned hBU)
    have inter x : M.mem x V ↔ M.mem x B ∧ M.mem x C := by
      have parameter : (ρ.push x).bound 1 = C := Term.eval_bound_one_push (depth := 0) ρ x
      simpa only [φ, schema_eval, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
        Term.eval_bound, parameter] using read x
    let params : Fin 4 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨a, aN⟩ (Fin.cases ⟨B, owned hBU⟩ (Fin.cases ⟨C, owned hCU⟩ (fun _ => ⟨V, vN⟩)))
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have bb : Rd_entry_d (v 1) B f := values 1
    have cc : Rd_entry_d (v 2) C f := values 2
    have vv : Rd_entry_d (v 3) V f := values 3
    obtain_dep ⟨_, X, _, D₀, u, mx, tx, leg, dd, ultra, test⟩ := stage hf (values 0)
    have b := (test _ _ bb).mp hBU
    have c := (test _ _ cc).mp hCU
    obtain_dep ⟨W₀, wU, wb, wc⟩ := ultra.base.meet _ _ b c
    have vb : M.MemberSubset V B := fun x hx => ((inter x).mp hx).1
    have vc : M.MemberSubset V C := fun x hx => ((inter x).mp hx).2
    have inner : M.MemberSubset W₀ (v 3) := by
      intro x hx
      obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x
        (tx _ (leg.1.1.input_mem_of_pairMember bb) x (wb x hx))
      apply (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy vv).mpr
      exact (inter y).mpr ⟨(leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy bb).mp (wb x hx),
        (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy cc).mp (wc x hx)⟩
    have vd := (leg.subset_l Z hw tx tn mx mn vv bb).mpr vb
    have yes := ultra.upward W₀ (v 3) wU (leg.1.1.input_mem_of_pairMember vv)
      (fun x hx => ultra.base.bounds _ b x (vd x hx)) inner
    exact ⟨V, (test _ _ vv).mpr yes, vb, vc⟩
  · intro B hBU
    let params : Fin 2 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨a, aN⟩ (fun _ => ⟨B, owned hBU⟩)
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have bb : Rd_entry_d (v 1) B f := values 1
    obtain_dep ⟨_, X, _, _, u, mx, tx, leg, _, ultra, test⟩ := stage hf (values 0)
    obtain_dep ⟨x, hx⟩ := ultra.proper _ ((test _ _ bb).mp hBU)
    obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x (tx _ (leg.1.1.input_mem_of_pairMember bb) x hx)
    exact ⟨y, (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy bb).mp hx⟩
  · intro B C hBU hCN hCD hBC
    let params : Fin 3 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨a, aN⟩ (Fin.cases ⟨B, owned hBU⟩ (fun _ => ⟨C, hCN⟩))
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have bb : Rd_entry_d (v 1) B f := values 1
    have cc : Rd_entry_d (v 2) C f := values 2
    obtain_dep ⟨_, _, _, D₀, u, mx, tx, leg, dd, ultra, test⟩ := stage hf (values 0)
    exact (test _ _ cc).mpr (ultra.upward _ _ ((test _ _ bb).mp hBU)
      (leg.1.1.input_mem_of_pairMember cc) ((leg.subset_l Z hw tx tn mx mn cc dd).mpr hCD)
      ((leg.subset_l Z hw tx tn mx mn bb cc).mpr hBC))
  · intro B C hBN hBD hCN complement
    let params : Fin 3 → {x : M.Domain // M.mem x N} :=
      Fin.cases ⟨a, aN⟩ (Fin.cases ⟨B, hBN⟩ (fun _ => ⟨C, hCN⟩))
    obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
    have bb : Rd_entry_d (v 1) B f := values 1
    have cc : Rd_entry_d (v 2) C f := values 2
    obtain_dep ⟨_, X, _, D₀, u, mx, tx, leg, dd, ultra, test⟩ := stage hf (values 0)
    have pulled x : M.mem x (v 2) ↔ M.mem x D₀ ∧ ¬ M.mem x (v 1) := by
      have fromImage (hx : M.mem x X) : M.mem x (v 2) ↔ M.mem x D₀ ∧ ¬ M.mem x (v 1) := by
        obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x hx
        exact (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy cc).trans ((complement y).trans
          (and_congr (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy dd).symm (not_congr (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn xy bb).symm)))
      exact ⟨fun hx => (fromImage (tx _ (leg.1.1.input_mem_of_pairMember cc) x hx)).mp hx,
        fun hx => (fromImage (tx _ (leg.1.1.input_mem_of_pairMember dd) x hx.1)).mpr hx⟩
    exact (ultra.decides _ _ (leg.1.1.input_mem_of_pairMember bb)
      ((leg.subset_l Z hw tx tn mx mn bb dd).mpr hBD)
      (leg.1.1.input_mem_of_pairMember cc) pulled).imp (test _ _ bb).mpr (test _ _ cc).mpr


private theoremₛ nd_top_stage_coherent_l {ω c₀ α T Q G E C i κ c X R L F}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (ik : Rd_entry_d i κ C) (ic : Rd_entry_d i c Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (payload : ∀ p, Rd_entry_d i p E → It_payload_d p κ L F) :
    Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F := by
  have hi := (h.criticals.1.2.2 i).mpr ⟨κ, ik⟩
  obtain_dep ⟨p, ip⟩ := nd_top_limit_move_l Z h lim hi
  obtain_dep ⟨j, hj, succ⟩ := (h.tree.move_domain i).mp ⟨p, ip⟩
  obtain_dep ⟨d, jd⟩ := (h.tree.diagram.model_domain j).mp hj
  have below := h.linear.forward_l h.tree.diagram.order hi hj (Or.inr succ.predecessor_mem)
  obtain_dep ⟨g, edge⟩ := h.tree.diagram.map_l Z below
  obtain_dep ⟨_, L₀, F₀, q, iq, pay, _, _, coherent, _, _, _, _, _, _⟩ :=
    h.top i j κ c d X R g succ ik ic jd mx edge
  have eq := pay.unique_l (payload q iq)
  have eL := eq.2.1
  have eF := eq.2.2
  exact eL ▸ eF ▸ coherent

private theoremₛ nd_top_pull_image_l {ω c X R d N W f m n κ ν q₀ q A₀ A B₀ B D₀ D}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (tn : M.TransitiveSet N)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (leg : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N f)
    (mm : Rd_entry_d m m f) (nn : Rd_entry_d n n f) (kν : Rd_entry_d κ ν f)
    (qq : Rd_entry_d q₀ q f) (aa : Rd_entry_d A₀ A f) (bb : Rd_entry_d B₀ B f)
    (dd : Rd_entry_d D₀ D f) (space₀ : Ep_space_d κ n D₀) (space : Ep_space_d ν n D)
    (pull : Es_pull_d m n κ q₀ A₀ B₀) : Es_pull_d m n ν q A B := by
  let ψ : Formula 1 7 := .conj (Formula.subset (.bound 1) .newest)
    (Formula.forallMem .newest (.iff (.mem .newest (.bound 2)) (Formula.existsMem (.bound 3)
      (cp0_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 1) .newest))))
  let env (D B A q k : M.Domain) : Env M 7 :=
    ⟨Fin.cases D (Fin.cases B (Fin.cases A (Fin.cases q (Fin.cases k (Fin.cases n (fun _ => m)))))),
      fun _ => m⟩
  have reads (D B A q k : M.Domain) : Formula.satisfies (env D B A q k) ψ ↔
      M.MemberSubset B D ∧ ∀ s, M.mem s D → (M.mem s B ↔ ∃ t, M.mem t A ∧ Cp0_d m n k q s t) := by
    simp only [ψ, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff, cp0_sat_l Z.1] <;> rfl
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx tn mx mn leg ψ
    (by simp -implicitDefEqProofs [ψ, Definitional.Formula.FreeClosed])
    (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (cp0_delta_l ..)))))
    (env D₀ B₀ A₀ q₀ κ) (env D B A q ν)
    (Fin.cases dd (Fin.cases bb (Fin.cases aa (Fin.cases qq (Fin.cases kν (Fin.cases nn (fun _ => mm)))))))
  have localPull := (reads D B A q ν).mp (moved.mp ((reads D₀ B₀ A₀ q₀ κ).mpr
    ⟨fun s hs => (space₀ s).mpr ((pull s).mp hs).1,
      fun s hs => (pull s).trans (and_iff_right ((space₀ s).mp hs))⟩))
  exact fun s => ⟨fun hs => ⟨(space s).mp (localPull.1 s hs), (localPull.2 s (localPull.1 s hs)).mp hs⟩,
    fun ⟨hs, ht⟩ => (localPull.2 s ((space s).mpr hs)).mpr ht⟩

private theoremₛ nd_top_limit_long_coherence_l {ω c₀ α T Q G E C d N W P ν J A Λ F}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (critical : ∀ i κ f c X R, Rd_entry_d i κ C → Rd_entry_d i f P → Rd_entry_d i c Q →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem κ X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A))
    (length : Nd_top_limit_length_read_d P E Λ) (sub : M.MemberSubset Λ N)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U) :
    Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F := by
  intro m n q a b U V B hm hn bN hq ha hb av bu hB
  have hw := h.tree.omega
  have tn := target.transitive
  have nN := tn ω target.omega_mem n hn
  have qN := nd_top_support_in_l Z target (tn n nN) hm hq
  have aN := nd_top_support_in_l Z target sub hn ha
  have sN := nd_top_support_in_l Z target sub hm hb.1
  let params : Fin 4 → {x : M.Domain // M.mem x N} :=
    Fin.cases ⟨q, qN⟩ (Fin.cases ⟨a, aN⟩ (Fin.cases ⟨b, sN⟩ (fun _ => ⟨B, bN⟩)))
  obtain_dep ⟨i, f, v, hf, values⟩ := nd_top_limit_finite_l Z h lim cone params
  have qq : Rd_entry_d (v 0) q f := values 0
  have aa : Rd_entry_d (v 1) a f := values 1
  have bb : Rd_entry_d (v 2) b f := values 2
  have BB : Rd_entry_d (v 3) B f := values 3
  have hi := (cone.domain i).mpr ⟨f, hf⟩
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨c, X, R, J₀, L, F₀, A₀, ic, mx, source, family, _, _, trace, payload⟩ :=
    nd_top_stage_rows_l Z h ik
  obtain_dep ⟨p, ip⟩ := nd_top_limit_move_l Z h lim hi
  have tx := source.transitive
  have leg := cone.elementary i f c X R hf ic mx.1
  have criticalImage := (critical i κ f c X R ik hf ic mx tx source.cardinal_mem).image
  have natural := leg.natural_l Z hw tx tn mx mn source.omega_mem
  have mm := natural m hm
  have nn := natural n hn
  have read {x y} (xy : Rd_entry_d x y f) :=
    length i f x y p κ L F₀ hf xy ip (payload p ip)
  have hq₀ := (leg.function_l Z hw tx tn mx mn mm nn qq).mpr hq
  have ha₀ := (nd_top_support_map_l Z source target mx mn leg (fun _ _ xy => read xy) hn aa).mpr ha
  have hb₀ := (nd_top_support_map_l Z source target mx mn leg (fun _ _ xy => read xy) hm bb).mpr hb.1
  have comp₀ : Cp0_d m n L (v 0) (v 1) (v 2) := by
    refine ⟨hb₀, ?_⟩
    intro r hr
    obtain_dep ⟨s, hs, rs⟩ := hq₀.2.1 r hr
    obtain_dep ⟨x, hx, sx⟩ := ha₀.2.1 s hs
    have rr := natural r (hw.transitive (ZF.modelsKP Z) m hm r hr)
    have ss := natural s (hw.transitive (ZF.modelsKP Z) n hn s hs)
    obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x (rd_entry_transitive_l tx (leg.1.1.input_mem_of_pairMember aa) sx).2
    have cq := (leg.entry_l Z hw tx tn mx mn rr ss qq).mp rs
    have ay := (leg.entry_l Z hw tx tn mx mn ss xy aa).mp sx
    have by₀ := (hb.value_l hq ha cq).mpr ay
    exact ⟨s, hs, x, hx, rs, sx, (leg.entry_l Z hw tx tn mx mn rr xy bb).mpr by₀⟩
  obtain_dep ⟨V₀, av₀⟩ := family.total n (v 1) hn ha₀
  obtain_dep ⟨U₀, bu₀⟩ := family.total m (v 2) hm hb₀
  obtain_dep ⟨Dₘ, _, spaceₘ⟩ := source.space_l Z hm
  obtain_dep ⟨Dₙ, dX, spaceₙ⟩ := source.space_l Z hn
  obtain_dep ⟨Eₘ, _, spaceₘ'⟩ := target.space_l Z hm
  obtain_dep ⟨Eₙ, _, spaceₙ'⟩ := target.space_l Z hn
  have ext := smem_ext_l (kp_pair_l (ZF.modelsKP Z)) mn.1 mn.2 tn Z.1
  have dm := (nd_top_space_native_l Z source mx hm spaceₘ).image_unique_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 mn.1 leg
    ext criticalImage mm (nd_top_space_native_l Z target mn hm spaceₘ')
  have dn := (nd_top_space_native_l Z source mx hn spaceₙ).image_unique_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 mn.1 leg
    ext criticalImage nn (nd_top_space_native_l Z target mn hn spaceₙ')
  have subB : M.MemberSubset (v 3) Dₘ := (leg.subset_l Z hw tx tn mx mn BB dm).mpr
    (fun t ht => (spaceₘ' t).mpr (hB t ht))
  have coherence := nd_top_stage_coherent_l Z h lim ik ic mx payload
  obtain_dep ⟨C₀, pull, same⟩ := coherence m n (v 0) (v 1) (v 2) U₀ V₀ (v 3) hm hn
    (leg.1.1.input_mem_of_pairMember BB) hq₀ ha₀ comp₀ av₀ bu₀ (fun t ht => (spaceₘ t).mp (subB t ht))
  obtain_dep ⟨t, tX, _, tt⟩ := source.projection_l Z hm hn hq₀ spaceₘ spaceₙ
  obtain_dep ⟨C₁, cX, pull₁⟩ := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx mx source.theory dX tX (leg.1.1.input_mem_of_pairMember BB)
  have eq : C₀ = C₁ := by
    apply Z.1.eq_of_same_members
    intro s
    rw [pull s, pull₁ s]
    exact ⟨fun ⟨hs, r, hr, coord⟩ =>
        ⟨(spaceₙ s).mpr hs, r, hr, (tt s r).mpr ⟨(spaceₙ s).mpr hs, coord⟩⟩,
      fun ⟨hs, r, hr, sr⟩ => ⟨(spaceₙ s).mp hs, r, hr, ((tt s r).mp sr).2⟩⟩
  subst C₀
  obtain_dep ⟨D, _, CD⟩ := leg.1.1.2.2 C₁ cX
  have readV := nd_top_limit_row_map_l Z source target mx mn leg stable hf ⟨p, ip⟩ payload family trace aa av₀
    (rows a V av) C₁ D CD
  have readU := nd_top_limit_row_map_l Z source target mx mn leg stable hf ⟨p, ip⟩ payload family trace bb bu₀
    (rows b U bu) (v 3) B BB
  exact ⟨D, nd_top_pull_image_l Z hw tx tn mx mn leg mm nn criticalImage qq BB CD dn spaceₙ spaceₙ' pull,
    readV.trans (same.trans readU.symm)⟩

private theoremₛ nd_top_limit_long_trace_l {ω c₀ α T Q G E C d N W P ν J A Λ F}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (subA : M.MemberSubset A N)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A))
    (length : Nd_top_limit_length_read_d P E Λ) (family : Em_source_d ω ν Λ N F)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U) :
    Nd_top_predicate_d N F A := by
  intro q
  constructor
  · intro yes
    have qN := subA q yes
    obtain_dep ⟨i, f, p, hf, pq⟩ := cone.cover q qN
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
    obtain_dep ⟨c, X, R, J₀, L, F₀, A₀, ic, mx, source, localFamily, _, _, trace, payload⟩ :=
      nd_top_stage_rows_l Z h ik
    obtain_dep ⟨v, iv⟩ := nd_top_limit_move_l Z h lim hi
    have leg := cone.elementary i f c X R hf ic mx.1
    have pX := leg.1.1.input_mem_of_pairMember pq
    have accepted := (stable i f p q hf pq).mpr yes
    obtain_dep ⟨_, a₀, B₀, u, pair, au, _⟩ := (trace p).mp
      ((nd_top_stage_accept_read_l ⟨v, iv⟩ trace payload pX).mp accepted)
    obtain_dep ⟨n, _, hn, ha₀, _, _⟩ := localFamily.measure a₀ u au
    have own := pair.mem_l M source.transitive pX
    obtain_dep ⟨a, _, aa⟩ := leg.1.1.2.2 a₀ own.1
    obtain_dep ⟨B, bN, bb⟩ := leg.1.1.2.2 B₀ own.2
    have tag := (leg.kpair_l Z h.tree.omega source.transitive target.transitive mx mn pq aa bb).mp pair
    have ha := (nd_top_support_map_l Z source target mx mn leg
      (fun x y xy => length i f x y v κ L F₀ hf xy iv (payload v iv)) hn aa).mp ha₀
    obtain_dep ⟨U, aU⟩ := family.total n a hn ha
    exact ⟨qN, a, B, U, tag, aU, ((rows a U aU).read_l Z bN tag).mpr yes⟩
  · rintro ⟨qN, a, B, U, pair, au, yes⟩
    exact ((rows a U au).read_l Z (pair.mem_l M target.transitive qN).2 pair).mp yes

private theoremₛ nd_top_limit_long_family_l {ω c₀ α T Q G E C d N W P ν J A Λ}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (critical : ∀ i κ f c X R, Rd_entry_d i κ C → Rd_entry_d i f P → Rd_entry_d i c Q →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.mem κ X → Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν)
    (subA : M.MemberSubset A N)
    (stable : ∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
      (Nd_top_stage_accept_d E i x ↔ M.mem y A))
    (length : Nd_top_limit_length_read_d P E Λ) (sub : M.MemberSubset Λ N) :
    ∃ F, Em_source_d ω ν Λ N F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F ∧ Nd_top_predicate_d N F A ∧
      (∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n Λ a) ∧
      ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U := by
  obtainₛ D, support := ⟪a ∈ N | ∃ n ∈ ω, Fn0_d(n, Λ, a)⟫
  obtainₛ V, _range, F, graph, spec := ⟪a ∈ D ↦ U | Nd_top_limit_row_d(N, A, a, U)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro a _
    obtainₛ U, read := ⟪B ∈ N | ∃ p ∈ A, kpair_sat_l(p, a, B)⟫
    exact ⟨U, read⟩
  case unique =>
    intro a _ U V hu hv
    exact Z.1.eq_of_same_members U V (fun B => (hu B).trans (hv B).symm)
  have domain a : (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n Λ a :=
    (graph.2.1 a).symm.trans ((support a).trans
      ⟨And.right, fun ⟨n, hn, ha⟩ => ⟨nd_top_support_in_l Z target sub hn ha, n, hn, ha⟩⟩)
  have rows a U (au : Rd_entry_d a U F) : Nd_top_limit_row_d N A a U := ((spec a U).mp au).2
  have family : Em_source_d ω ν Λ N F := by
    refine ⟨fun n a hn ha => (domain a).mpr ⟨n, hn, ha⟩, graph.1.2, ?_⟩
    intro a U au
    obtain_dep ⟨n, hn, ha⟩ := (domain a).mp ⟨U, au⟩
    obtain_dep ⟨D, _, space⟩ := target.space_l Z hn
    exact ⟨n, D, hn, ha, space, nd_top_limit_long_ultra_l Z h lim cone mn target critical stable
      length sub (rows a U au) hn ha space⟩
  exact ⟨F, family, nd_top_limit_long_coherence_l Z h lim cone mn target critical stable length sub rows,
    nd_top_limit_long_trace_l Z h lim cone mn target subA stable length family rows, domain, rows⟩

/-- 良基纯极限的完整主动谓词决定一个严格高于极限临界点的协调支撑族。 -/
theoremₛ Nd_top_predicate_history_d.well_founded_limit_long_family_l {ω c₀ α T Q G E C}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (wf : It_wf_branch_d Z ω α T Q G α) :
    ∃ d N W P ν J Λ A e V F, It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W ∧ M.IsOrdinal Λ ∧ M.mem ν Λ ∧
      M.MemberSubset Λ N ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) e N A V ∧
      (∀ y, M.mem y A ↔ M.mem y N ∧ Nd_top_limit_accept_d E P y) ∧
      Em_source_d ω ν Λ N F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F ∧ Nd_top_predicate_d N F A ∧
      (∀ i f x y p κ L F₀, Rd_entry_d i f P → Rd_entry_d x y f → Rd_entry_d i p E →
        It_payload_d p κ L F₀ → (M.mem x L ↔ M.mem y Λ)) ∧
      (∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n Λ a) ∧
      ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U := by
  obtain_dep ⟨b, L, X, p, H, R, q, c, Y, S, _, system, elem, quotient, model, well⟩ := wf
  obtain_dep ⟨i, hi⟩ := lim.2.1
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨c', X', R', _, _, _, _, ic, mx, source, _⟩ := nd_top_stage_rows_l Z h ik
  obtain_dep ⟨_, omegaSource⟩ := source.rebase_l source.omega_mem (fun _ hn => hn)
    (source.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP Z)) mx source.omega_mem source.below)
  obtain_dep ⟨d, N, W, P, _, _, cone, ready, mn, tn, _⟩ :=
    it_limit_model_l Z h.tree.diagram b.subset system elem quotient model well hi ic mx.1
      (it_source_mem_l Z mx omegaSource)
  obtain_dep ⟨ν, νN, cof, readν, critical⟩ := h.critical_sequence_l Z lim cone mn tn
  obtain_dep ⟨N', W', J₀, mn', target₀⟩ := ready.mem_l Z ⟨N, W, mn, tn⟩
  obtain_dep ⟨eqN, eqW⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mn'.1 mn.1
  subst N' W'
  have ωless : M.MemberSubset ω ν := fun n hn => (readν n).mpr ⟨i, κ, ik, source.below n hn⟩
  obtain_dep ⟨J, target⟩ := target₀.rebase_l νN ωless
    (sc_ordinal_small_l Z h.tree.omega tn mn target₀.theory νN cof.1.1)
  obtain_dep ⟨A, e, V, active, readA, stable⟩ := h.limit_predicate_l Z lim cone mn
  obtain_dep ⟨Λ, oΛ, νΛ, sub, length⟩ := h.limit_support_length_l Z lim cone mn target critical stable
  obtain_dep ⟨F, family, coherent, trace, domain, rows⟩ :=
    nd_top_limit_long_family_l Z h lim cone mn target critical active.2.1 stable length sub
  exact ⟨d, N, W, P, ν, J, Λ, A, e, V, F, cone, mn, cof, target, oΛ, νΛ, sub, active, readA,
    family, coherent, trace, length, domain, rows⟩

/-- 把极限原测度行施加到极限载体，得到下一实际超幂商。该同一商良基时，
传递坍塌给出下一阶段的实际超幂图和源证书。 -/
theoremₛ Nd_top_predicate_history_d.well_founded_limit_ultrapower_l {ω c₀ α T Q G E C}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (wf : It_wf_branch_d Z ω α T Q G α) :
    ∃ d N W P ν J Λ A F K₀ O Z₀ D p H R q b B S,
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W ∧
      M.IsOrdinal Λ ∧ M.mem ν Λ ∧ Nd_top_predicate_d N F A ∧
      Em_source_d ω ν Λ N F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F K₀ O Z₀ D p H R ∧ Di_limit_d D p H R q B S ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) b B S ∧ Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O D p H R ∧
      (Wf_rel_d B S → ∃ d' j, It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ F d d' j ∧ It_source_d Z ω d') := by
  obtain_dep ⟨d, N, W, P, ν, J, Λ, A, _, _, F, cone, mn, cof, target, oΛ, νΛ, _, _, _,
    family, coherent, trace, _, _, _⟩ := h.well_founded_limit_long_family_l Z lim wf
  obtain_dep ⟨K₀, O, Z₀, D, p, H, R, q, b, B, S, system, limit, model, elementary⟩ :=
    ep_ultrapower_l Z target family coherent
  refine ⟨d, N, W, P, ν, J, Λ, A, F, K₀, O, Z₀, D, p, H, R, q, b, B, S, cone, mn,
    cof, target, oΛ, νΛ, trace, family, coherent, system, limit, model, elementary, ?_⟩
  intro well
  exact it_ultra_exists_l Z mn ⟨K₀, O, Z₀, D, p, H, R, q, b, B, S, system, limit, model, well, elementary,
    ep_collapse_l Z target family system limit model elementary well⟩

end YesMetaZFC.SetTheory.LargeCardinal
