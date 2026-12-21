import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderTailCoherence

/-! # 行与原边相容的顶迭代前缀 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- An original stage and its active move. The bounded prefixes identify these
with their own model, critical, and move entries. -/
structure Nd_top_class_stage_d (ω : M.Domain) where
  code : M.Domain
  carrier : M.Domain
  relation : M.Domain
  critical : M.Domain
  support : M.Domain
  move : M.Domain
  model : Smem_d (kp_pair_l (ZF.modelsKP Z)) code carrier relation
  source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω critical support carrier relation

/-- Compatibility is tested on the original graphs inside each bounded initial segment.
The root supplies the native rank enumerations. -/
structure Nd_top_prefix_family_d (ω c₀ : M.Domain) where
  stage : {i : M.Domain // M.IsOrdinal i} → Nd_top_class_stage_d Z ω
  root : {i : M.Domain // M.IsOrdinal i}
  root_empty : ∀ x, ¬ M.mem x root.val
  root_sizes : Sc_rank_size_d (kp_pair_l (ZF.modelsKP Z)) (stage root).carrier (stage root).critical
  edge : M.Domain → M.Domain → M.Domain → Prop
  boundedPrefix : ∀ β : {i : M.Domain // M.IsOrdinal i}, ∃ α T Q G E C d N W P,
    M.mem β.val α ∧ M.IsLimitOrdinal α ∧ Nd_top_predicate_history_d Z ω c₀ α T Q G E C ∧
    It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W ∧ M.TransitiveSet N ∧
    (∀ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val α → Rd_entry_d i.val (stage i).code Q ∧
      Rd_entry_d i.val (stage i).critical C ∧ Rd_entry_d i.val (stage i).move E) ∧
    (∀ i j f, M.mem j α → (It_map_d G i j f ↔ edge i j f))

/-- Acceptance by the actual operation stored at the stage. -/
def Nd_top_class_stage_d.accepts {ω} (s : Nd_top_class_stage_d Z ω) (x : M.Domain) : Prop :=
  ∃ κ L F a B U, It_payload_d s.move κ L F ∧ KPair_d M x a B ∧ Rd_entry_d a U F ∧ M.mem B U

private theoremₛ nd_top_stage_accepts_l {ω c₀ α T Q G E i}
    (s : Nd_top_class_stage_d Z ω) (tree : It_tree_core_d Z ω c₀ α T Q G E)
    (row : Rd_entry_d i s.move E) (x : M.Domain) :
    Nd_top_stage_accept_d E i x ↔ s.accepts Z x := by
  constructor
  · intro accepted
    obtain_dep ⟨p, κ, L, F, a, B, U, ip, payload, query, au, bu⟩ := accepted
    have eq := tree.move_function.2 i p s.move ip row
    exact ⟨κ, L, F, a, B, U, eq ▸ payload, query, au, bu⟩
  · rintro ⟨κ, L, F, a, B, U, payload, query, au, bu⟩
    exact ⟨s.move, κ, L, F, a, B, U, row, payload, query, au, bu⟩

private theoremₛ nd_top_prefix_root_le_l {ω c₀} (h : Nd_top_prefix_family_d Z ω c₀) (i : {i : M.Domain // M.IsOrdinal i}) :
    h.root.val = i.val ∨ M.mem h.root.val i.val := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) h.root.property i.property with eq | lt | gt
  · exact Or.inl eq
  · exact Or.inr lt
  · exact (h.root_empty i.val gt).elim

private theoremₛ nd_top_prefix_rank_sizes_l {ω c₀} (h : Nd_top_prefix_family_d Z ω c₀) (i : {i : M.Domain // M.IsOrdinal i}) :
    Sc_rank_size_d (kp_pair_l (ZF.modelsKP Z)) (h.stage i).carrier (h.stage i).critical := by
  obtain_dep ⟨α, T, Q, G, E, C, d, N, W, P, hi, lim, old, _, _, _, stages, _⟩ := h.boundedPrefix i
  have hr : M.mem h.root.val α := (nd_top_prefix_root_le_l Z h i).elim
    (fun eq => eq.symm ▸ hi) (lim.1.transitive i.val hi h.root.val)
  obtain ⟨rc, rk, _⟩ := stages h.root hr
  obtain ⟨ic, ik, _⟩ := stages i hi
  let left := h.stage h.root
  let right := h.stage i
  let diagram := old.tree.diagram
  obtain_dep ⟨f, edge⟩ := diagram.map_l Z
    (old.linear.forward_l diagram.order hr hi (nd_top_prefix_root_le_l Z h i))
  have map := diagram.elementary h.root.val i.val f left.code left.carrier left.relation
    right.code right.carrier right.relation edge rc ic left.model.1 right.model.1
  exact (map.rank_size_l Z old.tree.omega left.source.transitive right.source.transitive
    left.model right.model (old.critical_image Z edge rk ik)).mp h.root_sizes

private theoremₛ nd_top_prefix_cut_exists_l {ω c₀} (h : Nd_top_prefix_family_d Z ω c₀) (i : {i : M.Domain // M.IsOrdinal i}) :
    ∃ U, Nd_rank_cut_d (h.stage i).carrier (h.stage i).critical U := by
  obtain_dep ⟨U, _, hu, rank, _, _⟩ := (nd_top_prefix_rank_sizes_l Z h i).level
  exact ⟨U, hu, rank⟩

/-- The cut of the original stage at its own critical point. -/
noncomputable def Nd_top_prefix_family_d.cut {ω c₀} (h : Nd_top_prefix_family_d Z ω c₀) (i : {i : M.Domain // M.IsOrdinal i}) :
    M.Domain := Classical.choose (nd_top_prefix_cut_exists_l Z h i)

theoremₛ Nd_top_prefix_family_d.cut_rank_l {ω c₀} (h : Nd_top_prefix_family_d Z ω c₀) (i : {i : M.Domain // M.IsOrdinal i}) :
    Nd_rank_cut_d (h.stage i).carrier (h.stage i).critical (h.cut Z i) :=
  Classical.choose_spec (nd_top_prefix_cut_exists_l Z h i)

theoremₛ Nd_top_prefix_family_d.cut_transitive_l {ω c₀} (h : Nd_top_prefix_family_d Z ω c₀) (i : {i : M.Domain // M.IsOrdinal i}) :
    M.TransitiveSet (h.cut Z i) :=
  (h.cut_rank_l Z i).hierarchy.transitive_l (h.stage i).source.transitive (h.cut_rank_l Z i).member

theoremₛ Nd_top_prefix_family_d.cut_nonempty_l {ω c₀} (h : Nd_top_prefix_family_d Z ω c₀) (i : {i : M.Domain // M.IsOrdinal i}) :
    Nonempty {x : M.Domain // M.mem x (h.cut Z i)} := by
  obtain_dep ⟨n, _, hn⟩ := (h.stage i).source.omega.1.1
  have cut := h.cut_rank_l Z i
  exact ⟨⟨n, cut.hierarchy.ordinal_subset_l Z (h.stage i).source.transitive cut.member n
    ((h.stage i).source.below n hn)⟩⟩

/-- A canonical leg of a longer actual initial segment witnesses that the stage
critical point is a limit ordinal. -/
theoremₛ Nd_top_prefix_family_d.stage_critical_limit_l {ω c₀} (h : Nd_top_prefix_family_d Z ω c₀) (i : {i : M.Domain // M.IsOrdinal i}) :
    M.IsLimitOrdinal (h.stage i).critical := by
  obtain_dep ⟨α, T, Q, G, E, C, d, N, W, P, hi, lim, old, cone, mn, tn, stages, _⟩ := h.boundedPrefix i
  obtain ⟨ic, ia, _⟩ := stages i hi
  let s := h.stage i
  let diagram := old.tree.diagram
  obtain_dep ⟨f, edge⟩ := diagram.map_l Z (diagram.order.refl i.val hi)
  exact (old.tail_ordinals_and_tests_l Z lim cone mn tn edge ia ia ic ic s.model s.model
    s.source s.source.transitive s.source.cardinal_mem).1

/-- The original root cut's cofinal strongness statement is carried to the
critical cut of every stage by the same map in the initial segment used for the rank histories. -/
theoremₛ Nd_top_prefix_family_d.cut_strongs_l {ω c₀ U} (h : Nd_top_prefix_family_d Z ω c₀)
    (rootCut : Nd_rank_cut_d (h.stage h.root).carrier (h.stage h.root).critical U)
    (strongs : Nd_cut_strongs_d U) (i : {i : M.Domain // M.IsOrdinal i}) : Nd_cut_strongs_d (h.cut Z i) := by
  obtain_dep ⟨α, T, Q, G, E, C, d, N, W, P, hi, lim, old, _, _, _, stages, _⟩ := h.boundedPrefix i
  have hr : M.mem h.root.val α := (nd_top_prefix_root_le_l Z h i).elim
    (fun eq => eq.symm ▸ hi) (lim.1.transitive i.val hi h.root.val)
  obtain ⟨rc, rk, _⟩ := stages h.root hr
  obtain ⟨ic, ik, _⟩ := stages i hi
  let left := h.stage h.root
  let right := h.stage i
  let diagram := old.tree.diagram
  obtain_dep ⟨f, edge⟩ := diagram.map_l Z
    (old.linear.forward_l diagram.order hr hi (nd_top_prefix_root_le_l Z h i))
  have map := diagram.elementary h.root.val i.val f left.code left.carrier left.relation
    right.code right.carrier right.relation edge rc ic left.model.1 right.model.1
  have tx := left.source.transitive
  have ty := right.source.transitive
  obtain_dep ⟨V, cut, uv⟩ := rootCut.image_l Z old.tree.omega tx ty left.model right.model map
    (old.critical_image Z edge rk ik)
  have identified := cut.hierarchy.unique_l Z ty cut.member
    (h.cut_rank_l Z i).member (h.cut_rank_l Z i).hierarchy
  exact identified ▸ rootCut.strongs_image_l Z cut old.tree.omega tx ty left.model right.model map uv strongs

/-- The cut graph and the active tests are recovered from the same edge of a
single actual initial segment containing the two stages. -/
theoremₛ Nd_top_prefix_family_d.edge_cut_l {ω c₀} (h : Nd_top_prefix_family_d Z ω c₀)
    (i j : {i : M.Domain // M.IsOrdinal i}) (ij : i.val = j.val ∨ M.mem i.val j.val) :
    ∃ f, h.edge i.val j.val f ∧ Rd_entry_d (h.stage i).critical (h.stage j).critical f ∧
      (M.mem i.val j.val → M.mem (h.stage i).critical (h.stage j).critical) ∧
      ∃ sub : M.MemberSubset (h.cut Z i) (h.cut Z j),
      Rd_entry_d (h.cut Z i) (h.cut Z j) f ∧
      (∀ x y, M.mem x (h.cut Z i) → (Rd_entry_d x y f ↔ x = y)) ∧
      (∀ x, M.mem x (h.cut Z i) → ((h.stage i).accepts Z x ↔ (h.stage j).accepts Z x)) ∧
      Pe_d (M := rt_model_l (h.cut Z i) (h.cut_nonempty_l Z i))
        (N := rt_model_l (h.cut Z j) (h.cut_nonempty_l Z j))
        (fun x => ⟨x.val, sub x.val x.property⟩) := by
  obtain_dep ⟨α, T, Q, G, E, C, d, N, W, P, hj, lim, old, cone, mn, tn, stages, edges⟩ := h.boundedPrefix j
  have hi : M.mem i.val α := ij.elim (fun eq => eq.symm ▸ hj) (lim.1.transitive j.val hj i.val)
  obtain ⟨ic, ia, ip⟩ := stages i hi
  obtain ⟨jd, jb, jp⟩ := stages j hj
  let left := h.stage i
  let right := h.stage j
  let diagram := old.tree.diagram
  obtain_dep ⟨f, edge⟩ := diagram.map_l Z (old.linear.forward_l diagram.order hi hj ij)
  obtain_dep ⟨sub, uv, rows, tests, elem⟩ := old.tail_cut_l Z lim cone mn tn edge ia jb ic jd
    left.model right.model left.source right.source.transitive right.source.cardinal_mem
    (h.cut_rank_l Z i) (h.cut_rank_l Z j) (nd_top_prefix_rank_sizes_l Z h i)
  obtain_dep ⟨_, _, cofinal, _, _⟩ := old.critical_sequence_l Z lim cone mn tn
  have rise (lt : M.mem i.val j.val) :=
    cofinal.isIncreasing.2 i.val hi j.val hj lt left.critical right.critical ia jb
  refine ⟨f, (edges i.val j.val f hj).mp edge, old.critical_image Z edge ia jb, rise, sub, uv, rows, ?_,
    elem (h.cut_nonempty_l Z i) (h.cut_nonempty_l Z j)⟩
  intro x hx
  exact (nd_top_stage_accepts_l Z left old.tree ip x).symm.trans
    ((tests x hx).trans (nd_top_stage_accepts_l Z right old.tree jp x))

/-- At an actual bounded limit, the original cone's critical cut is the
union of its earlier critical cuts. Its canonical legs give the inclusions
and read back the tests of the same limit predicate. -/
theoremₛ Nd_top_prefix_family_d.prefix_cut_l
    {ω c₀ α T Q G E C d N W P} (h : Nd_top_prefix_family_d Z ω c₀)
    (lim : M.IsLimitOrdinal α) (old : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (stages : ∀ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val α → Rd_entry_d i.val (h.stage i).code Q ∧
      Rd_entry_d i.val (h.stage i).critical C ∧ Rd_entry_d i.val (h.stage i).move E) :
    ∃ ν V A e H,
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Nd_rank_cut_d N ν V ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) e N A H ∧
      (∀ x, M.mem x V ↔ ∃ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val α ∧ M.mem x (h.cut Z i)) ∧
      ∀ (i : {i : M.Domain // M.IsOrdinal i}), M.mem i.val α → ∀ f, Rd_entry_d i.val f P →
        Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) (h.stage i).carrier f (h.stage i).critical ν ∧ Rd_entry_d (h.cut Z i) V f ∧
        ∃ sub : M.MemberSubset (h.cut Z i) V,
          (∀ x y, M.mem x (h.cut Z i) → (Rd_entry_d x y f ↔ x = y)) ∧
          (∀ x, M.mem x (h.cut Z i) → ((h.stage i).accepts Z x ↔ M.mem x A)) ∧
          ∀ nv : Nonempty {x : M.Domain // M.mem x V},
            Pe_d (M := rt_model_l (h.cut Z i) (h.cut_nonempty_l Z i)) (N := rt_model_l V nv)
              (fun x => ⟨x.val, sub x.val x.property⟩) := by
  obtain_dep ⟨ν, _, cofinal, _, critical⟩ := old.critical_sequence_l Z lim cone mn tn
  obtain_dep ⟨A, e, H, marked, _, queries⟩ := old.limit_predicate_l Z lim cone mn
  have map (i : {i : M.Domain // M.IsOrdinal i}) (hi : M.mem i.val α) (f : M.Domain) (hf : Rd_entry_d i.val f P) :
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω (h.stage i).code d (h.stage i).carrier N f :=
    cone.elementary i.val f (h.stage i).code (h.stage i).carrier (h.stage i).relation
      hf (stages i hi).1 (h.stage i).model.1
  have crit (i : {i : M.Domain // M.IsOrdinal i}) (hi : M.mem i.val α) (f : M.Domain) (hf : Rd_entry_d i.val f P) :
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) (h.stage i).carrier f (h.stage i).critical ν := by
    let s := h.stage i
    exact critical i.val s.critical f s.code s.carrier s.relation (stages i hi).2.1 hf
      (stages i hi).1 s.model s.source.transitive s.source.cardinal_mem
  obtain_dep ⟨a, ha⟩ := lim.2.1
  let first : {i : M.Domain // M.IsOrdinal i} := ⟨a, lim.1.mem ha⟩
  obtain_dep ⟨r, hr⟩ := (cone.domain a).mp ha
  obtain_dep ⟨V, cut, _⟩ := (h.cut_rank_l Z first).image_l Z old.tree.omega
    (h.stage first).source.transitive tn (h.stage first).model mn (map first ha r hr) (crit first ha r hr).image
  have read (i : {i : M.Domain // M.IsOrdinal i}) (hi : M.mem i.val α) (f : M.Domain) (hf : Rd_entry_d i.val f P) :
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) (h.stage i).carrier f (h.stage i).critical ν ∧ Rd_entry_d (h.cut Z i) V f ∧
      ∃ sub : M.MemberSubset (h.cut Z i) V,
        (∀ x y, M.mem x (h.cut Z i) → (Rd_entry_d x y f ↔ x = y)) ∧
        (∀ x, M.mem x (h.cut Z i) → ((h.stage i).accepts Z x ↔ M.mem x A)) ∧
        ∀ nv : Nonempty {x : M.Domain // M.mem x V},
          Pe_d (M := rt_model_l (h.cut Z i) (h.cut_nonempty_l Z i)) (N := rt_model_l V nv)
            (fun x => ⟨x.val, sub x.val x.property⟩) := by
    let s := h.stage i
    have left := h.cut_rank_l Z i
    have point := crit i hi f hf
    have leg := map i hi f hf
    obtain_dep ⟨V', cut', uv⟩ := left.image_l Z old.tree.omega s.source.transitive tn s.model mn leg point.image
    have same := cut'.hierarchy.unique_l Z tn cut'.member cut.member cut.hierarchy
    have uV : Rd_entry_d (h.cut Z i) V f := same ▸ uv
    obtain_dep ⟨sub, graph, elem⟩ := left.tail_inclusion_l Z cut s.source (h.stage_critical_limit_l Z i)
      (nd_top_prefix_rank_sizes_l Z h i) tn s.model mn leg uV point.fixed
    refine ⟨point, uV, sub, graph, ?_, elem (h.cut_nonempty_l Z i)⟩
    intro x hx
    exact (nd_top_stage_accepts_l Z s old.tree (stages i hi).2.2 x).symm.trans
      (queries i.val f x x hf ((graph x x hx).mpr rfl))
  refine ⟨ν, V, A, e, H, cofinal, cut, marked, ?_, read⟩
  intro x
  constructor
  · intro hx
    obtain_dep ⟨k, f, y, hf, yx⟩ := cone.cover x (tn V cut.member x hx)
    have hk := (cone.domain k).mpr ⟨f, hf⟩
    let i : {i : M.Domain // M.IsOrdinal i} := ⟨k, lim.1.mem hk⟩
    obtain_dep ⟨_, uV, _, graph, _, _⟩ := read i hk f hf
    have hy := ((map i hk f hf).member_l (kp_pair_l (ZF.modelsKP Z)) Z old.tree.omega (h.stage i).model mn yx uV).mpr hx
    exact ⟨i, hk, ((graph y x hy).mp yx) ▸ hy⟩
  · rintro ⟨i, hi, hx⟩
    obtain_dep ⟨f, hf⟩ := (cone.domain i.val).mp hi
    obtain_dep ⟨_, _, sub, _, _, _⟩ := read i hi f hf
    exact sub x hx

private theoremₛ nd_top_prefix_index_le_l {α C}
    (lim : M.IsLimitOrdinal α) (cof : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α) {i a}
    (hi : M.mem i α) (ia : Rd_entry_d i a C) : M.MemberSubset i a := by
  let ρ : Env M 2 := ⟨Fin.cases α (fun _ => C), fun _ => C⟩
  let φ : UnarySchema 2 := { code := closedₛ .imp (.mem .newest (.bound 1)) (.forallE
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (Formula.subset (.bound 1) .newest))) }
  have sat j : φ.denote ρ j ↔ M.mem j α → ∀ b, Rd_entry_d j b C → M.MemberSubset j b := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff, rd_entry0_sat_l Z.1, Formula.satisfies_subset_iff]; rfl
  apply (sat i).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ ?_ i) hi a ia
  intro j ih
  apply (sat j).mpr
  intro hj b jb k kj
  have hk := lim.1.transitive j hj k kj
  obtain_dep ⟨c, kc⟩ := (cof.1.1.2.2 k).mp hk
  exact ordinal_down_l (ZF.modelsKP Z) (lim.1.mem hk) (cof.1.2 j hj b jb)
    ((sat k).mp (ih k kj) hk c kc) (cof.2 k hk j hj kj c b kc jb)

/-- The critical cuts cover every ambient ordinal by the increasing critical
sequence of an actual initial segment. -/
theoremₛ Nd_top_prefix_family_d.cut_covers_ordinals_l {ω c₀}
    (h : Nd_top_prefix_family_d Z ω c₀) (δ : M.Domain) (oδ : M.IsOrdinal δ) :
    ∃ i : {i : M.Domain // M.IsOrdinal i}, M.mem δ (h.cut Z i) := by
  let start : {i : M.Domain // M.IsOrdinal i} := ⟨δ, oδ⟩
  obtain_dep ⟨α, T, Q, G, E, C, d, N, W, P, hδ, lim, old, cone, mn, tn, stages, _⟩ := h.boundedPrefix start
  obtain_dep ⟨ν, _, cofinal, _, _⟩ := old.critical_sequence_l Z lim cone mn tn
  obtain_dep ⟨j, hj, δj⟩ := lim.2.2 δ hδ
  let i : {i : M.Domain // M.IsOrdinal i} := ⟨j, lim.1.mem hj⟩
  obtain ⟨_, da, _⟩ := stages start hδ
  obtain ⟨_, jb, _⟩ := stages i hj
  have small := nd_top_prefix_index_le_l Z lim cofinal.isIncreasing hδ da
  have ab := cofinal.isIncreasing.2 δ hδ j hj δj (h.stage start).critical (h.stage i).critical da jb
  have below := ordinal_down_l (ZF.modelsKP Z) oδ (old.criticals.2 j hj (h.stage i).critical jb) small ab
  let cut := h.cut_rank_l Z i
  exact ⟨i, cut.hierarchy.ordinal_subset_l Z (h.stage i).source.transitive cut.member δ below⟩

end YesMetaZFC.SetTheory.LargeCardinal
