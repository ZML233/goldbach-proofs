import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderLimitMeasure
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderOwnedPredicate

/-! # 极限测度图属于实际极限源

旧箭头把源内扩张子图送到原操作记录的图。沿锥的覆盖性逐项读取，
得到极限实际测度图和其支撑界的所属证书。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_top_measure_nonempty_l {ω κ L X F : M.Domain} (family : Em_source_d ω κ L X F) :
    ∀ a U, Rd_entry_d a U F → ∃ B, M.mem B U := by
  intro a U row
  obtain_dep ⟨_, D, _, _, _, filter⟩ := family.measure a U row
  exact ⟨D, filter.base.top⟩

private theoremₛ nd_top_measure_owned_bounds_l {X F : M.Domain} (tx : M.TransitiveSet X) (fX : M.mem F X) :
    ∀ a U, Rd_entry_d a U F → M.mem a X ∧ M.MemberSubset U X := by
  intro a U row
  have owns := rd_entry_transitive_l tx fX row
  exact ⟨owns.1, tx U owns.2⟩

/-- 旧主动箭头搬运原操作记录中的完整源内测度图。 -/
theoremₛ Nd_top_predicate_history_d.limit_stage_measure_image_l
    {ω c₀ α T Q G E C i k f κ μ p q L L' F F'}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (edge : It_map_d G i k f) (ik : Rd_entry_d i κ C) (km : Rd_entry_d k μ C)
    (ip : Rd_entry_d i p E) (kq : Rd_entry_d k q E)
    (pay : It_payload_d p κ L F) (pay' : It_payload_d q μ L' F') :
    Rd_entry_d F F' f := by
  obtain_dep ⟨c, d, X, R, Y, S, J, J', L₀, L₁, F₀, F₁, A, B, ic, kd, mx, my, source, target, family,
    family', _, _, _, _, trace, trace', payload, payload', active⟩ :=
    h.predicate_maps i k f κ μ edge ik km
  have eL := ((payload p ip).unique_l pay).2.1
  have eF := ((payload p ip).unique_l pay).2.2
  have eL' := ((payload' q kq).unique_l pay').2.1
  have eF' := ((payload' q kq).unique_l pay').2.2
  subst L₀ L₁ F₀ F₁
  have tx := source.transitive
  have ty := target.transitive
  have loc := h.limit_payload_owned_l Z lim ic mx tx ip pay
  have loc' := h.limit_payload_owned_l Z lim kd my ty kq pay'
  have owned := loc
  have owned' := loc'
  obtain_dep ⟨_, _, lX, fX, _⟩ := owned
  obtain_dep ⟨_, _, _, fY, _⟩ := owned'
  have map := h.tree.diagram.elementary i k f c X R d Y S edge ic kd mx.1 my.1
  obtain_dep ⟨L₂, _, ll⟩ := map.1.1.2.2 L lX
  obtain_dep ⟨F₂, fY₂, ff⟩ := map.1.1.2.2 F fX
  have nw := map.omega_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega tx ty mx my source.omega_mem
  have kk := h.critical_image Z edge ik km
  have loc₂ := loc.map_l Z h.tree.omega mx.1 my.1 map nw kk ll ff
  have graph₂ := loc₂.function_l Z ty (target.algebra_l (ZF.modelsKP Z)).pair target.code
  have graph' := loc'.function_l Z ty (target.algebra_l (ZF.modelsKP Z)).pair target.code
  have trace₂ := nd_top_owned_trace_image_l Z h.tree.omega tx ty active ff trace
  have nonempty₂ := Smap_d.top_owned_nonempty_rows_l Z h.tree.omega tx ty mx my map ff
    (nd_top_measure_nonempty_l family)
  have eq := nd_top_rows_unique_l Z target graph₂ graph' nonempty₂ (nd_top_measure_nonempty_l family')
    trace₂ trace' (nd_top_measure_owned_bounds_l ty fY₂) (nd_top_measure_owned_bounds_l ty fY)
  exact eq ▸ ff

/-- 内部所属判断直接读取实际有限支撑定义域。 -/
theoremₛ nd_top_owned_supports_l {ω κ J X R L F}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R) (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R κ L F) :
    ∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n L a := by
  obtain_dep ⟨hw, hκ, hL, hF, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) source.code).mp loc
  let ne : Nonempty {x // M.mem x X} := ⟨⟨ω, hw⟩⟩
  let N := rt_model_l X ne
  let w : N.Domain := ⟨ω, hw⟩
  let k : N.Domain := ⟨κ, hκ⟩
  let l : N.Domain := ⟨L, hL⟩
  let f : N.Domain := ⟨F, hF⟩
  have ext := rt_model_ext_l Z.1 source.transitive ne
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff] at sat
  have family := (em_family_sat_l ext (⟨Fin.cases f (Fin.cases l (Fin.cases k (fun _ => w))),
    fun _ => w⟩ : Env N 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp sat.1.2.2.2.2.2.2.1
  intro a
  constructor
  · rintro ⟨U, row⟩
    obtain ⟨ha, hu⟩ := rd_entry_transitive_l source.transitive hF row
    obtain_dep ⟨n, _, hn, ha, _, _⟩ := family.measure ⟨a, ha⟩ ⟨U, hu⟩
      ((rt_entry_l source.transitive ne Z.1 ..).mpr row)
    exact ⟨n.val, hn, (rt_fn_l source.transitive ne Z.1 ..).mp ha⟩
  · rintro ⟨n, hn, ha⟩
    have nX := source.transitive ω hw n hn
    have aX := (source.read_source_l Z).functions n L a hn (source.transitive L hL) ha
    obtain_dep ⟨U, row⟩ := family.total ⟨n, nX⟩ ⟨a, aX⟩ hn
      ((rt_fn_l source.transitive ne Z.1 ..).mpr ha)
    exact ⟨U.val, (rt_entry_l source.transitive ne Z.1 ..).mp row⟩

include Z in
private theoremₛ nd_top_support_length_unique_l {ω L L' F : M.Domain} (hw : M.IsOmega ω)
    (left : ∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n L a)
    (right : ∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n L' a) : L = L' := by
  have move {L₀ L₁ : M.Domain}
      (l : ∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n L₀ a)
      (r : ∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n L₁ a) :
      M.MemberSubset L₀ L₁ := by
    intro x hx
    obtain_dep ⟨n, ⟨o, _, succ⟩, hn⟩ := hw.exists_ordinalOne_mem
    obtainₛ a, function, graph := ⟪n ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
    have edge := (graph o x).mpr ⟨succ.predecessor_mem, rfl⟩
    obtain_dep ⟨_, _, small⟩ := (r a).mp ((l a).mpr ⟨n, hn, fn0_of_function_l (ZF.modelsKP Z) function⟩)
    exact (small.bound_l edge).2
  exact Z.1.eq_of_same_members L L' (fun x => ⟨move left right x, move right left x⟩)

private theoremₛ nd_top_stage_hits_l {E i p κ L F x}
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E) (ip : Rd_entry_d i p E) (pay : It_payload_d p κ L F) :
    Nd_top_stage_accept_d E i x ↔ ∃ a B U, KPair_d M x a B ∧ Rd_entry_d a U F ∧ M.mem B U := by
  constructor
  · rintro ⟨q, _, _, G, a, B, U, iq, payload, pair, row, yes⟩
    have ep := function.2 i q p iq ip
    subst q
    exact ⟨a, B, U, pair, (payload.unique_l pay).2.2 ▸ row, yes⟩
  · rintro ⟨a, B, U, pair, row, yes⟩
    exact ⟨p, κ, L, F, a, B, U, ip, pay, pair, row, yes⟩

/-- 原锥中任取一条腿搬运其源内扩张子，所得图和支撑界就是构造原良基商的同一数据。 -/
theoremₛ Nd_top_predicate_history_d.limit_owned_measure_on_leg_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A i κ f p L F₀}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν)
    (family : Em_source_d ω ν Λ N F) (trace : Nd_top_predicate_d N F A)
    (sub : M.MemberSubset Λ N)
    (readA : ∀ y, M.mem y A ↔ M.mem y N ∧ Nd_top_limit_accept_d E P y)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (ik : Rd_entry_d i κ C) (hf : Rd_entry_d i f P)
    (ip : Rd_entry_d i p E) (pay : It_payload_d p κ L F₀) :
    It_local_d (kp_pair_l (ZF.modelsKP Z)) ω N W ν Λ F ∧ Rd_entry_d L Λ f ∧ Rd_entry_d F₀ F f := by
  have hw := h.tree.omega
  have tn := source.transitive
  have hi := (h.criticals.1.2.2 i).mpr ⟨κ, ik⟩
  obtain_dep ⟨c, X, R, J₀, L₀, G₀, A₀, p₀, ic, mx, earlier, family₀, _, ip₀, pay₀, loc⟩ :=
    h.limit_stage_owned_l Z lim ik
  have eqp := h.tree.move_function.2 i p₀ p ip₀ ip
  subst p₀
  have eqL₀ := (pay₀.unique_l pay).2.1
  have eqF₀ := (pay₀.unique_l pay).2.2
  subst L₀ G₀
  have tx := earlier.transitive
  have leg := cone.elementary i f c X R hf ic mx.1
  have owned := loc
  obtain_dep ⟨_, _, lX, fX, _⟩ := owned
  obtain_dep ⟨L₁, _, ll⟩ := leg.1.1.2.2 L lX
  obtain_dep ⟨F₁, fN, ff⟩ := leg.1.1.2.2 F₀ fX
  have kk := (h.limit_critical_legs_l Z lim cone mn tn cof i κ f c X R ik hf ic mx tx earlier.cardinal_mem).image
  have local₁ := loc.map_l Z hw mx.1 mn.1 leg (leg.omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx tn mx mn earlier.omega_mem) kk ll ff
  obtain_dep ⟨A', _, _, _, readA', stable⟩ := h.limit_predicate_l Z lim cone mn
  have eqA := Z.1.eq_of_same_members A' A (fun y => (readA' y).trans (readA y).symm)
  subst A'
  have read {k g b Y S q μ L' F' x y}
      (hg : Rd_entry_d k g P) (kb : Rd_entry_d k b Q) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S)
      (ty : M.TransitiveSet Y) (kq : Rd_entry_d k q E) (code : It_payload_d q μ L' F')
      (gg : Rd_entry_d F' F₁ g) (xy : Rd_entry_d x y g) :
      M.mem y A ↔ ∃ a B U, KPair_d M y a B ∧ Rd_entry_d a U F₁ ∧ M.mem B U := by
    have leg := cone.elementary k g b Y S hg kb my.1
    exact (stable k g x y hg xy).symm.trans ((nd_top_stage_hits_l Z h.tree.move_function kq code).trans
      (Smap_d.top_owned_test_l Z hw ty tn my mn leg gg xy))
  have trace₁ : Nd_top_predicate_d N F₁ A := by
    intro y
    have test (yN : M.mem y N) : M.mem y A ↔
        ∃ a B U, KPair_d M y a B ∧ Rd_entry_d a U F₁ ∧ M.mem B U := by
      obtain_dep ⟨k, g, x, hg, xy⟩ := cone.cover y yN
      have hk := (cone.domain k).mpr ⟨g, hg⟩
      obtain_dep ⟨μ, km⟩ := (h.criticals.1.2.2 k).mp hk
      obtain_dep ⟨b, Y, S, J', L', F', A', q, kb, my, src, _, _, kq, code, owned⟩ :=
        h.limit_stage_owned_l Z lim km
      have gmap := cone.elementary k g b Y S hg kb my.1
      rcases h.linear.chain i k hi hk with order | order
      · obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z order
        obtain_dep ⟨_, _, _, fY, _⟩ := owned
        obtain_dep ⟨F₂, _, gg⟩ := gmap.1.1.2.2 F' fY
        have image := h.limit_stage_measure_image_l Z lim edge ik km ip kq pay code
        have travels := cone.commute i k σ f g edge hf hg F₀ F' F₂ image gg
        have eq := leg.1.1.1.2 F₀ F₂ F₁ travels ff
        exact read hg kb my src.transitive kq code (eq ▸ gg) xy
      · obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z order
        have map := h.tree.diagram.elementary k i σ b Y S c X R edge kb ic my.1 mx.1
        obtain_dep ⟨x', xX, xx⟩ := map.1.1.2.2 x (gmap.1.1.input_mem_of_pairMember xy)
        obtain_dep ⟨y', _, xy'⟩ := leg.1.1.2.2 x' xX
        have travels := cone.commute k i σ g f edge hg hf x x' y' xx xy'
        have eq := gmap.1.1.1.2 x y' y travels xy
        exact read hf ic mx tx ip pay ff (eq ▸ xy')
    exact ⟨fun yes => ⟨((trace y).mp yes).1, (test ((trace y).mp yes).1).mp yes⟩,
      fun ⟨yN, accept⟩ => (test yN).mpr accept⟩
  have graph₁ := local₁.function_l Z tn (source.algebra_l (ZF.modelsKP Z)).pair source.code
  have nonempty₁ := Smap_d.top_owned_nonempty_rows_l Z hw tx tn mx mn leg ff
    (nd_top_measure_nonempty_l family₀)
  have takes a U (au : Rd_entry_d a U F) : M.mem a N ∧ M.MemberSubset U N := by
    obtain_dep ⟨n, _, hn, ha, _, _⟩ := family.measure a U au
    exact ⟨(source.read_source_l Z).functions n Λ a hn sub ha, fun B yes => ((rows a U au B).mp yes).1⟩
  have eqF := nd_top_rows_unique_l Z source graph₁ function nonempty₁ (nd_top_measure_nonempty_l family)
    trace₁ trace (nd_top_measure_owned_bounds_l tn fN) takes
  subst F₁
  have supports : ∀ a, (∃ U, Rd_entry_d a U F) ↔ ∃ n, M.mem n ω ∧ Fn0_d n Λ a := by
    intro a
    exact ⟨fun ⟨U, row⟩ => by
      obtain_dep ⟨n, _, hn, ha, _, _⟩ := family.measure a U row
      exact ⟨n, hn, ha⟩,
      fun ⟨n, hn, ha⟩ => family.total n a hn ha⟩
  have eqL := nd_top_support_length_unique_l Z hw (nd_top_owned_supports_l Z source local₁) supports
  exact ⟨eqL ▸ local₁, eqL ▸ ll, ff⟩

/-- 每个原入腿读出同一源内极限测度图。 -/
theoremₛ Nd_top_predicate_history_d.limit_owned_measure_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν)
    (family : Em_source_d ω ν Λ N F) (trace : Nd_top_predicate_d N F A)
    (sub : M.MemberSubset Λ N)
    (readA : ∀ y, M.mem y A ↔ M.mem y N ∧ Nd_top_limit_accept_d E P y)
    (rows : ∀ a U, Rd_entry_d a U F → Nd_top_limit_row_d N A a U)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) :
    It_local_d (kp_pair_l (ZF.modelsKP Z)) ω N W ν Λ F ∧
      ∀ i κ f p L F₀, Rd_entry_d i κ C → Rd_entry_d i f P →
        Rd_entry_d i p E → It_payload_d p κ L F₀ → Rd_entry_d L Λ f ∧ Rd_entry_d F₀ F f := by
  have onLeg {i κ f p L F₀} (ik : Rd_entry_d i κ C) (hf : Rd_entry_d i f P)
      (ip : Rd_entry_d i p E) (pay : It_payload_d p κ L F₀) :=
    h.limit_owned_measure_on_leg_l Z lim cone mn source cof family trace sub readA rows function ik hf ip pay
  obtain_dep ⟨i, hi⟩ := lim.2.1
  obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
  obtain_dep ⟨_, _, _, _, L, F₀, _, p, _, _, _, _, _, ip, pay, _⟩ := h.limit_stage_owned_l Z lim ik
  exact ⟨(onLeg ik hf ip pay).1, fun _ _ _ _ _ _ ik hf ip pay => (onLeg ik hf ip pay).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
