import Conjectures.YesMetaSetTheory.SharpLxSelfEmbeddingFromNormalMeasure.NormalUltrapowerBoundedTrace
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerLos
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender
import YesMetaZFC.SetTheory.Collapse.RelationIso

/-! # 正规类超幂的有界坍塌相容性

各有界商在背景模型中坍塌。用两份内部投影和坍塌图分离出值冲突集，
由该集的内部极小元证明重叠相容。共同截段随后给出整个原始商的成员满映射。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)

structure Nu_bounded_collapse_d (κ U X R c G p C T Y J : M.Domain) : Prop where
  stage : Nu_bounded_stage_d Z κ U X R c G p C T
  transitive : M.TransitiveSet Y
  graph : Wc_graph_d C T J
  bijection : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) J C Y
  member_iff : ∀ a b x y, Rd_entry_d a x J → Rd_entry_d b y J →
    (Rd_entry_d a b T ↔ M.mem x y)

noncomputable def Nu_collapsed_link_d (p J : M.Domain) (q : Nu_raw_m (kp_pair_l (ZF.modelsKP Z)) hU.1)
    (x : M.Domain) : Prop :=
  ∃ b, Nu_bounded_link_d Z hU.1 p b q ∧ Rd_entry_d b x J

/- 比较公式的参数是两份实际投影与坍塌图。 -/
private set_predicate Nu_collapse_compare_d / nu_collapse_compare_m (X U p J p' J' x y) in M :=
  ⟪∃ f g b d, Rp_eq_d(X, U, f, g) ∧ esp_entry(f, b, p) ∧ esp_entry(g, d, p') ∧
    esp_entry(b, x, J) ∧ esp_entry(d, y, J')⟫

variable {X R c G p C T Y J : M.Domain}
variable (h : Nu_bounded_collapse_d Z κ U X R c G p C T Y J)
include h

theoremₛ Nu_bounded_collapse_d.link_output_l {q x}
    (hx : Nu_collapsed_link_d Z hU p J q x) : M.mem x Y := by
  obtain ⟨_, _, ax⟩ := hx
  exact h.bijection.1.1.output_mem_of_pairMember ax

theoremₛ Nu_bounded_collapse_d.link_read_l {q b}
    (hb : Nu_bounded_link_d Z hU.1 p b q) : ∃ x, Nu_collapsed_link_d Z hU p J q x := by
  obtain_dep ⟨x, _, bx⟩ :=
    h.bijection.1.1.2.2 b (h.stage.link_mem_l Z hU hb)
  exact ⟨x, b, hb, bx⟩

theoremₛ Nu_bounded_collapse_d.link_eq_l {q r x y}
    (hx : Nu_collapsed_link_d Z hU p J q x) (hy : Nu_collapsed_link_d Z hU p J r y) :
    x = y ↔ q = r := by
  obtain ⟨b, hb, bx⟩ := hx
  obtain ⟨d, hd, dy⟩ := hy
  exact Iff.trans
    ⟨fun eq => h.bijection.1.2 b d x bx (eq.symm ▸ dy),
      fun eq => h.bijection.1.1.1.2 b x y bx (eq.symm ▸ dy)⟩
    (h.stage.link_eq_l Z hU hb hd)

theoremₛ Nu_bounded_collapse_d.link_member_l {q r x y}
    (hx : Nu_collapsed_link_d Z hU p J q x) (hy : Nu_collapsed_link_d Z hU p J r y) :
    M.mem x y ↔ nu_member_d (kp_pair_l (ZF.modelsKP Z)) hU.1 q r := by
  obtain ⟨b, hb, bx⟩ := hx
  obtain ⟨d, hd, dy⟩ := hy
  exact (h.member_iff b d x y bx dy).symm.trans (h.stage.link_member_l Z hU hb hd)

/-- 低截段内一个坍塌值的全部成员由同一原始类商的前驱读出。 -/
theoremₛ Nu_bounded_collapse_d.link_predecessor_l {r y} (hy : Nu_collapsed_link_d Z hU p J r y) :
    (∀ x, M.mem x y → ∃ q, Nu_collapsed_link_d Z hU p J q x ∧ nu_member_d (kp_pair_l (ZF.modelsKP Z)) hU.1 q r) ∧
    (∀ q, nu_member_d (kp_pair_l (ZF.modelsKP Z)) hU.1 q r → ∃ x, Nu_collapsed_link_d Z hU p J q x ∧ M.mem x y) := by
  constructor
  · intro x xy
    obtain_dep ⟨b, hb, bx⟩ :=
      h.bijection.2 x (h.transitive y (h.link_output_l Z hU hy) x xy)
    obtain ⟨q, hq⟩ := h.stage.link_total_l Z hU hb
    have hx : Nu_collapsed_link_d Z hU p J q x := ⟨b, hq, bx⟩
    exact ⟨q, hx, (h.link_member_l Z hU hx hy).mp xy⟩
  · intro q qr
    obtain ⟨b, hb, by'⟩ := hy
    obtain ⟨d, hd⟩ := h.stage.link_down_l Z hU hb qr
    obtain ⟨x, hx⟩ := h.link_read_l Z hU hd
    have hy' : Nu_collapsed_link_d Z hU p J r y := ⟨b, hb, by'⟩
    exact ⟨x, hx, (h.link_member_l Z hU hx hy').mpr qr⟩

omit h in
private theoremₛ nu_collapse_compare_l {X' R' c' G' p' C' T' Y' J' x y}
    (left : Nu_bounded_collapse_d Z κ U X R c G p C T Y J)
    (right : Nu_bounded_collapse_d Z κ U X' R' c' G' p' C' T' Y' J') :
    Nu_collapse_compare_d X U p J p' J' x y ↔
      ∃ q, Nu_collapsed_link_d Z hU p J q x ∧ Nu_collapsed_link_d Z hU p' J' q y := by
  constructor
  · rintro ⟨f, g, b, d, eq, fb, gd, bx, dy⟩
    have hf := left.stage.model.map.functions f (left.stage.model.map.projection.input_mem_of_pairMember fb)
    have hg := right.stage.model.map.functions g (right.stage.model.map.projection.input_mem_of_pairMember gd)
    have ff := fn0_function_l (ZF.modelsKP Z) hf
    have gg := fn0_function_l (ZF.modelsKP Z) hg
    let f₀ : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) κ := ⟨f, ff.1, ff.2.1⟩
    let g₀ : Nu_rep_m (kp_pair_l (ZF.modelsKP Z)) κ := ⟨g, gg.1, gg.2.1⟩
    have same := (nu_class_eq_l (kp_pair_l (ZF.modelsKP Z)) hU.1 f₀ g₀).mpr ((nu_bounded_rep_eq_l Z f₀ g₀ hf).mp eq)
    exact ⟨nu_class_l (kp_pair_l (ZF.modelsKP Z)) hU.1 f₀, ⟨b, ⟨f₀, fb, rfl⟩, bx⟩, ⟨d, ⟨g₀, gd, same.symm⟩, dy⟩⟩
  · rintro ⟨q, ⟨b, ⟨f, fb, fq⟩, bx⟩, ⟨d, ⟨g, gd, gq⟩, dy⟩⟩
    have hf := left.stage.model.map.functions f.graph (left.stage.model.map.projection.input_mem_of_pairMember fb)
    have same := (nu_class_eq_l (kp_pair_l (ZF.modelsKP Z)) hU.1 f g).mp (fq.trans gq.symm)
    exact ⟨f.graph, g.graph, b, d, (nu_bounded_rep_eq_l Z f g hf).mpr same, fb, gd, bx, dy⟩

/-- 任意两份实际有界坍塌在其共同原始商类上给出相同的背景值。 -/
theoremₛ Nu_bounded_collapse_d.coherent_l {X' R' c' G' p' C' T' Y' J' q x y}
    (h' : Nu_bounded_collapse_d Z κ U X' R' c' G' p' C' T' Y' J')
    (hx : Nu_collapsed_link_d Z hU p J q x) (hy : Nu_collapsed_link_d Z hU p' J' q y) :
    x = y := by
  apply Classical.byContradiction
  intro hxy
  obtainₛ A, hA := ⟪a ∈ Y | ∃ b, Nu_collapse_compare_d(X, U, p, J, p', J', a, b) ∧ ¬ (a = b)⟫
  have compare {a b} := nu_collapse_compare_l Z hU (x := a) (y := b) h h'
  have bad : M.mem x A :=
    (hA x).mpr ⟨h.link_output_l Z hU hx, y, compare.mpr ⟨q, hx, hy⟩, hxy⟩
  obtain_dep ⟨a, ha, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨x, bad⟩
  obtain_dep ⟨_, b, ab, ne⟩ := (hA a).mp ha
  obtain_dep ⟨t, at', bt⟩ := compare.mp ab
  have pred {z r} (za : M.mem z a) (hz : Nu_collapsed_link_d Z hU p J r z)
      {w} (hw : Nu_collapsed_link_d Z hU p' J' r w) : z = w := by
    apply Classical.byContradiction
    intro hn
    exact minimal z ((hA z).mpr
      ⟨h.link_output_l Z hU hz, w, compare.mpr ⟨r, hz, hw⟩, hn⟩) za
  refine ne (Z.1.eq_of_same_members a b (fun z => ?_))
  constructor
  · intro za
    obtain_dep ⟨r, hz, rt⟩ := (h.link_predecessor_l Z hU at').1 z za
    obtain_dep ⟨w, hw, wb⟩ := (h'.link_predecessor_l Z hU bt).2 r rt
    exact (pred za hz hw).symm ▸ wb
  · intro zb
    obtain_dep ⟨r, hz, rt⟩ := (h'.link_predecessor_l Z hU bt).1 z zb
    obtain_dep ⟨w, hw, wa⟩ := (h.link_predecessor_l Z hU at').2 r rt
    exact pred wa hw hz ▸ wa

omit h in
noncomputable def Nu_collapse_value_d (q : Nu_raw_m (kp_pair_l (ZF.modelsKP Z)) hU.1) (x : M.Domain) : Prop :=
  ∃ X R c G p C T Y J, Nu_bounded_collapse_d Z κ U X R c G p C T Y J ∧
    Nu_collapsed_link_d Z hU p J q x

omit h in
theoremₛ nu_collapse_value_unique_l {q x y} (hx : Nu_collapse_value_d Z hU q x)
    (hy : Nu_collapse_value_d Z hU q y) : x = y := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, left, hx⟩ := hx
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, right, hy⟩ := hy
  exact left.coherent_l Z hU right hx hy

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
variable {ω κ U : M.Domain} (hU : FilterZF.Maximal_d (ℳ := M) κ U)
variable (hw : M.IsOmega ω) (wκ : M.mem ω κ) (complete : Ed_complete_d κ κ U)
include hU hw wκ complete

theoremₛ nu_bounded_collapse_exists_l {X R c G p C T}
    (stage : Nu_bounded_stage_d (ZFC.models_zf_l hZFC) κ U X R c G p C T) :
    ∃ Y J, Nu_bounded_collapse_d (ZFC.models_zf_l hZFC) κ U X R c G p C T Y J := by
  obtain_dep ⟨_, wf, hr⟩ := wf_membership_l (ZFC.models_zf_l hZFC) X
  have wfR : Wf_rel_d X R := fun B sub nonempty => (wf B sub nonempty).imp fun a ha =>
    ⟨ha.1, fun b hb ba => ha.2 b hb ((hr b a).mpr ((stage.membership b a).mp ba))⟩
  have wfC := rp_wf_l (ZFC.models_zf_l hZFC) hw (ZFC.dc_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hZFC hw) hU.1
    (ed_countable_l wκ hU.2.1 complete) (fun _ h => h) wfR stage.model
  have ext : Wc_ext_d C T := by
    intro b hb d hd same
    obtain ⟨q, bq⟩ := stage.link_total_l (ZFC.models_zf_l hZFC) hU hb
    obtain ⟨r, dr⟩ := stage.link_total_l (ZFC.models_zf_l hZFC) hU hd
    apply (stage.link_eq_l (ZFC.models_zf_l hZFC) hU bq dr).mpr
    apply (nu_extensional_l hZFC hU).eq_of_same_members q r
    intro t
    constructor
    · intro tq
      obtain ⟨a, at'⟩ := stage.link_down_l (ZFC.models_zf_l hZFC) hU bq tq
      exact (stage.link_member_l (ZFC.models_zf_l hZFC) hU at' dr).mp
        ((same a (stage.link_mem_l (ZFC.models_zf_l hZFC) hU at')).mp ((stage.link_member_l (ZFC.models_zf_l hZFC) hU at' bq).mpr tq))
    · intro tr
      obtain ⟨a, at'⟩ := stage.link_down_l (ZFC.models_zf_l hZFC) hU dr tr
      exact (stage.link_member_l (ZFC.models_zf_l hZFC) hU at' bq).mp
        ((same a (stage.link_mem_l (ZFC.models_zf_l hZFC) hU at')).mpr ((stage.link_member_l (ZFC.models_zf_l hZFC) hU at' dr).mpr tr))
  obtain_dep ⟨Y, J, ht, hg, bj, hm⟩ := wc_iso_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) (ZF.separates_l (ZFC.models_zf_l hZFC)) wfC ext
  exact ⟨Y, J, stage, ht, hg, bj, hm⟩

theoremₛ nu_collapse_pair_l (q r : Nu_raw_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1) :
    ∃ x y, Nu_collapse_value_d (ZFC.models_zf_l hZFC) hU q x ∧ Nu_collapse_value_d (ZFC.models_zf_l hZFC) hU r y ∧
      (x = y ↔ q = r) ∧ (M.mem x y ↔ nu_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 q r) := by
  obtain_dep ⟨_, X, R, c, G, p, C, T, _, _, _, _, stage, bq, dr⟩ :=
    nu_bounded_pair_stage_l (ZFC.models_zf_l hZFC) hU q r
  obtain_dep ⟨Y, J, collapse⟩ := nu_bounded_collapse_exists_l hZFC hU hw wκ complete stage
  obtain ⟨x, hx⟩ := collapse.link_read_l (ZFC.models_zf_l hZFC) hU bq
  obtain ⟨y, hy⟩ := collapse.link_read_l (ZFC.models_zf_l hZFC) hU dr
  exact ⟨x, y, ⟨X, R, c, G, p, C, T, Y, J, collapse, hx⟩, ⟨X, R, c, G, p, C, T, Y, J, collapse, hy⟩,
    collapse.link_eq_l (ZFC.models_zf_l hZFC) hU hx hy, collapse.link_member_l (ZFC.models_zf_l hZFC) hU hx hy⟩

/-- 将同一个正规测度上的类商成员满地嵌回背景。 -/
theoremₛ nu_collapse_class_l :
    ∃ i : Nu_raw_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 → M.Domain,
      (∀ q, Nu_collapse_value_d (ZFC.models_zf_l hZFC) hU q (i q)) ∧ Function.Injective i ∧
      ∀ r x, M.mem x (i r) ↔ ∃ q, nu_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1 q r ∧ i q = x := by
  have total (q : Nu_raw_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1) : ∃ x, Nu_collapse_value_d (ZFC.models_zf_l hZFC) hU q x := by
    obtain_dep ⟨x, _, hx, _, _, _⟩ := nu_collapse_pair_l hZFC hU hw wκ complete q q
    exact ⟨x, hx⟩
  let i (q : Nu_raw_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) hU.1) := Classical.choose (total q)
  have value q : Nu_collapse_value_d (ZFC.models_zf_l hZFC) hU q (i q) := Classical.choose_spec (total q)
  have local_eq {q x} (hx : Nu_collapse_value_d (ZFC.models_zf_l hZFC) hU q x) : i q = x :=
    nu_collapse_value_unique_l (ZFC.models_zf_l hZFC) hU (value q) hx
  refine ⟨i, value, ?_, ?_⟩
  · intro q r eq
    obtain_dep ⟨x, y, hx, hy, same, _⟩ := nu_collapse_pair_l hZFC hU hw wκ complete q r
    exact same.mp ((local_eq hx).symm.trans (eq.trans (local_eq hy)))
  · intro r x
    constructor
    · intro xr
      obtain_dep ⟨X, R, c, G, p, C, T, Y, J, h, hr⟩ := value r
      obtain_dep ⟨q, hx, qr⟩ := (h.link_predecessor_l (ZFC.models_zf_l hZFC) hU hr).1 x xr
      exact ⟨q, qr, local_eq ⟨X, R, c, G, p, C, T, Y, J, h, hx⟩⟩
    · rintro ⟨q, qr, rfl⟩
      obtain_dep ⟨x, y, hx, hy, _, mem⟩ := nu_collapse_pair_l hZFC hU hw wκ complete q r
      rw [local_eq hx, local_eq hy]
      exact mem.mpr qr

end YesMetaZFC.SetTheory.LargeCardinal
