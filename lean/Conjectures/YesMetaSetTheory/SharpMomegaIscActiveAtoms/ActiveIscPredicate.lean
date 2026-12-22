import Conjectures.YesMetaSetTheory.SharpMomegaIscActiveAtoms.ActiveExtenderFragmentTransfer
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveIscWindow
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.TopExtenderCutImage

/-! # 同一 ISC 因子下的主动原子

两侧的测度数据来自同一原顶图的实际截取。测试函数与查询界取同一原参数的常值像。
两份规范片段由原因子相连，因此任意一对由该因子相连的首槽给出一致的原子真值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_fragment_on_cut_l {ω ξ ζ C F G D : M.Domain}
    (cut : Momega_support_cut_d ω ξ F G) (sub : M.MemberSubset ζ ξ) :
    Momega_extender_fragment_d ω ζ C F D ↔ Momega_extender_fragment_d ω ζ C G D := by
  have row {n a V : M.Domain} (nw : M.mem n ω) (fn : Fn0_d n ζ a) :
      Rd_entry_d a V F ↔ Rd_entry_d a V G :=
    ⟨fun edge => cut.entry_l.mpr ⟨⟨n, nw, fn.mono_target_l sub⟩, edge⟩,
      fun edge => (cut.entry_l.mp edge).2⟩
  constructor
  · intro fragment p
    refine (fragment p).trans ⟨?_, ?_⟩
    · rintro ⟨a, T, pair, ⟨n, nw, fn⟩, tC, V, edge, hit⟩
      exact ⟨a, T, pair, ⟨n, nw, fn⟩, tC, V, (row nw fn).mp edge, hit⟩
    · rintro ⟨a, T, pair, ⟨n, nw, fn⟩, tC, V, edge, hit⟩
      exact ⟨a, T, pair, ⟨n, nw, fn⟩, tC, V, (row nw fn).mpr edge, hit⟩
  · intro fragment p
    refine (fragment p).trans ⟨?_, ?_⟩
    · rintro ⟨a, T, pair, ⟨n, nw, fn⟩, tC, V, edge, hit⟩
      exact ⟨a, T, pair, ⟨n, nw, fn⟩, tC, V, (row nw fn).mpr edge, hit⟩
    · rintro ⟨a, T, pair, ⟨n, nw, fn⟩, tC, V, edge, hit⟩
      exact ⟨a, T, pair, ⟨n, nw, fn⟩, tC, V, (row nw fn).mp edge, hit⟩

/-- 查询界和测试函数由两张原常值图读取，首槽可以是因子的任意一条边。 -/
noncomputable def Momega_isc_active_atoms_d
    (ω κ α X F ξ η G H N₀ N₁ i₀ i₁ e κ₀ κ₁ : M.Domain) : Prop :=
  ∀ g ζ, M.mem g X → M.mem ζ ξ → M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g → M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) κ g →
    ∃ D L₀ L₁ F₀ F₁ D₀ D₁ g₀ g₁ ζ₀ ζ₁,
      M.mem D X ∧ Rd_entry_d ξ L₀ i₀ ∧ Rd_entry_d η L₁ i₁ ∧
      Rd_entry_d G F₀ i₀ ∧ Rd_entry_d H F₁ i₁ ∧
      Rd_entry_d D D₀ i₀ ∧ Rd_entry_d D D₁ i₁ ∧
      Rd_entry_d g g₀ i₀ ∧ Rd_entry_d g g₁ i₁ ∧
      Rd_entry_d ζ ζ₀ i₀ ∧ Rd_entry_d ζ ζ₁ i₁ ∧
      Rd_entry_d D₀ D₁ e ∧ Rd_entry_d g₀ g₁ e ∧ Rd_entry_d ζ₀ ζ₁ e ∧
      Momega_extender_atom_d (ZF.modelsKP Z) ω κ α X F D g ζ ∧
      Momega_extender_atom_d (ZF.modelsKP Z) ω κ₀ L₀ N₀ F₀ D₀ g₀ ζ₀ ∧
      Momega_extender_atom_d (ZF.modelsKP Z) ω κ₁ L₁ N₁ F₁ D₁ g₁ ζ₁ ∧
      ∀ a₀ a₁, Rd_entry_d a₀ a₁ e →
        (Momega_extender_atom_d (ZF.modelsKP Z) ω κ₀ L₀ N₀ F₀ a₀ g₀ ζ₀ ↔
          Momega_extender_atom_d (ZF.modelsKP Z) ω κ₁ L₁ N₁ F₁ a₁ g₁ ζ₁)

private theoremₛ momega_isc_active_atoms_of_comparison_l
    {E α X ω κ K R ξ η F G H U₀ U₁ N₀ N₁ b₀ b₁ d₀ d₁ S₀ S₁ i₀ i₁ e κ₀ κ₁ : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d E α X) (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (ξη : M.mem ξ η) (ηα : M.mem η α)
    (u₀X : M.mem U₀ X) (tu₀ : M.TransitiveSet U₀) (gU : M.mem G U₀)
    (u₁X : M.mem U₁ X) (tu₁ : M.TransitiveSet U₁) (hU : M.mem H U₁)
    (cut₀ : Momega_support_cut_d ω ξ F G) (cut₁ : Momega_support_cut_d ω η F H)
    (t₀ : M.TransitiveSet N₀) (t₁ : M.TransitiveSet N₁)
    (x₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₀ X R) (x₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₁ X R)
    (n₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₀ N₀ S₀) (n₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₁ N₁ S₁)
    (map₀ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ d₀ X N₀ i₀) (map₁ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₁ d₁ X N₁ i₁)
    (k₀ : Rd_entry_d κ κ₀ i₀) (k₁ : Rd_entry_d κ κ₁ i₁)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e N₀ N₁)
    (commute : ∀ x y z, Rd_entry_d x y i₀ → (Rd_entry_d y z e ↔ Rd_entry_d x z i₁)) :
    Momega_isc_active_atoms_d Z ω κ α X F ξ η G H N₀ N₁ i₀ i₁ e κ₀ κ₁ := by
  intro g ζ gX ζξ gfun domain
  have tx := src.transitive
  have ξα := oa.transitive η ηα ξ ξη
  have ξX := ja_value_ordinals_l (ZF.models_kpi_l Z) oa level ξ ξα
  have ηX := ja_value_ordinals_l (ZF.models_kpi_l Z) oa level η ηα
  have ζX := tx ξ ξX ζ ζξ
  have G_X := tx U₀ u₀X G gU
  have H_X := tx U₁ u₁X H hU
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1
  obtain_dep ⟨C, cX, ran⟩ := cl.exists_l (ZF.modelsKP Z) .range gX gX gX
  have range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C g := ran
  have fn : Fn0_d κ C g := fn0_of_function_l (ZF.modelsKP Z) ⟨gfun, domain, fun i hi => by
    obtain_dep ⟨T, edge⟩ := (domain i).mp hi
    exact ⟨T, (range T).mpr ⟨i, edge⟩, edge⟩⟩
  obtain_dep ⟨Q, qX, _, short⟩ := momega_completed_cut_in_jensen_l Z oa level src ζX G_X
  obtain_dep ⟨D, dX, fragment₀⟩ := momega_extender_fragment_of_short_l Z oa level src ζX cX qX short
  have ζη := (oa.mem ηα).transitive ξ ξη ζ ζξ
  have fragment := (momega_fragment_on_cut_l cut₀ ((oa.mem ξα).transitive ζ ζξ)).mpr fragment₀
  have fragment₁ := (momega_fragment_on_cut_l cut₁ ((oa.mem ηα).transitive ζ ζη)).mp fragment
  have atom : Momega_extender_atom_d (ZF.modelsKP Z) ω κ α X F D g ζ :=
    ⟨oa.transitive ξ ξα ζ ζξ, gX, C, fn, range, fragment⟩
  obtain_dep ⟨L₀, _, ξL₀⟩ := map₀.1.1.2.2 ξ ξX
  obtain_dep ⟨L₁, _, ηL₁⟩ := map₁.1.1.2.2 η ηX
  obtain_dep ⟨F₀, _, GF₀⟩ := map₀.1.1.2.2 G G_X
  obtain_dep ⟨F₁, _, HF₁⟩ := map₁.1.1.2.2 H H_X
  obtain_dep ⟨C₀, _, CC₀⟩ := map₀.1.1.2.2 C cX
  obtain_dep ⟨C₁, _, CC₁⟩ := map₁.1.1.2.2 C cX
  obtain_dep ⟨D₀, _, DD₀⟩ := map₀.1.1.2.2 D dX
  obtain_dep ⟨D₁, _, DD₁⟩ := map₁.1.1.2.2 D dX
  obtain_dep ⟨g₀, _, gg₀⟩ := map₀.1.1.2.2 g gX
  obtain_dep ⟨g₁, _, gg₁⟩ := map₁.1.1.2.2 g gX
  obtain_dep ⟨ζ₀, _, ζζ₀⟩ := map₀.1.1.2.2 ζ ζX
  obtain_dep ⟨ζ₁, _, ζζ₁⟩ := map₁.1.1.2.2 ζ ζX
  obtain_dep ⟨B₀, _, U₀B₀⟩ := map₀.1.1.2.2 U₀ u₀X
  obtain_dep ⟨B₁, _, U₁B₁⟩ := map₁.1.1.2.2 U₁ u₁X
  have w₀ := map₀.omega_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega tx t₀ x₀ n₀ src.omega_mem
  have w₁ := map₁.omega_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega tx t₁ x₁ n₁ src.omega_mem
  have atom₀ := momega_extender_atom_from_fragment_image_l Z src.omega tx t₀ x₀ n₀ map₀
    w₀ k₀ ξL₀ ζζ₀ CC₀ GF₀ DD₀ U₀B₀ gg₀ ζξ tu₀ gU fn range fragment₀
  have atom₁ := momega_extender_atom_from_fragment_image_l Z src.omega tx t₁ x₁ n₁ map₁
    w₁ k₁ ηL₁ ζζ₁ CC₁ HF₁ DD₁ U₁B₁ gg₁ ζη tu₁ hU fn range fragment₁
  have move := (commute D D₀ D₁ DD₀).mpr DD₁
  refine ⟨D, L₀, L₁, F₀, F₁, D₀, D₁, g₀, g₁, ζ₀, ζ₁,
    dX, ξL₀, ηL₁, GF₀, HF₁, DD₀, DD₁, gg₀, gg₁, ζζ₀, ζζ₁,
    move, (commute g g₀ g₁ gg₀).mpr gg₁, (commute ζ ζ₀ ζ₁ ζζ₀).mpr ζζ₁, atom, atom₀, atom₁, ?_⟩
  intro a₀ a₁ aa
  constructor
  · intro other
    have eq₀ := atom₀.unique_l (ZF.modelsKP Z) other
    have eq₁ := inj.1.1.2 a₀ D₁ a₁ (eq₀ ▸ move) aa
    exact eq₁ ▸ atom₁
  · intro other
    have eq₁ := atom₁.unique_l (ZF.modelsKP Z) other
    have eq₀ := inj.2 D₀ a₀ a₁ (eq₁ ▸ move) aa
    exact eq₀ ▸ atom₀

/-- 原两个 ISC 短商的共同求值因子，在实际常值测试处保持并反映主动三元原子。 -/
theoremₛ sharp4MOmega_isc_active_atoms_l
    {E α X Y ω κ K R j k ξ η F G H q c C W r δ₀ δ₁ v₀ v₁ U₀ U₁ T₀ T₁ : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d E α X) (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (ξη : M.mem ξ η) (ηα : M.mem η α) (family : Em_source_d ω κ α X F)
    (window₀ : Momega_isc_rank_window_d Z E α X δ₀ ω κ ξ r G v₀ U₀ T₀)
    (window₁ : Momega_isc_rank_window_d Z E α X δ₁ ω κ η r H v₁ U₁ T₁)
    (cut₀ : Momega_support_cut_d ω ξ F G) (cut₁ : Momega_support_cut_d ω η F H)
    (left : Momega_top_isc_factor_d Z ω X Y R j κ k ξ G q c C W)
    (right : Momega_top_isc_factor_d Z ω X Y R j κ k η H q c C W) :
    ∃ q₀ c₀ C₀ W₀ q₁ c₁ C₁ W₁ b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ p₀ p₁ e κ₀ κ₁,
      (∃ J O P D v T V, Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ X R G J O P D v T V ∧
        Di_limit_d D v T V q₀ C₀ W₀ ∧ Wf_rel_d C₀ W₀) ∧
      (∃ J O P D v T V, Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ η X R H J O P D v T V ∧
        Di_limit_d D v T V q₁ C₁ W₁ ∧ Wf_rel_d C₁ W₁) ∧
      Ep_realizer_d Z ω X q₀ b₀ c₀ C₀ W₀ d₀ N₀ i₀ ∧
      Ep_realizer_d Z ω X q₁ b₁ c₁ C₁ W₁ d₁ N₁ i₁ ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i₀ κ κ₀ ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i₁ κ κ₁ ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p₀ N₀ Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p₁ N₁ Y ∧
      (∀ z, (∃ x, Rd_entry_d x z p₀) ↔ ∃ A u, M.mem A C₀ ∧ Rd_entry_d u A q₀ ∧ Ee_node_d j u z) ∧
      (∀ z, (∃ x, Rd_entry_d x z p₁) ↔ ∃ A u, M.mem A C₁ ∧ Rd_entry_d u A q₁ ∧ Ee_node_d j u z) ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e N₀ N₁ ∧
      (∀ x y, Rd_entry_d x y e ↔ ∃ z, Rd_entry_d x z p₀ ∧ Rd_entry_d y z p₁) ∧
      (∀ x x' y y', Rd_entry_d x y e → Rd_entry_d x' y' e → (M.mem x x' ↔ M.mem y y')) ∧
      (∀ x y z, Rd_entry_d x y i₀ → (Rd_entry_d y z e ↔ Rd_entry_d x z i₁)) ∧
      Momega_isc_active_atoms_d Z ω κ α X F ξ η G H N₀ N₁ i₀ i₁ e κ₀ κ₁ := by
  obtain_dep ⟨limξ, J₀, O₀, P₀, A₀, u₀, B₀, V₀, q₀, c₀, C₀, W₀, sys₀, lim₀, wf₀, len₀, _⟩ := left
  obtain_dep ⟨limη, J₁, O₁, P₁, A₁, u₁, B₁, V₁, q₁, c₁, C₁, W₁, sys₁, lim₁, wf₁, len₁, _⟩ := right
  have support := limη.1.transitive ξ ξη
  have subη := oa.transitive η ηα
  have subξ := oa.transitive ξ (subη ξ ξη)
  have fam₀ := cut₀.source_family_l Z family subξ
  have fam₁ := cut₁.source_family_l Z family subη
  obtain_dep ⟨b₀, d₀, N₀, S₀, i₀, p₀, κ₀, x₀, n₀, t₀, map₀, inj₀, mem₀, ran₀, tr₀,
    _, _, crit₀, _, real₀⟩ := len₀
  obtain_dep ⟨b₁, d₁, N₁, S₁, i₁, p₁, κ₁, x₁, n₁, t₁, map₁, inj₁, mem₁, ran₁, tr₁,
    _, _, crit₁, _, real₁⟩ := len₁
  have into x z (xz : Rd_entry_d x z p₀) : ∃ y, Rd_entry_d y z p₁ := by
    obtain_dep ⟨A, u, _, uA, a, B, f, pair, fB, value⟩ := (ran₀ z).mp ⟨x, xz⟩
    have rep : Ep_repr_d q₀ a f A := ⟨u, B, pair, fB, uA⟩
    obtain_dep ⟨fX, n, _, ha, S, space, fn⟩ := rep.source_l Z fam₀ sys₀ lim₀
    obtain_dep ⟨m, hm, finite, ordered⟩ := (sys₀.indices a).mp (rep.index_l Z sys₀ lim₀)
    have index := (sys₁.indices a).mpr ⟨m, hm, finite.mono_target_l support, ordered⟩
    obtain_dep ⟨A', hA', u', B', pair', fB', uA'⟩ := ep_repr_exists_l Z fam₁ sys₁ lim₁
      index (ha.mono_target_l support) space fX fn
    exact (ran₁ z).mpr ⟨A', u', hA', uA', a, B', f, pair', fB', value⟩
  obtain_dep ⟨e, inj, edges, keep⟩ := momega_factor_inclusion_l Z inj₀ inj₁ mem₀ mem₁ into
  have commute x y z (xy : Rd_entry_d x y i₀) : Rd_entry_d y z e ↔ Rd_entry_d x z i₁ := by
    constructor
    · intro yz
      obtain_dep ⟨w, yw, zw⟩ := (edges y z).mp yz
      have xw := (tr₀ x y w xy).mp yw
      obtain_dep ⟨z', _, xz'⟩ := map₁.1.1.2.2 x (map₀.1.1.input_mem_of_pairMember xy)
      have z'w := (tr₁ x z' w xz').mpr xw
      exact inj₁.2 z' z w z'w zw ▸ xz'
    · intro xz
      obtain_dep ⟨w, _, zw⟩ := inj₁.1.2.2 z (map₁.1.1.output_mem_of_pairMember xz)
      exact (edges y z).mpr ⟨w, (tr₀ x y w xy).mpr ((tr₁ x z w xz).mp zw), zw⟩
  obtain_dep ⟨u₀X, tu₀, _, _, _, _, _, gU, _, _⟩ := window₀
  obtain_dep ⟨u₁X, tu₁, _, _, _, _, _, hU, _, _⟩ := window₁
  have atoms := momega_isc_active_atoms_of_comparison_l Z oa level src ξη ηα u₀X tu₀ gU u₁X tu₁ hU
    cut₀ cut₁ t₀ t₁ x₀ x₁ n₀ n₁ map₀ map₁ crit₀.image crit₁.image inj commute
  exact ⟨q₀, c₀, C₀, W₀, q₁, c₁, C₁, W₁, b₀, d₀, N₀, i₀, b₁, d₁, N₁, i₁, p₀, p₁, e, κ₀, κ₁,
    ⟨J₀, O₀, P₀, A₀, u₀, B₀, V₀, sys₀, lim₀, wf₀⟩,
    ⟨J₁, O₁, P₁, A₁, u₁, B₁, V₁, sys₁, lim₁, wf₁⟩,
    real₀, real₁, crit₀, crit₁, inj₀, inj₁, ran₀, ran₁, inj, edges, keep, commute, atoms⟩

end YesMetaZFC.SetTheory.InnerModel

