import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.TopExtenderCutImage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraCertificate

/-! # 同一顶扩张子的两个短超幂

较小支撑的代表在较大商中仍使用同一源函数，并在原移位中取同一值。
保留两个原商的坍塌，实际因子固定小切点以下的序数并将小切点送到大切点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_nested_support_cut_l {ω ξ η F G H : M.Domain}
    (graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) F) (sub : M.MemberSubset ξ η)
    (small : Momega_support_cut_d ω ξ F G) (large : Momega_support_cut_d ω η F H) :
    Momega_support_cut_d ω ξ H G := by
  apply Momega_support_cut_d.of_entries_l Z.1 (fun p hp => graph p (small.1 p hp))
  intro a U
  refine small.entry_l.trans ⟨?_, ?_⟩
  · rintro ⟨⟨n, hn, ha⟩, aU⟩
    exact ⟨⟨n, hn, ha⟩, large.entry_l.mpr ⟨⟨n, hn, ha.mono_target_l sub⟩, aU⟩⟩
  · rintro ⟨finite, aU⟩
    exact ⟨finite, (large.entry_l.mp aU).2⟩

/-- 同一商的两份实现使用同一个传递目标与同一常值箭头的逐边读法。 -/
private theoremₛ momega_short_realizer_readback_l
    {ω κ K L X R F J O H D p T V q c C W b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ : M.Domain}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O H D p T V) (limit : Di_limit_d D p T V q C W)
    (wf : Wf_rel_d C W)
    (left : Ep_realizer_d Z ω X q b₀ c C W d₀ N₀ i₀)
    (right : Ep_realizer_d Z ω X q b₁ c C W d₁ N₁ i₁) :
    N₀ = N₁ ∧ ∀ x y, Rd_entry_d x y i₀ ↔ Rd_entry_d x y i₁ := by
  obtain_dep ⟨t₀, e₀, ht₀, const₀, graph₀, bij₀, _, read₀⟩ := left
  obtain_dep ⟨t₁, e₁, ht₁, const₁, graph₁, bij₁, _, read₁⟩ := right
  have value {A x y} (hx : Rd_entry_d A x e₀) (hy : Rd_entry_d A y e₁) : x = y :=
    wc_value_unique_l Z.1 (ZF.separates_l Z) wf ⟨e₀, graph₀, hx⟩ ⟨e₁, graph₁, hy⟩
  have sameClass {x A B} (xA : Rd_entry_d x A t₀) (xB : Rd_entry_d x B t₁) : A = B := by
    obtain_dep ⟨u, a, E, f, S, _, ff, fc, hf, pu, uA⟩ := const₀ x A xA
    obtain_dep ⟨v, b, E', g, S', _, fg, gc, hg, pv, vB⟩ := const₁ x B xB
    exact ep_repr_constant_l Z src family system limit (ff.function_l src.transitive)
      (fg.function_l src.transitive) fc gc ⟨u, E, pu, hf, uA⟩ ⟨v, E', pv, hg, vB⟩
  refine ⟨Z.1.eq_of_same_members N₀ N₁ (fun x => ⟨?_, ?_⟩), ?_⟩
  · intro hx
    obtain_dep ⟨A, hA, Ax⟩ := bij₀.2 _ hx
    obtain_dep ⟨y, hy, Ay⟩ := bij₁.1.1.2.2 A hA
    exact (value Ax Ay).symm ▸ hy
  · intro hx
    obtain_dep ⟨A, hA, Ax⟩ := bij₁.2 _ hx
    obtain_dep ⟨y, hy, Ay⟩ := bij₀.1.1.2.2 A hA
    exact value Ay Ax ▸ hy
  · intro x y
    constructor
    · intro xy
      obtain_dep ⟨hx, A, xA, Ay⟩ := (read₀ x y).mp xy
      obtain_dep ⟨B, hB, xB⟩ := ht₁.1.1.2.2 x hx
      obtain_dep ⟨z, _, Bz⟩ := bij₁.1.1.2.2 B hB
      have Az : Rd_entry_d A z e₁ := (sameClass xA xB).symm ▸ Bz
      have eq := value Ay Az
      exact (read₁ x y).mpr ⟨hx, B, xB, eq.symm ▸ Bz⟩
    · intro xy
      obtain_dep ⟨hx, B, xB, By⟩ := (read₁ x y).mp xy
      obtain_dep ⟨A, hA, xA⟩ := ht₀.1.1.2.2 x hx
      obtain_dep ⟨z, _, Az⟩ := bij₀.1.1.2.2 A hA
      have Ay : Rd_entry_d A y e₁ := (sameClass xA xB).symm ▸ By
      have eq := value Az Ay
      exact (read₀ x y).mpr ⟨hx, A, xA, eq ▸ Az⟩

/-- 两个原短系统、实际常值箭头和以原移位的共同求值定义的因子。 -/
noncomputable def Momega_short_window_comparison_d
    (ω κ ξ η X Y R j G H : M.Domain) : Prop :=
  Momega_support_cut_d ω ξ H G ∧
  ∃ q₀ c₀ C₀ W₀ q₁ c₁ C₁ W₁ b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ g₀ g₁ e,
    (∃ J O P D p T V, Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ X R G J O P D p T V ∧
      Di_limit_d D p T V q₀ C₀ W₀ ∧ Wf_rel_d C₀ W₀) ∧
    (∃ J O P D p T V, Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ η X R H J O P D p T V ∧
      Di_limit_d D p T V q₁ C₁ W₁ ∧ Wf_rel_d C₁ W₁) ∧
    Ep_realizer_d Z ω X q₀ b₀ c₀ C₀ W₀ d₀ N₀ i₀ ∧ Ep_realizer_d Z ω X q₁ b₁ c₁ C₁ W₁ d₁ N₁ i₁ ∧
    Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i₀ κ ξ ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i₁ κ η ∧
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₀ N₀ Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₁ N₁ Y ∧
    (∀ z, (∃ x, Rd_entry_d x z g₀) ↔ ∃ A u, M.mem A C₀ ∧ Rd_entry_d u A q₀ ∧ Ee_node_d j u z) ∧
    (∀ z, (∃ x, Rd_entry_d x z g₁) ↔ ∃ A u, M.mem A C₁ ∧ Rd_entry_d u A q₁ ∧ Ee_node_d j u z) ∧
    (∀ x y z, Rd_entry_d x y i₀ → (Rd_entry_d y z g₀ ↔ Rd_entry_d x z j)) ∧
    (∀ x y z, Rd_entry_d x y i₁ → (Rd_entry_d y z g₁ ↔ Rd_entry_d x z j)) ∧
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e N₀ N₁ ∧
    (∀ x y, Rd_entry_d x y e ↔ ∃ z, Rd_entry_d x z g₀ ∧ Rd_entry_d y z g₁) ∧
    (∀ x y z, Rd_entry_d x y e → (Rd_entry_d x z g₀ ↔ Rd_entry_d y z g₁)) ∧
    (∀ x x' y y', Rd_entry_d x y e → Rd_entry_d x' y' e → (M.mem x x' ↔ M.mem y y')) ∧
    (∀ x y z, Rd_entry_d x y i₀ → (Rd_entry_d y z e ↔ Rd_entry_d x z i₁)) ∧
    Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N₀ e ξ η

/-- 同一原顶图的两个切点之间，实际短超幂因子的临界点恰是小切点。 -/
theoremₛ sharp4MOmega_short_window_comparison_l
    {ω κ K ξ η L X Y R j k F G H q c C W : M.Domain}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (oL : M.IsOrdinal L) (ξη : M.mem ξ η) (ηL : M.mem η L)
    (graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) F) (family : Em_source_d ω κ L X F)
    (small : Momega_support_cut_d ω ξ F G) (large : Momega_support_cut_d ω η F H)
    (left : Momega_top_isc_factor_d Z ω X Y R j κ k ξ G q c C W)
    (right : Momega_top_isc_factor_d Z ω X Y R j κ k η H q c C W) :
    Momega_short_window_comparison_d Z ω κ ξ η X Y R j G H := by
  obtain_dep ⟨limξ, J₀, O₀, P₀, D₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, system₀, limit₀, wf₀, length₀,
    b₀, d₀, N₀, i₀, _, _, _, _, _, _, _, _, real₀, _, crit₀, _⟩ := left
  obtain_dep ⟨limη, J₁, O₁, P₁, D₁, p₁, T₁, V₁, q₁, c₁, C₁, W₁, system₁, limit₁, wf₁, length₁,
    b₁, d₁, N₁, i₁, _, _, _, _, _, _, _, _, real₁, _, crit₁, _⟩ := right
  have support := limη.1.transitive ξ ξη
  have nested := momega_nested_support_cut_l Z graph support small large
  have family₁ := large.source_family_l Z family (oL.transitive η ηL)
  have family₀ := nested.source_family_l Z family₁ support
  obtain_dep ⟨b₀', d₀', N₀', _, i₀', g₀, _, _, _, _, hi₀', inj₀, mem₀, range₀, triangle₀,
    _, fix₀, _, _, real₀'⟩ := length₀
  obtain_dep ⟨b₁', d₁', N₁', _, i₁', g₁, _, _, _, _, hi₁', inj₁, mem₁, range₁, triangle₁,
    _, fix₁, _, _, real₁'⟩ := length₁
  obtain ⟨sameN₀, original₀⟩ := momega_short_realizer_readback_l Z src family₀ system₀ limit₀ wf₀ real₀ real₀'
  obtain ⟨sameN₁, original₁⟩ := momega_short_realizer_readback_l Z src family₁ system₁ limit₁ wf₁ real₁ real₁'
  subst N₀' N₁'
  have into x z (xz : Rd_entry_d x z g₀) : ∃ y, Rd_entry_d y z g₁ := by
    obtain_dep ⟨A, u, _, uA, a, B, f, pair, fB, value⟩ := (range₀ z).mp ⟨x, xz⟩
    have rep : Ep_repr_d q₀ a f A := ⟨u, B, pair, fB, uA⟩
    obtain_dep ⟨fX, n, _, ha, S, space, fn⟩ := rep.source_l Z family₀ system₀ limit₀
    obtain_dep ⟨m, hm, fm, ordered⟩ := (system₀.indices a).mp (rep.index_l Z system₀ limit₀)
    have index := (system₁.indices a).mpr ⟨m, hm, fm.mono_target_l support, ordered⟩
    obtain_dep ⟨A', hA', u', B', pair', fB', uA'⟩ := ep_repr_exists_l Z family₁ system₁ limit₁
      index (ha.mono_target_l support) space fX fn
    exact (range₁ z).mpr ⟨A', u', hA', uA', a, B', f, pair', fB', value⟩
  obtain_dep ⟨e, inj, read, mem⟩ := momega_factor_inclusion_l Z inj₀ inj₁ mem₀ mem₁ into
  have eval x y z (xy : Rd_entry_d x y e) : Rd_entry_d x z g₀ ↔ Rd_entry_d y z g₁ := by
    obtain_dep ⟨w, xw, yw⟩ := (read x y).mp xy
    exact ⟨fun xz => inj₀.1.1.2 x w z xw xz ▸ yw, fun yz => inj₁.1.1.2 y w z yw yz ▸ xw⟩
  have commute x y z (xy : Rd_entry_d x y i₀) : Rd_entry_d y z e ↔ Rd_entry_d x z i₁ := by
    have xy' := (original₀ x y).mp xy
    constructor
    · intro yz
      obtain_dep ⟨a, ya, za⟩ := (read y z).mp yz
      have xa := (triangle₀ x y a xy').mp ya
      obtain_dep ⟨z', _, xz'⟩ := hi₁'.1.1.2.2 x (hi₀'.1.1.input_mem_of_pairMember xy')
      have z'a := (triangle₁ x z' a xz').mpr xa
      exact (original₁ x z).mpr ((inj₁.2 z z' a za z'a).symm ▸ xz')
    · intro xz
      have xz' := (original₁ x z).mp xz
      obtain_dep ⟨a, _, za⟩ := inj₁.1.2.2 z (hi₁'.1.1.output_mem_of_pairMember xz')
      exact (read y z).mpr ⟨a, (triangle₀ x y a xy').mpr ((triangle₁ x z a xz').mp za), za⟩
  have edge := (commute κ ξ η crit₀.image).mpr crit₁.image
  have critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N₀ e ξ η :=
    ⟨limξ.1, inj.1.input_mem_of_pairMember edge, limη.1, edge,
      fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) ξ (eq.symm ▸ ξη),
      fun x hx => (read x x).mpr ⟨x, fix₀ x hx, fix₁ x (support x hx)⟩⟩
  exact ⟨nested, q₀, c₀, C₀, W₀, q₁, c₁, C₁, W₁, b₀, d₀, N₀, i₀, b₁, d₁, N₁, i₁, g₀, g₁, e,
    ⟨J₀, O₀, P₀, D₀, p₀, T₀, V₀, system₀, limit₀, wf₀⟩,
    ⟨J₁, O₁, P₁, D₁, p₁, T₁, V₁, system₁, limit₁, wf₁⟩,
    real₀, real₁, crit₀, crit₁, inj₀, inj₁, range₀, range₁,
    fun x y z xy => triangle₀ x y z ((original₀ x y).mp xy),
    fun x y z xy => triangle₁ x y z ((original₁ x y).mp xy), inj, read, eval, mem, commute, critical⟩

end YesMetaZFC.SetTheory.InnerModel

