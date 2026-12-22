import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.TopExtenderCutImage

/-! # 原 ISC 短超幂因子的代表元方程

两个短商保留各自的原投影和递归坍塌。比较因子的每条边恰由同一有限支撑
及同一源内函数在两份商中的坍塌值给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_isc_derived_restriction_l {ω κ L X j S F ξ G : M.Domain}
    (omega : M.IsOmega ω) (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F)
    (short : Em_source_d ω κ ξ X G) (rows : Momega_support_cut_d ω ξ F G) :
    ∃ B, Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ ξ B G := by
  obtain_dep ⟨B, support⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z omega ξ
  have finite a : M.mem a B ↔ ∃ n, M.mem n ω ∧ Fn0_d n ξ a :=
    (support a).trans (exists_congr fun _ => and_congr_right fun _ =>
      ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩)
  have value a U (aU : Rd_entry_d a U G) : Es_value_d (kp_pair_l (ZF.modelsKP Z)) j κ ξ a U := by
    obtain_dep ⟨⟨n, _, small⟩, old⟩ := rows.entry_l.mp aU
    obtain_dep ⟨_, m, D, large, hD, hU⟩ := (top.2.2 a U).mp old
    have same := large.domain_eq_l Z.1 small
    subst m
    exact ⟨n, D, small, hD, hU⟩
  refine ⟨B, ⟨fun p hp => top.1.1 p (rows.1 p hp), short.function⟩, ?_, ?_⟩
  · intro a
    refine (finite a).trans ⟨?_, fun ⟨U, aU⟩ => (rows.entry_l.mp aU).1⟩
    rintro ⟨n, hn, ha⟩
    exact short.total n a hn ha
  · intro a U
    constructor
    · intro aU
      exact ⟨(finite a).mpr (rows.entry_l.mp aU).1, value a U aU⟩
    · rintro ⟨ha, n, D, small, hD, hU⟩
      obtain_dep ⟨m, hm, hmA⟩ := (finite a).mp ha
      obtain_dep ⟨V, aV⟩ := short.total m a hm hmA
      have same := es_value_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1
        (⟨n, D, small, hD, hU⟩ : Es_value_d (kp_pair_l (ZF.modelsKP Z)) j κ ξ a U) (value a V aV)
      exact same.symm ▸ aV

/-- 在同一传递坍塌上，原长度证书的因子逐代表等于实际求值。
两个求值图同值域，故比较出的传递集自同构固定全部元素。 -/
private theoremₛ momega_isc_collapse_evaluation_l {j Y q C W N d g : M.Domain}
    (tn : M.TransitiveSet N) (wc : Wc_graph_d C W d)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) d C N) (factor : Ee_factor_d Z j Y q C W)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g N Y)
    (mem : ∀ x x' z z', Rd_entry_d x z g → Rd_entry_d x' z' g → (M.mem x x' ↔ M.mem z z'))
    (range : ∀ z, (∃ x, Rd_entry_d x z g) ↔ ∃ A u, M.mem A C ∧ Rd_entry_d u A q ∧ Ee_node_d j u z) :
    ∀ a f A x z, Ep_repr_d q a f A → Rd_entry_d A x d →
      (Rd_entry_d x z g ↔ Ee_value_d j a f z) := by
  obtain_dep ⟨raw, rawInj, rawRead, rawMem, rawValue⟩ := factor
  obtainₛ inv, inverse, invRead := ⟪invₛ(d)⟫ via bij
  obtainₛ h, fn, spec := ⟪raw ∘ inv⟫ via inverse.1.1, rawInj.1
  have edges x z : Rd_entry_d x z h ↔
      ∃ A, Rd_entry_d A x d ∧ Rd_entry_d A z raw := by
    refine (spec x z).trans ⟨?_, ?_⟩
    · rintro ⟨_, A, xA, Az⟩
      exact ⟨A, (invRead x A).mp xA, Az⟩
    · rintro ⟨A, Ax, Az⟩
      exact ⟨bij.1.1.output_mem_of_pairMember Ax, A, (invRead x A).mpr Ax, Az⟩
  have hInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h N Y := by
    refine ⟨fn, ?_⟩
    intro x x' z xz x'z
    obtain_dep ⟨A, Ax, Az⟩ := (edges x z).mp xz
    obtain_dep ⟨A', A'x', A'z⟩ := (edges x' z).mp x'z
    have same := rawInj.2 A A' z Az A'z
    exact bij.1.1.1.2 A' x x' (same ▸ Ax) A'x'
  have hMem x x' z z' (xz : Rd_entry_d x z h) (x'z' : Rd_entry_d x' z' h) :
      M.mem x x' ↔ M.mem z z' := by
    obtain_dep ⟨A, Ax, Az⟩ := (edges x z).mp xz
    obtain_dep ⟨A', A'x', A'z'⟩ := (edges x' z').mp x'z'
    exact (wc.member_l (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) bij.1.2 Ax A'x').symm.trans
      (rawMem A A' z z' Az A'z')
  have sameRange z : (∃ x, Rd_entry_d x z h) ↔ (∃ x, Rd_entry_d x z g) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, xz⟩
      obtain_dep ⟨A, _, Az⟩ := (edges x z).mp xz
      obtain_dep ⟨hA, node, edge, value⟩ := (rawRead A z).mp Az
      exact (range z).mpr ⟨A, node, hA, edge, value⟩
    · rintro ⟨x, xz⟩
      obtain_dep ⟨A, node, hA, edge, value⟩ := (range z).mp ⟨x, xz⟩
      obtain_dep ⟨y, _, Ay⟩ := bij.1.1.2.2 A hA
      exact ⟨y, (edges y z).mpr ⟨A, Ay, (rawRead A z).mpr ⟨hA, node, edge, value⟩⟩⟩
  obtain_dep ⟨aut, autInj, autRead, autMem⟩ := momega_factor_inclusion_l Z hInj inj hMem mem
    (fun x z xz => (sameRange z).mp ⟨x, xz⟩)
  have covers x (hx : M.mem x N) : ∃ y, Rd_entry_d y x aut := by
    obtain_dep ⟨z, _, xz⟩ := inj.1.2.2 x hx
    obtain_dep ⟨y, yz⟩ := (sameRange z).mpr ⟨x, xz⟩
    exact ⟨y, (autRead y x).mpr ⟨z, yz, xz⟩⟩
  have fixed := (mem_embedding_fixed_l Z tn autInj autMem tn covers).2
  have same x z (hx : M.mem x N) : Rd_entry_d x z g ↔ Rd_entry_d x z h := by
    obtain_dep ⟨w, xh, xg⟩ := (autRead x x).mp (fixed x hx)
    exact ⟨fun xz => inj.1.1.2 x w z xg xz ▸ xh, fun xz => hInj.1.1.2 x w z xh xz ▸ xg⟩
  intro a f A x z rep Ax
  obtain_dep ⟨node, B, tag, fB, nodeA⟩ := rep
  refine (same x z (bij.1.1.output_mem_of_pairMember Ax)).trans ((edges x z).trans ⟨?_, ?_⟩)
  · rintro ⟨A', A'x, A'z⟩
    exact rawValue node a B f A z nodeA tag fB (bij.1.2 A' A x A'x Ax ▸ A'z)
  · intro value
    exact ⟨A, Ax, (rawRead A z).mpr
      ⟨bij.1.1.input_mem_of_pairMember Ax, node, nodeA, a, B, f, tag, fB, value⟩⟩

private theoremₛ momega_isc_quotient_graph_l
    {A₀ q₀ C₀ W₀ N₀ h₀ A₁ q₁ C₁ W₁ N₁ h₁ e : M.Domain}
    (proj₀ : Fn0_d A₀ C₀ q₀) (proj₁ : Fn0_d A₁ C₁ q₁)
    (wc₀ : Wc_graph_d C₀ W₀ h₀) (bij₀ : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) h₀ C₀ N₀)
    (wc₁ : Wc_graph_d C₁ W₁ h₁) (bij₁ : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) h₁ C₁ N₁)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e N₀ N₁)
    (keep : ∀ x x' y y', Rd_entry_d x y e → Rd_entry_d x' y' e → (M.mem x x' ↔ M.mem y y'))
    (represent : ∀ x y, Rd_entry_d x y e ↔ ∃ a f A B,
      Ep_repr_d q₀ a f A ∧ Ep_repr_d q₁ a f B ∧ Rd_entry_d A x h₀ ∧ Rd_entry_d B y h₁) :
    ∃ r, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) r C₀ C₁ ∧
      (∀ A B, Rd_entry_d A B r ↔ ∃ a f, Ep_repr_d q₀ a f A ∧ Ep_repr_d q₁ a f B) ∧
      (∀ A B x y, Rd_entry_d A x h₀ → Rd_entry_d B y h₁ → (Rd_entry_d A B r ↔ Rd_entry_d x y e)) ∧
      ∀ A A' B B', Rd_entry_d A B r → Rd_entry_d A' B' r → (Rd_entry_d A A' W₀ ↔ Rd_entry_d B B' W₁) := by
  obtainₛ inv, inverse, invRead := ⟪invₛ(h₁)⟫ via bij₁
  obtainₛ m, mf, ms := ⟪e ∘ h₀⟫ via bij₀.1.1, inj.1
  obtainₛ r, rf, rs := ⟪inv ∘ m⟫ via mf, inverse.1.1
  have edges A B : Rd_entry_d A B r ↔
      ∃ x y, Rd_entry_d A x h₀ ∧ Rd_entry_d B y h₁ ∧ Rd_entry_d x y e := by
    refine (rs A B).trans ⟨?_, ?_⟩
    · rintro ⟨_, y, Ay, yB⟩
      obtain_dep ⟨_, x, Ax, xy⟩ := (ms A y).mp Ay
      exact ⟨x, y, Ax, (invRead y B).mp yB, xy⟩
    · rintro ⟨x, y, Ax, By, xy⟩
      have hA := bij₀.1.1.input_mem_of_pairMember Ax
      exact ⟨hA, y, (ms A y).mpr ⟨hA, x, Ax, xy⟩, (invRead y B).mpr By⟩
  refine ⟨r, ⟨rf, ?_⟩, ?_, ?_, ?_⟩
  · intro A A' B AB A'B
    obtain_dep ⟨x, y, Ax, By, xy⟩ := (edges A B).mp AB
    obtain_dep ⟨x', y', A'x', By', x'y'⟩ := (edges A' B).mp A'B
    have sameY := bij₁.1.1.1.2 B y y' By By'
    have sameX := inj.2 x x' y' (sameY ▸ xy) x'y'
    exact bij₀.1.2 A A' x' (sameX ▸ Ax) A'x'
  · intro A B
    refine (edges A B).trans ⟨?_, ?_⟩
    · rintro ⟨x, y, Ax, By, xy⟩
      obtain_dep ⟨a, f, A', B', left, right, A'x, B'y⟩ := (represent x y).mp xy
      have sameA := bij₀.1.2 A' A x A'x Ax
      have sameB := bij₁.1.2 B' B y B'y By
      exact ⟨a, f, sameA ▸ left, sameB ▸ right⟩
    · rintro ⟨a, f, left, right⟩
      have ⟨_, _, _, _, uA⟩ := left
      have ⟨_, _, _, _, vB⟩ := right
      obtain_dep ⟨x, _, Ax⟩ := bij₀.1.1.2.2 A (proj₀.bound_l uA).2
      obtain_dep ⟨y, _, By⟩ := bij₁.1.1.2.2 B (proj₁.bound_l vB).2
      exact ⟨x, y, Ax, By, (represent x y).mpr ⟨a, f, A, B, left, right, Ax, By⟩⟩
  · intro A B x y Ax By
    refine (edges A B).trans ⟨?_, fun xy => ⟨x, y, Ax, By, xy⟩⟩
    rintro ⟨x', y', Ax', By', x'y'⟩
    have sameX := bij₀.1.1.1.2 A x' x Ax' Ax
    have sameY := bij₁.1.1.1.2 B y' y By' By
    exact sameX ▸ sameY ▸ x'y'
  · intro A A' B B' AB A'B'
    obtain_dep ⟨x, y, Ax, By, xy⟩ := (edges A B).mp AB
    obtain_dep ⟨x', y', A'x', B'y', x'y'⟩ := (edges A' B').mp A'B'
    exact (wc₀.member_l (fn0_of_function_l (ZF.modelsKP Z) bij₀.1.1) bij₀.1.2 Ax A'x').trans
      ((keep x x' y y' xy x'y').trans
        (wc₁.member_l (fn0_of_function_l (ZF.modelsKP Z) bij₁.1.1) bij₁.1.2 By B'y').symm)

/-- 两个原 ISC 短商的比较给出实际商图和坍塌因子。
商图的边恰由同一支撑与同一源函数给出，并和原坍塌交换。 -/
theoremₛ sharp4MOmega_short_isc_representation_factor_l
    {E B α β X Y P Q ω κ k K R j ξ η L S F G H q c C W : M.Domain}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d E α X) (target : Ja_value_d B β Y)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (oL : M.IsOrdinal L) (ξη : M.mem ξ η) (ηL : M.mem η L)
    (bound : M.MemberSubset L k)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F) (family : Em_source_d ω κ L X F)
    (leftCut : Momega_support_cut_d ω ξ F G) (rightCut : Momega_support_cut_d ω η F H)
    (left : Momega_top_isc_factor_d Z ω X Y R j κ k ξ G q c C W)
    (right : Momega_top_isc_factor_d Z ω X Y R j κ k η H q c C W) :
    ∃ q₀ c₀ C₀ W₀ q₁ c₁ C₁ W₁,
      (∃ J O P D p T V, Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ X R G J O P D p T V ∧
        Di_limit_d D p T V q₀ C₀ W₀ ∧ Wf_rel_d C₀ W₀) ∧
      (∃ J O P D p T V, Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ η X R H J O P D p T V ∧
        Di_limit_d D p T V q₁ C₁ W₁ ∧ Wf_rel_d C₁ W₁) ∧
      ∃ b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ g₀ g₁ h₀ h₁ e r,
        Ep_realizer_d Z ω X q₀ b₀ c₀ C₀ W₀ d₀ N₀ i₀ ∧
        Ep_realizer_d Z ω X q₁ b₁ c₁ C₁ W₁ d₁ N₁ i₁ ∧
        Wc_graph_d C₀ W₀ h₀ ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) h₀ C₀ N₀ ∧
        Wc_graph_d C₁ W₁ h₁ ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) h₁ C₁ N₁ ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₀ N₀ Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₁ N₁ Y ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e N₀ N₁ ∧
        (∀ x y, Rd_entry_d x y e ↔ ∃ z, Rd_entry_d x z g₀ ∧ Rd_entry_d y z g₁) ∧
        (∀ x x' y y', Rd_entry_d x y e → Rd_entry_d x' y' e → (M.mem x x' ↔ M.mem y y')) ∧
        (∀ x y, Rd_entry_d x y e ↔ ∃ a f A B,
          Ep_repr_d q₀ a f A ∧ Ep_repr_d q₁ a f B ∧ Rd_entry_d A x h₀ ∧ Rd_entry_d B y h₁) ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) r C₀ C₁ ∧
        (∀ A B, Rd_entry_d A B r ↔ ∃ a f, Ep_repr_d q₀ a f A ∧ Ep_repr_d q₁ a f B) ∧
        (∀ A B x y, Rd_entry_d A x h₀ → Rd_entry_d B y h₁ → (Rd_entry_d A B r ↔ Rd_entry_d x y e)) ∧
        ∀ A A' B B', Rd_entry_d A B r → Rd_entry_d A' B' r → (Rd_entry_d A A' W₀ ↔ Rd_entry_d B B' W₁) := by
  obtain_dep ⟨_, J₀, O₀, P₀, D₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, sys₀, lim₀, wf₀, length₀, _⟩ := left
  obtain_dep ⟨limη, J₁, O₁, P₁, D₁, p₁, T₁, V₁, q₁, c₁, C₁, W₁, sys₁, lim₁, wf₁, length₁, _⟩ := right
  have support := limη.1.transitive ξ ξη
  have ηsub := oL.transitive η ηL
  have ξsub : M.MemberSubset ξ L := fun a ha => ηsub a (support a ha)
  have family₀ := leftCut.source_family_l Z family ξsub
  have family₁ := rightCut.source_family_l Z family ηsub
  obtain_dep ⟨_, derived₀⟩ := momega_isc_derived_restriction_l Z src.omega top family₀ leftCut
  obtain_dep ⟨_, derived₁⟩ := momega_isc_derived_restriction_l Z src.omega top family₁ rightCut
  have raw₀ := sharp4MOmega_top_factor_l Z oa ob source target src emb crit
    (fun a ha => bound a (ξsub a ha)) derived₀ family₀ sys₀ lim₀
  have raw₁ := sharp4MOmega_top_factor_l Z oa ob source target src emb crit
    (fun a ha => bound a (ηsub a ha)) derived₁ family₁ sys₁ lim₁
  obtain_dep ⟨b₀, d₀, N₀, _, i₀, g₀, _, _, _, tn₀, _, inj₀, mem₀, range₀, _, _, _, _, _, real₀⟩ := length₀
  obtain_dep ⟨b₁, d₁, N₁, _, i₁, g₁, _, _, _, tn₁, _, inj₁, mem₁, range₁, _, _, _, _, _, real₁⟩ := length₁
  have ⟨_, h₀, _, _, wc₀, bij₀, _, _⟩ := real₀
  have ⟨_, h₁, _, _, wc₁, bij₁, _, _⟩ := real₁
  have read₀ := momega_isc_collapse_evaluation_l Z tn₀ wc₀ bij₀ raw₀ inj₀ mem₀ range₀
  have read₁ := momega_isc_collapse_evaluation_l Z tn₁ wc₁ bij₁ raw₁ inj₁ mem₁ range₁
  have lift x z (xz : Rd_entry_d x z g₀) :
      ∃ a f A B y, Ep_repr_d q₀ a f A ∧ Ep_repr_d q₁ a f B ∧
        Rd_entry_d A x h₀ ∧ Rd_entry_d B y h₁ ∧ Rd_entry_d y z g₁ := by
    obtain_dep ⟨A, hA, Ax⟩ := bij₀.2 x (inj₀.1.input_mem_of_pairMember xz)
    obtain_dep ⟨n, a, D, f, hn, haJ, ha, hD, hfX, hf, repr₀⟩ :=
      ep_repr_surjective_l Z family₀ sys₀ lim₀ hA
    obtain_dep ⟨m, hm, finite, ordered⟩ := (sys₀.indices a).mp haJ
    have index := (sys₁.indices a).mpr ⟨m, hm, finite.mono_target_l support, ordered⟩
    obtain_dep ⟨B, hB, repr₁⟩ := ep_repr_exists_l Z family₁ sys₁ lim₁
      index (ha.mono_target_l support) hD hfX hf
    obtain_dep ⟨y, _, By⟩ := bij₁.1.1.2.2 B hB
    have picked := (read₀ a f A x z repr₀ Ax).mp xz
    exact ⟨a, f, A, B, y, repr₀, repr₁, Ax, By, (read₁ a f B y z repr₁ By).mpr picked⟩
  obtain_dep ⟨e, inj, graph, keep⟩ := momega_factor_inclusion_l Z inj₀ inj₁ mem₀ mem₁ (by
    intro x z xz
    obtain_dep ⟨_, _, _, _, y, _, _, _, _, yz⟩ := lift x z xz
    exact ⟨y, yz⟩)
  have represent x y : Rd_entry_d x y e ↔ ∃ a f A B,
      Ep_repr_d q₀ a f A ∧ Ep_repr_d q₁ a f B ∧ Rd_entry_d A x h₀ ∧ Rd_entry_d B y h₁ := by
    constructor
    · intro xy
      obtain_dep ⟨z, xz, yz⟩ := (graph x y).mp xy
      obtain_dep ⟨a, f, A, B, y', repr₀, repr₁, Ax, By', y'z⟩ := lift x z xz
      exact ⟨a, f, A, B, repr₀, repr₁, Ax, inj₁.2 y' y z y'z yz ▸ By'⟩
    · rintro ⟨a, f, A, B, repr₀, repr₁, Ax, By⟩
      obtain_dep ⟨z, _, xz⟩ := inj₀.1.2.2 x (bij₀.1.1.output_mem_of_pairMember Ax)
      exact (graph x y).mpr ⟨z, xz, (read₁ a f B y z repr₁ By).mpr ((read₀ a f A x z repr₀ Ax).mp xz)⟩
  obtain_dep ⟨r, rInj, rRead, square, rMem⟩ := momega_isc_quotient_graph_l Z lim₀.projection lim₁.projection
    wc₀ bij₀ wc₁ bij₁ inj keep represent
  exact ⟨q₀, c₀, C₀, W₀, q₁, c₁, C₁, W₁,
    ⟨J₀, O₀, P₀, D₀, p₀, T₀, V₀, sys₀, lim₀, wf₀⟩,
    ⟨J₁, O₁, P₁, D₁, p₁, T₁, V₁, sys₁, lim₁, wf₁⟩,
    b₀, d₀, N₀, i₀, b₁, d₁, N₁, i₁, g₀, g₁, h₀, h₁, e, r,
    real₀, real₁, wc₀, bij₀, wc₁, bij₁, inj₀, inj₁, inj, graph, keep, represent, rInj, rRead, square, rMem⟩

end YesMetaZFC.SetTheory.InnerModel

