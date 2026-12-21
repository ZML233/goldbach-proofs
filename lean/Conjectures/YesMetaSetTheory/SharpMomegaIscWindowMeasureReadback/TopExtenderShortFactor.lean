import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveTopCut
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.SuccessorCutpoint

/-! # 同一顶移位的短图与长图之间的实际坍塌因子

两个超幂使用同一源和同一短支撑处的测度。短代表在长系统里有同一求值，
故两条到原移位目标的求值图给出坍塌之间的实际因子。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_cut_derived_l {ω κ L X F ξ G S S₀ j : M.Domain}
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F) (family : Em_source_d ω κ L X F)
    (sub : M.MemberSubset ξ L) (cut : Momega_support_cut_d ω ξ F G)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ξ S₀) : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ ξ S₀ G := by
  have shape a : M.mem a S₀ ↔ ∃ n, M.mem n ω ∧ Fn0_d n ξ a :=
    (space a).trans (exists_congr fun _ => and_congr_right fun _ =>
      ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩)
  refine ⟨⟨fun p hp => top.1.1 p (cut.1 p hp), fun _ _ _ u v =>
    top.1.2 _ _ _ (cut.entry_l.mp u).2 (cut.entry_l.mp v).2⟩, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      obtain_dep ⟨n, hn, fn⟩ := (shape a).mp ha
      obtain_dep ⟨U, aU⟩ := family.total n a hn (fn.mono_target_l sub)
      exact ⟨U, cut.entry_l.mpr ⟨⟨n, hn, fn⟩, aU⟩⟩
    · rintro ⟨U, aU⟩
      exact (shape a).mpr (cut.entry_l.mp aU).1
  · intro a U
    constructor
    · intro aU
      obtain_dep ⟨⟨n, hn, fn⟩, old⟩ := cut.entry_l.mp aU
      obtain_dep ⟨_, m, D, fm, hD, measure⟩ := (top.2.2 a U).mp old
      have eq := fm.domain_eq_l Z.1 fn
      subst m
      exact ⟨(shape a).mpr ⟨n, hn, fn⟩, n, D, fn, hD, measure⟩
    · rintro ⟨ha, n, D, fn, hD, measure⟩
      obtain_dep ⟨m, hm, fm⟩ := (shape a).mp ha
      obtain_dep ⟨V, old⟩ := family.total m a hm (fm.mono_target_l sub)
      have same : U = V := es_value_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ⟨n, D, fn.mono_target_l sub, hD, measure⟩
        ((top.2.2 a V).mp old).2
      exact cut.entry_l.mpr ⟨⟨m, hm, fm⟩, same.symm ▸ old⟩

private theoremₛ momega_cut_coherent_l {ω κ L X F ξ G : M.Domain}
    (top : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) (sub : M.MemberSubset ξ L)
    (cut : Momega_support_cut_d ω ξ F G) : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ X G := by
  intro m n q a b U V T hm hn tX hq ha hb aV bU small
  exact top m n q a b U V T hm hn tX hq (ha.mono_target_l sub) (cp0_mono_l sub hb)
    (cut.entry_l.mp aV).2 (cut.entry_l.mp bU).2 small

/-- 一对原求值图的值域包含构造真实因子，并逐点验证它的图与隶属。 -/
theoremₛ momega_factor_inclusion_l {N T Y e h : M.Domain}
    (en : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e N Y) (ht : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h T Y)
    (em : ∀ x x' z z', Rd_entry_d x z e → Rd_entry_d x' z' e → (M.mem x x' ↔ M.mem z z'))
    (hm : ∀ y y' z z', Rd_entry_d y z h → Rd_entry_d y' z' h → (M.mem y y' ↔ M.mem z z'))
    (range : ∀ x z, Rd_entry_d x z e → ∃ y, Rd_entry_d y z h) :
    ∃ p, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p N T ∧
      (∀ x y, Rd_entry_d x y p ↔ ∃ z, Rd_entry_d x z e ∧ Rd_entry_d y z h) ∧
      ∀ x x' y y', Rd_entry_d x y p → Rd_entry_d x' y' p → (M.mem x x' ↔ M.mem y y') := by
  obtainₛ p, fn, spec := ⟪x ∈ N ↦ y ∈ T | ∃ z, Rd_entry_d(x, z, e) ∧ Rd_entry_d(y, z, h)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain_dep ⟨z, _, xz⟩ := en.1.2.2 x hx
    obtain_dep ⟨y, yz⟩ := range x z xz
    exact ⟨y, z, xz, yz⟩
  case unique =>
    rintro x _ y y' ⟨z, xz, yz⟩ ⟨z', xz', yz'⟩
    exact ht.2 y y' z' (en.1.1.2 x z z' xz xz' ▸ yz) yz'
  case bound =>
    rintro _ y _ ⟨_, _, yz⟩
    exact ht.1.input_mem_of_pairMember yz
  have read x y : Rd_entry_d x y p ↔ ∃ z, Rd_entry_d x z e ∧ Rd_entry_d y z h :=
    (spec x y).trans ⟨And.right, fun ⟨z, xz, yz⟩ => ⟨en.1.input_mem_of_pairMember xz, z, xz, yz⟩⟩
  refine ⟨p, ⟨fn, ?_⟩, read, ?_⟩
  · intro x x' y xy x'y
    obtain_dep ⟨z, xz, yz⟩ := (read x y).mp xy
    obtain_dep ⟨z', x'z', yz'⟩ := (read x' y).mp x'y
    exact en.2 x x' z' (ht.1.1.2 y z z' yz yz' ▸ xz) x'z'
  · intro x x' y y' xy x'y'
    obtain_dep ⟨z, xz, yz⟩ := (read x y).mp xy
    obtain_dep ⟨z', x'z', y'z'⟩ := (read x' y').mp x'y'
    exact (em x x' z z' xz x'z').trans (hm y y' z z' yz y'z').symm

/-- 同一源的短超幂、原长超幂及由共同求值给出的坍塌因子。 -/
noncomputable def Momega_top_short_factor_d
    (ω X Y R j κ k ξ G q c C W : M.Domain) : Prop :=
    M.IsLimitOrdinal ξ ∧
    ∃ J₀ O₀ H₀ D₀ p₀ T₀ V₀ q₀ c₀ U₀ W₀,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ X R G J₀ O₀ H₀ D₀ p₀ T₀ V₀ ∧ Di_limit_d D₀ p₀ T₀ V₀ q₀ U₀ W₀ ∧
      Wf_rel_d U₀ W₀ ∧ Ep_length_d Z ω κ ξ X R j Y q₀ c₀ U₀ W₀ ∧
      ∃ b₀ d₀ N₀ i₀ κ₀ b₁ d₁ N₁ i₁ κ₁ g₀ g₁ e,
        Ep_realizer_d Z ω X q₀ b₀ c₀ U₀ W₀ d₀ N₀ i₀ ∧ Ep_realizer_d Z ω X q b₁ c C W d₁ N₁ i₁ ∧
        Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i₀ κ κ₀ ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i₁ κ κ₁ ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₀ N₀ Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g₁ N₁ Y ∧
        (∀ y, (∃ x, Rd_entry_d x y g₀) ↔ ∃ A u, M.mem A U₀ ∧ Rd_entry_d u A q₀ ∧ Ee_node_d j u y) ∧
        (∀ y, (∃ x, Rd_entry_d x y g₁) ↔ ∃ A u, M.mem A C ∧ Rd_entry_d u A q ∧ Ee_node_d j u y) ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e N₀ N₁ ∧
        (∀ x y, Rd_entry_d x y e ↔ ∃ z, Rd_entry_d x z g₀ ∧ Rd_entry_d y z g₁) ∧
        (∀ x x' y y', Rd_entry_d x y e → Rd_entry_d x' y' e → (M.mem x x' ↔ M.mem y y')) ∧
        (∀ x y z, Rd_entry_d x y i₀ → (Rd_entry_d y z e ↔ Rd_entry_d x z i₁)) ∧
        (∀ x, M.mem x ξ → Rd_entry_d x x e) ∧ Rd_entry_d κ₀ κ₁ e ∧ M.mem ξ κ₁ ∧
        (κ₀ = ξ ↔ ∀ z, M.mem z k →
          (∃ A u, M.mem A U₀ ∧ Rd_entry_d u A q₀ ∧ Ee_node_d j u z) → M.mem z ξ)

/-- 原长图与同一短行的坍塌因子在共同支撑上固定序数，并交换临界点的像。 -/
theoremₛ sharp4MOmega_top_short_factor_l
    {ω E B α β X Y P Q j κ k L ξ K₀ R S F G J O H D p T V q c C W : M.Domain}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d E α X) (target : Ja_value_d B β Y)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (oL : M.IsOrdinal L) (bound : M.MemberSubset L k)
    (κξ : M.mem κ ξ) (ξL : M.mem ξ L) (cut : Je_cutpoint_d X κ k j ξ)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F) (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) (rows : Momega_support_cut_d ω ξ F G)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O H D p T V)
    (limit : Di_limit_d D p T V q C W) (long : Ep_length_d Z ω κ L X R j Y q c C W) :
    Momega_top_short_factor_d Z ω X Y R j κ k ξ G q c C W := by
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have sub := oL.transitive ξ ξL
  have limξ := sharp4MOmega_original_cutpoint_limit_l Z src.omega oa source ty emb crit cut ⟨κ, κξ⟩
  have shortBound : M.MemberSubset ξ k := fun x hx => bound x (sub x hx)
  have shortFamily := rows.source_family_l Z family sub
  obtain_dep ⟨S₀, space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega ξ
  have shortDerived := momega_cut_derived_l Z top family sub rows space
  have shortCoherent := momega_cut_coherent_l Z coherent sub rows
  obtain_dep ⟨J₀, O₀, H₀, D₀, p₀, T₀, V₀, q₀, c₀, U₀, W₀, system₀, limit₀, model₀, elem₀⟩ :=
    ep_ultrapower_l Z src shortFamily shortCoherent
  have evaluated := sharp4MOmega_top_factor_l Z oa ob source target src emb crit shortBound
    shortDerived shortFamily system₀ limit₀
  obtain_dep ⟨wf, short⟩ := sharp4MOmega_top_length_l Z src.omega oa ob source target emb crit
    limξ.1 κξ shortBound src shortFamily system₀ limit₀ model₀ elem₀ evaluated
  refine ⟨limξ, J₀, O₀, H₀, D₀, p₀, T₀, V₀, q₀, c₀, U₀, W₀, system₀, limit₀, wf, short, ?_⟩
  obtain_dep ⟨b₀, d₀, N₀, _, i₀, g₀, κ₀, _, _, tr₀, hi₀, inj₀, mem₀, range₀, triangle₀,
    _, fix₀, crit₀, sub₀, real₀⟩ := short
  obtain_dep ⟨b₁, d₁, N₁, _, i₁, g₁, κ₁, _, _, _, hi₁, inj₁, mem₁, range₁, triangle₁,
    _, fix₁, crit₁, sub₁, real₁⟩ := long
  have into x z (xz : Rd_entry_d x z g₀) : ∃ y, Rd_entry_d y z g₁ := by
    obtain_dep ⟨A, u, hA, edge, a, B', f, pair, fB, value⟩ := (range₀ z).mp ⟨x, xz⟩
    have rep : Ep_repr_d q₀ a f A := ⟨u, B', pair, fB, edge⟩
    obtain_dep ⟨fX, n, _, ha, Z₀, space₀, fn⟩ := rep.source_l Z shortFamily system₀ limit₀
    obtain_dep ⟨m, hm, fm, ordered⟩ := (system₀.indices a).mp (rep.index_l Z system₀ limit₀)
    have index := (system.indices a).mpr ⟨m, hm, fm.mono_target_l sub, ordered⟩
    obtain_dep ⟨A', hA', u', B'', pair', fB', edge'⟩ := ep_repr_exists_l Z family system limit
      index (ha.mono_target_l sub) space₀ fX fn
    exact (range₁ z).mpr ⟨A', u', hA', edge', a, B'', f, pair', fB', value⟩
  obtain_dep ⟨e, inj, read, mem⟩ := momega_factor_inclusion_l Z inj₀ inj₁ mem₀ mem₁ into
  have commute x y z (xy : Rd_entry_d x y i₀) : Rd_entry_d y z e ↔ Rd_entry_d x z i₁ := by
    constructor
    · intro yz
      obtain_dep ⟨a, ya, za⟩ := (read y z).mp yz
      have xa := (triangle₀ x y a xy).mp ya
      obtain_dep ⟨z', _, xz'⟩ := hi₁.1.1.2.2 x (hi₀.1.1.input_mem_of_pairMember xy)
      have za' := (triangle₁ x z' a xz').mpr xa
      exact (inj₁.2 z z' a za za').symm ▸ xz'
    · intro xz
      obtain_dep ⟨a, _, za⟩ := inj₁.1.2.2 z (hi₁.1.1.output_mem_of_pairMember xz)
      exact (read y z).mpr ⟨a, (triangle₀ x y a xy).mpr ((triangle₁ x z a xz).mp za), za⟩
  have fixed x (hx : M.mem x ξ) := (read x x).mpr ⟨x, fix₀ x hx, fix₁ x (sub x hx)⟩
  have atCritical := (commute κ κ₀ κ₁ crit₀.image).mpr crit₁.image
  have kEdge := (triangle₀ κ κ₀ k crit₀.image).mpr crit.image
  refine ⟨b₀, d₀, N₀, i₀, κ₀, b₁, d₁, N₁, i₁, κ₁, g₀, g₁, e, real₀, real₁, crit₀, crit₁,
    inj₀, inj₁, range₀, range₁, inj, read, mem, commute, fixed, atCritical, sub₁ ξ ξL, ?_⟩
  constructor
  · intro eq z zk hit
    obtain_dep ⟨x, xz⟩ := (range₀ z).mpr hit
    have xξ : M.mem x ξ := eq ▸ (mem₀ x κ₀ z k xz kEdge).mpr zk
    exact inj₀.1.1.2 x x z (fix₀ x xξ) xz ▸ xξ
  · intro closed
    apply Z.1.eq_of_same_members
    intro x
    refine ⟨fun xκ => ?_, fun xξ => sub₀ x xξ⟩
    have xN := tr₀ κ₀ (inj₀.1.input_mem_of_pairMember kEdge) x xκ
    obtain_dep ⟨z, _, xz⟩ := inj₀.1.2.2 x xN
    have zξ := closed z ((mem₀ x κ₀ z k xz kEdge).mp xκ) ((range₀ z).mp ⟨x, xz⟩)
    exact (inj₀.2 x z z xz (fix₀ z zξ)).symm ▸ zξ

end YesMetaZFC.SetTheory.InnerModel

