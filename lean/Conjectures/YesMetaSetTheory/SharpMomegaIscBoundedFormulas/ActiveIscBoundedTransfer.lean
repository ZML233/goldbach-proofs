import Conjectures.YesMetaSetTheory.SharpMomegaIscBoundedFormulas.ActiveIscBoundedFormula
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveIscWindow
import Conjectures.YesMetaSetTheory.SharpMomegaIscShortCriticalImage.TopExtenderCutImage

/-! # 原短超幂上的主动有界真值

公共查询界随两张实际常值图取像。两侧的原测度图取各自常值像，并与同一原顶
扩张子在共同查询界内相符。量词见证遍及各自模型中实际像集合的全部成员。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_isc_compile_true_l {U ω κ ξ G X : M.Domain}
    (tr : M.TransitiveSet U) (tx : M.TransitiveSet X) (uX : M.mem U X) (gU : M.mem G U)
    {n d} (p : MomegaIscBounded n) (ρ : Env M d) (args : Fin n → Term d)
    (u w k b f : Term d) (hu : u.eval ρ = U) (hw : w.eval ρ = ω) (hk : k.eval ρ = κ)
    (hb : b.eval ρ = ξ) (hf : f.eval ρ = G) (inside : ∀ i, M.mem ((args i).eval ρ) U) :
    Formula.satisfies ρ (p.compile args u w k b f) ↔
      p.sat (fun D g ζ => Momega_extender_atom_d (ZF.modelsKP Z) ω κ ξ X G D g ζ)
        (Definitional.Env.substitute ρ args) := by
  refine p.compile_sat_l Z.1 tr (fun D g ζ _ gU' _ => ?_) ρ args u w k b f hu hw hk hb hf inside
  constructor
  · rintro ⟨ζξ, atom⟩
    exact (momega_isc_bounded_atom_iff_l Z tr gU gU' (tx U uX g gU') ζξ).mp atom
  · intro atom
    exact ⟨atom.1, (momega_isc_bounded_atom_iff_l Z tr gU gU' (tx U uX g gU') atom.1).mpr atom⟩

/-- 一侧的原常值初等图在实际像参数上搬运整棵带界主动公式。 -/
theoremₛ momega_isc_bounded_constant_l
    {ω κ κ' ξ ξ' G G' U U' X N b d R S i : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (tn : M.TransitiveSet N)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) b X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d X N i)
    (ww : Rd_entry_d ω ω i) (kk : Rd_entry_d κ κ' i) (xx : Rd_entry_d ξ ξ' i)
    (gg : Rd_entry_d G G' i) (uu : Rd_entry_d U U' i) (tu : M.TransitiveSet U) (gU : M.mem G U)
    {n} (p : MomegaIscBounded n) (ρ η : Env M n)
    (images : ∀ j, Rd_entry_d (ρ.bound j) (η.bound j) i) (inside : ∀ j, M.mem (ρ.bound j) U) :
    p.sat (fun D g ζ => Momega_extender_atom_d (ZF.modelsKP Z) ω κ ξ X G D g ζ) ρ ↔
      p.sat (fun D g ζ => Momega_extender_atom_d (ZF.modelsKP Z) ω κ' ξ' N G' D g ζ) η := by
  have tU := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx tn mx mn map (n := 1) (Formula.isTransitive .newest)
    (Formula.isTransitive_freeClosed _ rfl) (Formula.isTransitive_delta0 _)
    ⟨fun _ => U, fun _ => U⟩ ⟨fun _ => U', fun _ => U'⟩ (fun _ => uu)
  simp only [Formula.satisfies_isTransitive_iff] at tU
  have tu' : M.TransitiveSet U' := tU.mp tu
  have gU' := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn gg uu).mp gU
  have inside' j := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx mn (images j) uu).mp (inside j)
  let args (j : Fin n) : Term (n + 5) := .bound j.succ.succ.succ.succ.succ
  let ρ' : Env M (n + 5) := ⟨Fin.cases U (Fin.cases ω (Fin.cases κ (Fin.cases ξ (Fin.cases G ρ.bound)))), ρ.free⟩
  let η' : Env M (n + 5) := ⟨Fin.cases U' (Fin.cases ω (Fin.cases κ' (Fin.cases ξ' (Fin.cases G' η.bound)))), η.free⟩
  let φ := p.compile args .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have closed : φ.FreeClosed := p.compile_closed_l _ _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl rfl
  have delta : φ.IsDelta0 := p.compile_delta_l ..
  have lift := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx tn mx mn map φ closed delta ρ' η'
    (Fin.cases uu (Fin.cases ww (Fin.cases kk (Fin.cases xx (Fin.cases gg images)))))
  have left : Formula.satisfies ρ' φ ↔
      p.sat (fun D g ζ => Momega_extender_atom_d (ZF.modelsKP Z) ω κ ξ X G D g ζ) ρ :=
    momega_isc_compile_true_l Z tu tx (map.1.1.input_mem_of_pairMember uu) gU p ρ' args
      .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) rfl rfl rfl rfl rfl inside
  have right : Formula.satisfies η' φ ↔
      p.sat (fun D g ζ => Momega_extender_atom_d (ZF.modelsKP Z) ω κ' ξ' N G' D g ζ) η :=
    momega_isc_compile_true_l Z tu' tn (map.1.1.output_mem_of_pairMember uu) gU' p η' args
      .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) rfl rfl rfl rfl rfl inside'
  exact left.symm.trans (lift.trans right)

/-- 共同求值因子关联的常值赋值保持并反映原两短层上的带界主动语句。 -/
theoremₛ sharp4MOmega_isc_bounded_formulas_l
    {E α X Y ω κ K R j k ξ η F G H q c C W r δ₀ δ₁ v₀ v₁ U₀ U₁ T₀ T₁ : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d E α X) (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (ξη : M.mem ξ η) (ηα : M.mem η α) (family : Em_source_d ω κ α X F)
    (window₀ : Momega_isc_rank_window_d Z E α X δ₀ ω κ ξ r G v₀ U₀ T₀)
    (window₁ : Momega_isc_rank_window_d Z E α X δ₁ ω κ η r H v₁ U₁ T₁)
    (cut₀ : Momega_support_cut_d ω ξ F G) (cut₁ : Momega_support_cut_d ω η F H)
    (left : Momega_top_isc_factor_d Z ω X Y R j κ k ξ G q c C W)
    (right : Momega_top_isc_factor_d Z ω X Y R j κ k η H q c C W) :
    ∃ q₀ c₀ C₀ W₀ q₁ c₁ C₁ W₁ b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ p₀ p₁ e κ₀ κ₁ B₀ B₁ G₀ G₁,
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
      Rd_entry_d ξ B₀ i₀ ∧ Rd_entry_d ξ B₁ i₁ ∧ Rd_entry_d B₀ B₁ e ∧
      Rd_entry_d G G₀ i₀ ∧ Rd_entry_d H G₁ i₁ ∧
      ∀ n (p : MomegaIscBounded n) (ρ η₀ η₁ : Env M n),
        (∀ a, Rd_entry_d (ρ.bound a) (η₀.bound a) i₀) →
        (∀ a, Rd_entry_d (η₀.bound a) (η₁.bound a) e) →
        (p.sat (fun D g ζ => Momega_extender_atom_d (ZF.modelsKP Z) ω κ₀ B₀ N₀ G₀ D g ζ) η₀ ↔
          p.sat (fun D g ζ => Momega_extender_atom_d (ZF.modelsKP Z) ω κ₁ B₁ N₁ G₁ D g ζ) η₁) := by
  obtain_dep ⟨limξ, J₀, O₀, P₀, A₀, u₀, S₀, V₀, q₀, c₀, C₀, W₀, sys₀, lim₀, wf₀, len₀, _⟩ := left
  obtain_dep ⟨limη, J₁, O₁, P₁, A₁, u₁, S₁, V₁, q₁, c₁, C₁, W₁, sys₁, lim₁, wf₁, len₁, _⟩ := right
  have support := limη.1.transitive ξ ξη
  have subη := oa.transitive η ηα
  have subξ := oa.transitive ξ (subη ξ ξη)
  have fam₀ := cut₀.source_family_l Z family subξ
  have fam₁ := cut₁.source_family_l Z family subη
  obtain_dep ⟨b₀, d₀, N₀, R₀, i₀, p₀, κ₀, x₀, n₀, t₀, map₀, inj₀, mem₀, ran₀, tr₀,
    _, _, crit₀, _, real₀⟩ := len₀
  obtain_dep ⟨b₁, d₁, N₁, R₁, i₁, p₁, κ₁, x₁, n₁, t₁, map₁, inj₁, mem₁, ran₁, tr₁,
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
  obtain_dep ⟨u₀X, tu₀, _, _, _, _, ξU₀, gU₀, _, _⟩ := window₀
  obtain_dep ⟨u₁X, tu₁, _, _, _, _, _, hU₁, _, _⟩ := window₁
  have tx := src.transitive
  have ξX := tx U₀ u₀X ξ ξU₀
  have gX := tx U₀ u₀X G gU₀
  have hX := tx U₁ u₁X H hU₁
  obtain_dep ⟨B₀, _, ξB₀⟩ := map₀.1.1.2.2 ξ ξX
  obtain_dep ⟨B₁, _, ξB₁⟩ := map₁.1.1.2.2 ξ ξX
  obtain_dep ⟨G₀, _, GG₀⟩ := map₀.1.1.2.2 G gX
  obtain_dep ⟨G₁, _, HG₁⟩ := map₁.1.1.2.2 H hX
  refine ⟨q₀, c₀, C₀, W₀, q₁, c₁, C₁, W₁, b₀, d₀, N₀, i₀, b₁, d₁, N₁, i₁, p₀, p₁, e, κ₀, κ₁, B₀, B₁, G₀, G₁,
    ⟨J₀, O₀, P₀, A₀, u₀, S₀, V₀, sys₀, lim₀, wf₀⟩,
    ⟨J₁, O₁, P₁, A₁, u₁, S₁, V₁, sys₁, lim₁, wf₁⟩, real₀, real₁,
    crit₀, crit₁, inj₀, inj₁, ran₀, ran₁, inj, edges, keep, commute, ξB₀, ξB₁,
    (commute ξ B₀ B₁ ξB₀).mpr ξB₁, GG₀, HG₁, ?_⟩
  intro n p ρ η₀ η₁ images₀ connected
  have images₁ a := (commute (ρ.bound a) (η₀.bound a) (η₁.bound a) (images₀ a)).mp (connected a)
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1
  obtain_dep ⟨U, uX, tu, old, inside⟩ :=
    rd_finite_enclosed_l (ZF.modelsKP Z) cl u₀X tu₀ (H :: List.ofFn ρ.bound) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨U₁, u₁X, tu₁, hU₁⟩
      · obtain ⟨m, rfl⟩ := List.mem_ofFn.mp ha
        exact ja_transitive_enclosure_l Z level (map₀.1.1.input_mem_of_pairMember (images₀ m)))
  have inside' a := inside _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨a, rfl⟩))
  obtain_dep ⟨B, _, uB⟩ := map₀.1.1.2.2 U uX
  obtain_dep ⟨B', _, uB'⟩ := map₁.1.1.2.2 U uX
  have w₀ := map₀.omega_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega tx t₀ x₀ n₀ src.omega_mem
  have w₁ := map₁.omega_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega tx t₁ x₁ n₁ src.omega_mem
  have at₀ := momega_isc_bounded_constant_l Z src.omega tx t₀ x₀ n₀ map₀
    w₀ crit₀.image ξB₀ GG₀ uB tu (old G gU₀) p ρ η₀ images₀ inside'
  have at₁ := momega_isc_bounded_constant_l Z src.omega tx t₁ x₁ n₁ map₁
    w₁ crit₁.image ξB₁ HG₁ uB' tu (inside H (List.mem_cons_self ..)) p ρ η₁ images₁ inside'
  have same D g ζ :
      Momega_extender_atom_d (ZF.modelsKP Z) ω κ ξ X G D g ζ ↔ Momega_extender_atom_d (ZF.modelsKP Z) ω κ ξ X H D g ζ :=
    (Momega_extender_atom_d.support_cut_iff_l (ZF.modelsKP Z) cut₀ limξ.1 (fun _ hx => hx)).symm.trans
      (Momega_extender_atom_d.support_cut_iff_l (ZF.modelsKP Z) cut₁ limξ.1 support)
  exact at₀.symm.trans ((p.sat_congr_l same ρ).trans at₁)

end YesMetaZFC.SetTheory.InnerModel

