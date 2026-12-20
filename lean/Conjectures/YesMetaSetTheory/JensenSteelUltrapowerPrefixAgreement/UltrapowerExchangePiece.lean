import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedValue
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply

/-! # 交换截点以下的共同超幂层

同一个低传递层的有界函数代表组成背景中的一个集合。只要求两源
在这些函数图上一致。把共同的代表关系分别坍塌为实际常值像，
由递归唯一性认出两个像层及其中常值像的值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_exchange_measure_range_l {ω κ L X F : M.Domain}
    (family : Em_source_d ω κ L X F) : ∃ V, M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) V F := by
  obtain_dep ⟨U, unionF⟩ := KP.exists_union (ZF.modelsKP Z) F
  obtain_dep ⟨C, unionU⟩ := KP.exists_union (ZF.modelsKP Z) U
  have coordinates {a b : M.Domain} (entry : Rd_entry_d a b F) :
      M.mem a C ∧ M.mem b C :=
    rd_entry_bound_l (M := M) unionF unionU entry
  obtainₛ G, pairs := ⟪p ∈ F | ∃ a ∈ C, ∃ b ∈ C, kpair0_sat_l(p, a, b)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have entries a b : Rd_entry_d a b G ↔ Rd_entry_d a b F := by
    constructor
    · rintro ⟨p, pair, hp⟩
      exact ⟨p, pair, ((pairs p).mp hp).1⟩
    · intro entry
      have bounds := coordinates entry
      obtain_dep ⟨p, pair, hp⟩ := entry
      exact ⟨p, pair, (pairs p).mpr ⟨hp, a, bounds.1, b, bounds.2, pair⟩⟩
  have fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G := by
    refine ⟨?_, fun a b c hab hac =>
      family.function a b c ((entries a b).mp hab) ((entries a c).mp hac)⟩
    intro p hp
    obtain_dep ⟨_, a, _, b, _, pair⟩ := (pairs p).mp hp
    exact ⟨a, b, pair⟩
  obtainₛ A, domain := ⟪a ∈ C | ∃ b ∈ C, rd_entry0_sat_l(a, b, F)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have dom : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) A G := by
    intro a
    constructor
    · intro ha
      obtain_dep ⟨_, b, _, entry⟩ := (domain a).mp ha
      exact ⟨b, (entries a b).mpr entry⟩
    · rintro ⟨b, entry⟩
      have original := (entries a b).mp entry
      have bounds := coordinates original
      exact (domain a).mpr ⟨bounds.1, b, bounds.2, original⟩
  obtain_dep ⟨V, range⟩ := ZF.exists_range_of_setFunction Z (kp_pair_l (ZF.modelsKP Z)) fn dom
  exact ⟨V, fun b => (range b).trans (exists_congr fun a => entries a b)⟩

private theoremₛ js_exchange_rep_collapse_l
    {ω κ K L X R F J O T A p maps rel q C W B G D V P Q e Y i j : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O T A p maps rel)
    (limit : Di_limit_d A p maps rel q C W)
    (wc : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (constants : Ep_constants_d X q i) (comp : It_comp_d i e j)
    (hB : M.mem B X) (image : Rd_entry_d B G j) (trG : M.TransitiveSet G)
    (nodes : ∀ u, M.mem u D ↔ Eb_node_d ω κ L K B J X X u)
    (measures : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) V F)
    (memRead : ∀ x y, Rd_entry_d x y P ↔ M.mem x B ∧ M.mem y B ∧ M.mem x y)
    (edgeRead : ∀ u v a f b g, M.mem u D → M.mem v D → KPair_d M u a f → KPair_d M v b g →
      (Rd_entry_d u v Q ↔ Eb_edge_d ω κ L B J K V P F a f b g)) :
    ∃ h, Wc_map_d D Q G h ∧
      ∀ u x, Rd_entry_d u x h ↔ M.mem u D ∧ ∃ a f, KPair_d M u a f ∧ Ep_value_d q e a f x := by
  obtain_dep ⟨c, code⟩ := source.code
  have into := source.transitive B hB
  have space (n D : M.Domain) (hn : M.mem n ω) :=
    eb_space_iff_l (ZF.modelsKP Z) (source.finite_l (ZF.modelsKP Z)) (D := D) hn
  have readRel x y (hx : M.mem x B) (hy : M.mem y B) : Rd_entry_d x y P ↔ Rd_entry_d x y R :=
    (memRead x y).trans ⟨fun h => (code.2 x y).mpr ⟨into x hx, into y hy, h.2.2⟩,
      fun h => ⟨hx, hy, ((code.2 x y).mp h).2.2⟩⟩
  obtain_dep ⟨v, vf, values⟩ := eb_projection_l Z source family system limit into
    (fun u hu => (nodes u).mp hu)
  obtain_dep ⟨H, hBH, hHG⟩ := (comp.2 B G).mp image
  obtain_dep ⟨t, a₀, E₀, f₀, D₀, _, sf₀, cf₀, hf₀, pt, tH⟩ := constants B H hBH
  have constant : Ep_repr_d q a₀ f₀ H := ⟨t, E₀, pt, hf₀, tH⟩
  have fn₀ := sf₀.function_l source.transitive
  obtain_dep ⟨_, n₀, hn₀, ha₀, D₁, space₀, fn₁⟩ := constant.source_l Z family system limit
  have eqD := fn₁.domain_eq_l Z.1 fn₀
  subst D₁
  have cover E : (∃ u, M.mem u D ∧ Rd_entry_d u E v) ↔ Rd_entry_d E H W := by
    constructor
    · rintro ⟨u, hu, huE⟩
      obtain_dep ⟨a, _, f, _, pair, n, hn, P₀, _, ha, form, fn⟩ := (nodes u).mp hu
      obtain_dep ⟨_, a', f', pair', rep⟩ := (values u E).mp huE
      obtain ⟨eqA, eqF⟩ := kpair_injective_l M pair' pair
      subst a' f'
      exact ep_repr_bound_mem_l Z source family system limit fn₀ cf₀ constant hB
        hn ha ((space n P₀ hn).mp form) fn rep
    · intro edge
      obtain_dep ⟨n, a, P₀, f, hn, haJ, ha, form, hf, fn, rep⟩ :=
        ep_repr_bounded_l Z source family system limit hn₀ ha₀ space₀ fn₀ cf₀ constant hB edge
      obtain_dep ⟨u, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a f
      have hu := (nodes u).mpr
        ⟨a, haJ, f, hf, pair, n, hn, P₀, source.space_mem_l Z hn form, ha,
          (space n P₀ hn).mpr form, fn⟩
      exact ⟨u, hu, (values u E).mpr ⟨hu, a, f, pair, rep⟩⟩
  have compare u w E H' (hu : Rd_entry_d u E v) (hw : Rd_entry_d w H' v) :
      Rd_entry_d u w Q ↔ Rd_entry_d E H' W := by
    obtain_dep ⟨hud, a, f, pair, fv⟩ := (values u E).mp hu
    obtain_dep ⟨hwd, b, g, pair', gv⟩ := (values w H').mp hw
    obtain_dep ⟨a', _, f', _, tag, _, _, P₀, _, _, _, ff⟩ := (nodes u).mp hud
    obtain_dep ⟨b', _, g', _, tag', _, _, P₁, _, _, _, gf⟩ := (nodes w).mp hwd
    obtain ⟨eqA, eqF⟩ := kpair_injective_l M tag pair
    obtain ⟨eqB, eqG⟩ := kpair_injective_l M tag' pair'
    subst a' f' b' g'
    exact (edgeRead u w a f b g hud hwd pair pair').trans
      (eb_edge_iff_l Z source family system limit into
        (fun a U h => (measures U).mpr ⟨a, h⟩) readRel ff gf fv gv)
  obtainₛ h, fn, composed := ⟪e ∘ v⟫ via (fn0_function_l (ZF.modelsKP Z) vf), bij.1.1
  have collapse {a b x y : M.Domain} (ha : Rd_entry_d a x e) (hb : Rd_entry_d b y e) :
      Rd_entry_d a b W ↔ M.mem x y :=
    wc.member_l (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) bij.1.2 ha hb
  have bound u x (hux : Rd_entry_d u x h) : M.mem x G := by
    obtain_dep ⟨hu, E, huE, hEx⟩ := (composed u x).mp hux
    exact (collapse hEx hHG).mp ((cover E).mp ⟨u, hu, huE⟩)
  have onto x (hx : M.mem x G) : ∃ u, M.mem u D ∧ Rd_entry_d u x h := by
    obtain_dep ⟨E, _, edge, hEx⟩ := ((wc.2 H G hHG).2.2 x).mp hx
    obtain_dep ⟨u, hu, huE⟩ := (cover E).mpr edge
    exact ⟨u, hu, (composed u x).mpr ⟨hu, E, huE, hEx⟩⟩
  have member u w x y (hx : Rd_entry_d u x h) (hy : Rd_entry_d w y h) :
      Rd_entry_d u w Q ↔ M.mem x y := by
    obtain_dep ⟨_, E, huE, hEx⟩ := (composed u x).mp hx
    obtain_dep ⟨_, H', hwH, hHy⟩ := (composed w y).mp hy
    exact (compare u w E H' huE hwH).trans (collapse hEx hHy)
  refine ⟨h, ⟨trG, (fn0_of_function_l (ZF.modelsKP Z) fn).retarget_l bound, onto, ?_⟩, ?_⟩
  · intro u _ x _ hux y hy
    constructor
    · intro hyx
      obtain_dep ⟨w, hw, hwy⟩ := onto y hy
      exact ⟨w, hw, (member w u y x hwy hux).mpr hyx, hwy⟩
    · rintro ⟨w, _, edge, hwy⟩
      exact (member w u y x hwy hux).mp edge
  · intro u x
    refine (composed u x).trans ⟨?_, ?_⟩
    · rintro ⟨hu, E, huE, hEx⟩
      obtain_dep ⟨_, a, f, pair, fv⟩ := (values u E).mp huE
      exact ⟨hu, a, f, pair, E, fv, hEx⟩
    · rintro ⟨hu, a, f, pair, E, fv, hEx⟩
      exact ⟨hu, E, (values u E).mpr ⟨hu, a, f, pair, fv⟩, hEx⟩

/-- 两源有同一个低传递层及在其中取值的原函数时，同一派生分量形成的
两份实际超幂识别该层的像。对共同层内每个对象，常值图也逐项相同。 -/
theoremₛ js_ultrapower_exchange_piece_l
    {ω κ K K' L F X R X' R' c c' d d' Y S Y' S' j j' B B₀ B₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (family : Em_source_d ω κ L X F) (agree : Ea_agree_d ω κ X X')
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hm' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R')
    (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (hn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j) (ultra' : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c' d' j')
    (hB : M.mem B X) (hB' : M.mem B X') (trB : M.TransitiveSet B)
    (common : ∀ n D f, M.mem n ω → Ep_space_d κ n D → Fn0_d D B f → (M.mem f X ↔ M.mem f X'))
    (image : Rd_entry_d B B₀ j) (image' : Rd_entry_d B B₁ j') :
    B₀ = B₁ ∧ ∀ x y, M.mem x B → (Rd_entry_d x y j ↔ Rd_entry_d x y j') := by
  have trY := ultra.transitive_l Z hn.1
  have trY' := ultra'.transitive_l Z hn'.1
  obtain_dep ⟨X₀, R₀, Y₀, S₀, J, O, T, A, p, maps, rel, q, a, C, W, i, e,
    mx, my, system, limit, _, wc, bij, _, _, constants, hj, comp⟩ := ultra
  obtain_dep ⟨X₁, R₁, Y₁, S₁, J', O', T', A', p', maps', rel', q', a', C', W', i', e',
    mx', my', system', limit', _, wc', bij', _, _, constants', hj', comp'⟩ := ultra'
  obtain ⟨eqX, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx.1 hm.1
  obtain ⟨eqY, eqS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my.1 hn.1
  obtain ⟨eqX', eqR'⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx'.1 hm'.1
  obtain ⟨eqY', eqS'⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my'.1 hn'.1
  subst X₀ R₀ Y₀ S₀ X₁ R₁ Y₁ S₁
  have eqJ := Z.1.eq_of_same_members J' J (fun a => (system'.indices a).trans (system.indices a).symm)
  have eqK := Z.1.eq_of_same_members K' K (fun f =>
    ((source'.finite_l (ZF.modelsKP Z)) f).trans ((source.finite_l (ZF.modelsKP Z)) f).symm)
  subst J' K'
  have family' := family.transfer_l agree
  obtainₛ P₀, box := ⟪J × X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ D, keep := ⟪u ∈ P₀ | Eb_node_d(ω, κ, L, K, B, J, X, X, u)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have keepLeft u : M.mem u D ↔ Eb_node_d ω κ L K B J X X u := by
    refine (keep u).trans ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain_dep ⟨a, ha, f, hf, pair, _⟩ := h
    exact (box u).mpr ⟨a, ha, f, hf, pair⟩
  have keepRight u : M.mem u D ↔ Eb_node_d ω κ L K B J X' X' u := by
    rw [keepLeft u]
    constructor
    · rintro ⟨a, ha, f, hf, pair, n, hn, P, _, ran, sp, fn⟩
      have form := (eb_space_iff_l (ZF.modelsKP Z) (source.finite_l (ZF.modelsKP Z)) hn).mp sp
      exact ⟨a, ha, f, (common n P f hn form fn).mp hf, pair, n, hn, P,
        source'.space_mem_l Z hn form, ran, sp, fn⟩
    · rintro ⟨a, ha, f, hf, pair, n, hn, P, _, ran, sp, fn⟩
      have form := (eb_space_iff_l (ZF.modelsKP Z) (source.finite_l (ZF.modelsKP Z)) hn).mp sp
      exact ⟨a, ha, f, (common n P f hn form fn).mpr hf, pair, n, hn, P,
        source.space_mem_l Z hn form, ran, sp, fn⟩
  obtainₛ M₀, pairs := ⟪B × B⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ P, membership := ⟪r ∈ M₀ | ∃ x ∈ B, ∃ y ∈ B, kpair0_sat_l(r, x, y) ∧ x ∈ y⟫ using (kp_pair_l (ZF.modelsKP Z))
  have memRead x y : Rd_entry_d x y P ↔ M.mem x B ∧ M.mem y B ∧ M.mem x y := by
    constructor
    · rintro ⟨r, pair, hr⟩
      obtain_dep ⟨_, x', hx, y', hy, pair', hxy⟩ := (membership r).mp hr
      obtain ⟨eqX, eqY⟩ := kpair_injective_l M pair' pair
      subst x' y'
      exact ⟨hx, hy, hxy⟩
    · rintro ⟨hx, hy, hxy⟩
      obtain_dep ⟨r, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total x y
      exact ⟨r, pair, (membership r).mpr ⟨(pairs r).mpr ⟨x, hx, y, hy, pair⟩, x, hx, y, hy, pair, hxy⟩⟩
  obtain_dep ⟨V, measures⟩ := js_exchange_measure_range_l Z family
  obtainₛ D₂, prod := ⟪D × D⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ Q, edges := ⟪r ∈ D₂ | ∃ u ∈ D, ∃ v ∈ D, kpair0_sat_l(r, u, v) ∧
    Eb_link_d(ω, κ, L, B, J, K, V, P, F, X, u, v)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have edgeRead u v a f b g (hu : M.mem u D) (hv : M.mem v D)
      (pair : KPair_d M u a f) (pair' : KPair_d M v b g) :
      Rd_entry_d u v Q ↔ Eb_edge_d ω κ L B J K V P F a f b g := by
    constructor
    · rintro ⟨r, tag, hr⟩
      obtain_dep ⟨_, u', _, v', _, tag', link⟩ := (edges r).mp hr
      obtain ⟨eqU, eqV⟩ := kpair_injective_l M tag' tag
      subst u' v'
      obtain_dep ⟨a', _, f', _, b', _, g', _, up, vp, edge⟩ := link
      obtain ⟨eqA, eqF⟩ := kpair_injective_l M up pair
      obtain ⟨eqB, eqG⟩ := kpair_injective_l M vp pair'
      subst a' f' b' g'
      exact edge
    · intro edge
      obtain_dep ⟨a', ha, f', hf, up, _⟩ := (keepLeft u).mp hu
      obtain_dep ⟨b', hb, g', hg, vp, _⟩ := (keepLeft v).mp hv
      obtain ⟨eqA, eqF⟩ := kpair_injective_l M up pair
      obtain ⟨eqB, eqG⟩ := kpair_injective_l M vp pair'
      subst a' f' b' g'
      obtain_dep ⟨r, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total u v
      exact ⟨r, tag, (edges r).mpr ⟨(prod r).mpr ⟨u, hu, v, hv, tag⟩, u, hu, v, hv, tag,
        a, ha, f, hf, b, hb, g, hg, pair, pair', edge⟩⟩
  have trans₀ := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive trY hm hn hj (n := 1)
    (Formula.isTransitive .newest) (by simp -implicitDefEqProofs) (Formula.isTransitive_delta0 _)
    ⟨fun _ => B, fun _ => B⟩ ⟨fun _ => B₀, fun _ => B₀⟩ (fun _ => image)
  have trans₁ := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z source'.omega source'.transitive trY' hm' hn' hj' (n := 1)
    (Formula.isTransitive .newest) (by simp -implicitDefEqProofs) (Formula.isTransitive_delta0 _)
    ⟨fun _ => B, fun _ => B⟩ ⟨fun _ => B₁, fun _ => B₁⟩ (fun _ => image')
  simp only [Formula.satisfies_isTransitive_iff] at trans₀ trans₁
  obtain_dep ⟨h, map, trace⟩ := js_exchange_rep_collapse_l Z
    source family system limit wc bij constants comp hB image (trans₀.mp trB)
    keepLeft measures memRead edgeRead
  obtain_dep ⟨h', map', trace'⟩ := js_exchange_rep_collapse_l Z
    source' family' system' limit' wc' bij' constants' comp' hB' image' (trans₁.mp trB)
    keepRight measures memRead edgeRead
  have same := map.graph_unique_l Z map'
  refine ⟨map.unique_l Z map', ?_⟩
  have transport x y (hx : M.mem x B) (hxy : Rd_entry_d x y j) : Rd_entry_d x y j' := by
    obtain_dep ⟨H, hxH, hHy⟩ := (comp.2 x y).mp hxy
    obtain_dep ⟨u, a, E, f, P₀, _, sf, fc, hfE, pair, huH⟩ := constants x H hxH
    have fv : Ep_repr_d q a f H := ⟨u, E, pair, hfE, huH⟩
    obtain_dep ⟨hfX, n, hnω, ha, P₁, space, ff⟩ := fv.source_l Z family system limit
    have eqD := ff.domain_eq_l Z.1 (sf.function_l source.transitive)
    subst P₁
    have fb : Fn0_d P₀ B f := ff.retarget_l fun s z hsz =>
      (fn0_function_l (ZF.modelsKP Z) ff).1.2 s z x hsz (fc s (ff.bound_l hsz).1) ▸ hx
    obtain_dep ⟨v, pv⟩ := (kp_pair_l (ZF.modelsKP Z)).total a f
    have hv := (keepLeft v).mpr ⟨a, fv.index_l Z system limit, f, hfX, pv, n, hnω, P₀,
      source.space_mem_l Z hnω space, ha, (eb_space_iff_l (ZF.modelsKP Z) (source.finite_l (ZF.modelsKP Z)) hnω).mpr space, fb⟩
    have ev := (trace v y).mpr ⟨hv, a, f, pv, H, fv, hHy⟩
    obtain_dep ⟨_, a₁, f₁, pv', H₁, fv', hH₁y⟩ := (trace' v y).mp (same ▸ ev)
    obtain ⟨eqA, eqF⟩ := kpair_injective_l M pv' pv
    subst a₁ f₁
    obtain_dep ⟨y', _, hxy'⟩ := hj'.1.1.2.2 x (source'.transitive B hB' x hx)
    obtain_dep ⟨H₂, hxH₂, hH₂y'⟩ := (comp'.2 x y').mp hxy'
    obtain_dep ⟨u₂, a₂, E₂, f₂, P₂, _, sf₂, fc₂, hfE₂, pair₂, huH₂⟩ := constants' x H₂ hxH₂
    have eq := ep_repr_constant_l Z source' family' system' limit'
      (fb.mono_target_l (source'.transitive B hB')) (sf₂.function_l source'.transitive)
      fc fc₂ fv' ⟨u₂, E₂, pair₂, hfE₂, huH₂⟩
    exact (bij'.1.1.1.2 H₁ y y' hH₁y (eq.symm ▸ hH₂y')).symm ▸ hxy'
  intro x y hx
  refine ⟨transport x y hx, ?_⟩
  intro hxy
  obtain_dep ⟨z, _, hxz⟩ := hj.1.1.2.2 x (source.transitive B hB x hx)
  exact (hj'.1.1.1.2 x z y (transport x z hx hxz) hxy) ▸ hxz

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
