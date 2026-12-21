import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderLimitLegCopy

/-! # 原阶段与同一极限商的复制三角形 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_top_copy_repr_image_l
    {ω κ ν L Λ F F' c d X R N W Jx Jn f
      J₀ O₀ V₀ D₀ p₀ T₀ R₀ q₀ B₀ S₀ J₁ O₁ V₁ D₁ p₁ T₁ R₁ q₁ B₁ S₁ a g x}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Jx X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Jn N W)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N f)
    (critical : Rd_entry_d κ ν f) (length : Rd_entry_d L Λ f)
    (graph : Rd_entry_d F F' f)
    (family : Em_source_d ω κ L X F) (family' : Em_source_d ω ν Λ N F')
    (sys : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J₀ O₀ V₀ D₀ p₀ T₀ R₀)
    (limit : Di_limit_d D₀ p₀ T₀ R₀ q₀ B₀ S₀)
    (sys' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F' J₁ O₁ V₁ D₁ p₁ T₁ R₁)
    (limit' : Di_limit_d D₁ p₁ T₁ R₁ q₁ B₁ S₁)
    (value : Ep_repr_d q₀ a g x) :
    ∃ a' g' y, Rd_entry_d a a' f ∧ Rd_entry_d g g' f ∧ Ep_repr_d q₁ a' g' y := by
  obtain_dep ⟨hg, n, hn, ha, fn⟩ := value.source_l Z family sys limit
  obtain_dep ⟨U, row⟩ := family.total n a hn ha
  have aX := (rd_entry_transitive_l source.transitive (map.1.1.input_mem_of_pairMember graph) row).1
  obtain_dep ⟨a', _, aa⟩ := map.1.1.2.2 a aX
  obtain_dep ⟨g', hg', gg⟩ := map.1.1.2.2 g hg
  have hh := map.natural_l Z source.omega source.transitive target.transitive mx mn source.omega_mem n hn
  have ha' := (map.function_l Z source.omega source.transitive target.transitive mx mn hh length aa).mp ha
  have aJ := (sys'.indices a').mpr (ec_support_image_l Z source.omega source.transitive target.transitive
    mx mn map source.omega_mem length aa ((sys.indices a).mp (value.index_l Z sys limit)))
  obtain_dep ⟨D, ds, ff⟩ := ep_function_image_l Z source target mx mn map critical hn gg fn
  obtain_dep ⟨y, _, rep⟩ := ep_repr_exists_l Z family' sys' limit' aJ ha' ds hg' ff
  exact ⟨a', g', y, aa, gg, rep⟩

/-- 三条商图通过同一个极限投影逐点交换。若极限中的一个代表的
支撑与函数在旧入腿上有前像，该代表的商值也在该复制图的值域中。 -/
theoremₛ Nd_top_predicate_history_d.limit_copy_triangle_l
    {ω c₀ α T Q G E C i k σ κ μ p q L L' F F' c e X R Y S Jx Jy f g
      d N W P ν Λ F'' A J
      J₀ O₀ V₀ D₀ p₀ T₀ R₀ q₀ b₀ B₀ S₀
      J₁ O₁ V₁ D₁ p₁ T₁ R₁ q₁ b₁ B₁ S₁
      J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (cof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν)
    (family'' : Em_source_d ω ν Λ N F'') (coherent'' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F'')
    (trace : Nd_top_predicate_d N F'' A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, Rd_entry_d a U F'' → Nd_top_limit_row_d N A a U)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F'')
    (edge : It_map_d G i k σ)
    (ik : Rd_entry_d i κ C) (km : Rd_entry_d k μ C)
    (ip : Rd_entry_d i p E) (kq : Rd_entry_d k q E)
    (pay : It_payload_d p κ L F) (pay' : It_payload_d q μ L' F')
    (ic : Rd_entry_d i c Q) (ke : Rd_entry_d k e Q)
    (hf : Rd_entry_d i f P) (hg : Rd_entry_d k g P)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) e Y S)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Jx X R) (middle : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ Jy Y S)
    (family : Em_source_d ω κ L X F) (family' : Em_source_d ω μ L' Y F')
    (sys : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J₀ O₀ V₀ D₀ p₀ T₀ R₀)
    (limit : Di_limit_d D₀ p₀ T₀ R₀ q₀ B₀ S₀) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₀ B₀ S₀)
    (sys' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L' Y S F' J₁ O₁ V₁ D₁ p₁ T₁ R₁)
    (limit' : Di_limit_d D₁ p₁ T₁ R₁ q₁ B₁ S₁) (model' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₁ B₁ S₁)
    (sys'' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F'' J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit'' : Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model'' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₂ B₂ S₂) :
    ∃ τ r s, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ b₁ B₀ B₁ τ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ b₂ B₀ B₂ r ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₁ b₂ B₁ B₂ s ∧
      (∀ x y z, Rd_entry_d x y τ → (Rd_entry_d x z r ↔ Rd_entry_d y z s)) ∧
      (∀ a a' u u' z, Rd_entry_d a a' f → Rd_entry_d u u' f → Ep_repr_d q₂ a' u' z →
        ∃ x, Ep_repr_d q₀ a u x ∧ Rd_entry_d x z r) ∧
      (∀ a a' u u' z, Rd_entry_d a a' g → Rd_entry_d u u' g → Ep_repr_d q₂ a' u' z →
        ∃ y, Ep_repr_d q₁ a u y ∧ Rd_entry_d y z s) := by
  obtain_dep ⟨τ, _, _, mapτ, _, _, copyτ, _, _, _⟩ :=
    h.limit_stage_copy_l Z lim edge ik km ip kq pay pay' ic ke mx my source middle family family'
      sys limit model sys' limit' model'
  obtain_dep ⟨r, _, _, mapr, _, _, copyr, _, _, _⟩ :=
    h.limit_leg_copy_l Z lim cone mn target cof family'' coherent'' trace sub readA rows function
      ik hf ip pay ic mx source family sys limit model sys'' limit'' model''
  obtain_dep ⟨s, _, _, maps, _, _, copys, _, _, _⟩ :=
    h.limit_leg_copy_l Z lim cone mn target cof family'' coherent'' trace sub readA rows function
      km hg kq pay' ke my middle family' sys' limit' model' sys'' limit'' model''
  have forward := h.tree.diagram.elementary i k σ c X R e Y S edge ic ke mx.1 my.1
  have next := cone.elementary k g e Y S hg ke my.1
  have kk := h.critical_image Z edge ik km
  obtain ⟨ll, ff⟩ := h.limit_stage_length_measure_images_l Z lim edge ik km ip kq pay pay'
  have kk' := (h.limit_critical_legs_l Z lim cone mn target.transitive cof
    k μ g e Y S km hg ke my middle.transitive middle.cardinal_mem).image
  obtain ⟨_, ll', ff'⟩ := h.limit_owned_measure_on_leg_l Z lim cone mn target cof family'' trace sub
    readA rows function km hg kq pay'
  refine ⟨τ, r, s, mapτ, mapr, maps, ?_, ?_, ?_⟩
  · intro x y z xy
    obtain_dep ⟨_, a, _, u, _, _, _, _, _, _, vx⟩ :=
      ep_repr_surjective_l Z family sys limit (mapτ.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨a', u', y', aa, uu, vy⟩ := nd_top_copy_repr_image_l Z source middle mx my forward kk ll ff
      family family' sys limit sys' limit' vx
    obtain_dep ⟨a'', u'', w, aa', uu', vw⟩ := nd_top_copy_repr_image_l Z middle target my mn next kk' ll' ff'
      family' family'' sys' limit' sys'' limit'' vy
    have ay := cone.commute i k σ f g edge hf hg a a' a'' aa aa'
    have uy := cone.commute i k σ f g edge hf hg u u' u'' uu uu'
    have xy' := ep_copy_repr_l limit.projection copyτ aa uu vx vy
    have xw := ep_copy_repr_l limit.projection copyr ay uy vx vw
    have yw : Rd_entry_d y w s :=
      mapτ.1.1.1.2 x y' y xy' xy ▸ ep_copy_repr_l limit'.projection copys aa' uu' vy vw
    exact ⟨fun xz => mapr.1.1.1.2 x w z xw xz ▸ yw,
      fun yz => maps.1.1.1.2 y w z yw yz ▸ xw⟩
  · intro a a' u u' z aa uu vz
    obtain_dep ⟨x, _, vx⟩ := h.limit_leg_preimage_repr_l Z lim cone mn target cof family'' trace sub
      readA rows function ik hf ip pay ic mx source family sys limit sys'' limit'' aa uu vz
    exact ⟨x, vx, ep_copy_repr_l limit.projection copyr aa uu vx vz⟩
  · intro a a' u u' z aa uu vz
    obtain_dep ⟨y, _, vy⟩ := h.limit_leg_preimage_repr_l Z lim cone mn target cof family'' trace sub
      readA rows function km hg kq pay' ke my middle family' sys' limit' sys'' limit'' aa uu vz
    exact ⟨y, vy, ep_copy_repr_l limit'.projection copys aa uu vy vz⟩

end YesMetaZFC.SetTheory.LargeCardinal
