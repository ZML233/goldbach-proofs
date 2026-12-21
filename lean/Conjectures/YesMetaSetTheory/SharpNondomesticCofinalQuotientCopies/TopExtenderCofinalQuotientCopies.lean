import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderCofinalQuotient

/-! # 可数共尾系统的各行来自原顶超幂 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_top_desc_not_in_copy_l {ω b₀ B₀ S₀ b B S τ H}
    (hw : M.IsOmega ω) (old : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₀ B₀ S₀) (limit : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b B S)
    (wf : Wf_rel_d B₀ S₀) (copy : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ b B₀ B τ)
    (fn : Fn0_d ω B H)
    (desc : ∀ n m x y, M.SuccessorOf m n → Rd_entry_d n x H → Rd_entry_d m y H → Rd_entry_d y x S)
    (covered : ∀ n y, Rd_entry_d n y H → ∃ x, Rd_entry_d x y τ) : False := by
  obtainₛ f, ff, read := ⟪n ∈ ω ↦ x ∈ B₀ | ∃ y, Rd_entry_d(n, y, H) ∧ Rd_entry_d(x, y, τ)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro n hn
    obtain_dep ⟨y, _, ny⟩ := fn.2.1 n hn
    obtain_dep ⟨x, xy⟩ := covered n y ny
    exact ⟨x, y, ny, xy⟩
  case unique =>
    intro n _ x x' hx hx'
    obtain_dep ⟨y, ny, xy⟩ := hx
    obtain_dep ⟨y', ny', x'y'⟩ := hx'
    have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 n y' y ny' ny
    exact copy.1.2 x x' y xy (eq ▸ x'y')
  case bound =>
    intro n x _ hx
    obtain_dep ⟨_, _, xy⟩ := hx
    exact copy.1.1.input_mem_of_pairMember xy
  apply wf_no_desc_l Z hw wf (fn0_of_function_l (ZF.modelsKP Z) ff)
  intro n m x y succ nx my
  obtain_dep ⟨x', nx', xx'⟩ := ((read n x).mp nx).2
  obtain_dep ⟨y', my', yy'⟩ := ((read m y).mp my).2
  exact (copy.relation_l (kp_pair_l (ZF.modelsKP Z)) Z hw old limit yy' xx').mpr (desc n m x' y' succ nx' my')

/-- 系统的第 `n` 行是原共尾列所选阶段的实际顶超幂的复制像。
每张复制图指向同一个 `q`，并沿同一实际后继的坍塌读取源关系。
原商中的任意内部下降图必在每个选中阶段的像之外取到某个值。 -/
theoremₛ Nd_top_predicate_history_d.limit_quotient_cofinal_actual_system_l
    {ω c₀ α T Q G E C d N W P ν J Λ F A H J₂ O₂ V₂ D₂ p₂ T₂ R₂ q b₂ B S}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W)
    (critical : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν) (sub : M.MemberSubset Λ N)
    (family : Em_source_d ω ν Λ N F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N F)
    (trace : Nd_top_predicate_d N F A)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ Nd_top_limit_accept_d E P z)
    (rows : ∀ a V, Rd_entry_d a V F → Nd_top_limit_row_d N A a V)
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) H ω α)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q B S) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₂ B S) :
    ∃ L D p U R e, Di_system_d ω L D p U R ∧ Di_limit_d D p U R e B S ∧
      (∀ n m, Rd_entry_d n m L ↔ M.mem n ω ∧ M.mem m ω ∧ (n = m ∨ M.mem n m)) ∧
      (∀ v n y, Rd_entry_d v n p → Rd_entry_d v y e → KPair_d M v n y) ∧
      (∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p →
        Rd_entry_d a x e → Rd_entry_d b y e → (Rd_entry_d a b U ↔ Rd_entry_d i j L ∧ x = y)) ∧
      (∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p →
        Rd_entry_d a x e → Rd_entry_d b y e → (Rd_entry_d a b R ↔ i = j ∧ Rd_entry_d x y S)) ∧
      (∀ n i, Rd_entry_d n i H →
        ∃ j c₁ Y W₁ κ c p₀ L₀ F₀ σ b₀ B₀ S₀ g τ,
          M.SuccessorOf j i ∧ Rd_entry_d j c₁ Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ Y W₁ ∧
          Rd_entry_d i κ C ∧ Rd_entry_d i c Q ∧ Rd_entry_d i p₀ E ∧ It_payload_d p₀ κ L₀ F₀ ∧
          It_map_d G i j σ ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L₀ F₀ c c₁ σ ∧
          Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₀ B₀ S₀ ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g B₀ Y ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ c₁ B₀ Y g ∧
          Wf_rel_d B₀ S₀ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ b₂ B₀ B τ ∧
          ∀ y, (∃ v, Rd_entry_d v n p ∧ Rd_entry_d v y e) ↔ ∃ x, Rd_entry_d x y τ) ∧
      ∀ Hd, Fn0_d ω B Hd →
        (∀ n m x y, M.SuccessorOf m n → Rd_entry_d n x Hd → Rd_entry_d m y Hd → Rd_entry_d y x S) →
        ∀ n i, Rd_entry_d n i H → ∃ m y, Rd_entry_d m y Hd ∧ ¬ Nd_top_quotient_image_d P q i y := by
  obtain_dep ⟨L, D, p, U, R, e, compressed, same, order, tags, fibers, step, relation⟩ :=
    h.limit_quotient_cofinal_system_l Z cone target sub family cofinal system limit
  have actual n i (ni : Rd_entry_d n i H) :
      ∃ j c₁ Y W₁ κ c p₀ L₀ F₀ σ b₀ B₀ S₀ g τ,
        M.SuccessorOf j i ∧ Rd_entry_d j c₁ Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ Y W₁ ∧
        Rd_entry_d i κ C ∧ Rd_entry_d i c Q ∧ Rd_entry_d i p₀ E ∧ It_payload_d p₀ κ L₀ F₀ ∧
        It_map_d G i j σ ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L₀ F₀ c c₁ σ ∧
        Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₀ B₀ S₀ ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g B₀ Y ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ c₁ B₀ Y g ∧
        Wf_rel_d B₀ S₀ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₀ b₂ B₀ B τ ∧
        ∀ y, (∃ v, Rd_entry_d v n p ∧ Rd_entry_d v y e) ↔ ∃ x, Rd_entry_d x y τ := by
    have hi := cofinal.isSetFunctionFromTo.output_mem_of_pairMember ni
    obtain_dep ⟨κ, ik⟩ := (h.criticals.1.2.2 i).mp hi
    obtain_dep ⟨c, X, RX, Jx, L₀, F₀, _, p₀, ic, mx, source, family₀, _, ip, pay, _⟩ :=
      h.limit_stage_owned_l Z lim ik
    obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
    obtain_dep ⟨j, hj, succ⟩ := (h.tree.move_domain i).mp ⟨p₀, ip⟩
    obtain_dep ⟨c₁, jc₁⟩ := (h.tree.diagram.model_domain j).mp hj
    obtain_dep ⟨σ, edge⟩ := h.tree.diagram.map_l Z
      (h.linear.forward_l h.tree.diagram.order hi hj (Or.inr succ.predecessor_mem))
    obtain_dep ⟨_, L', F', p', ip', pay', _, _, _, _, _, _, _, _, ultra⟩ :=
      h.top i j κ c c₁ X RX σ succ ik ic jc₁ mx edge
    have ep := h.tree.move_function.2 i p' p₀ ip' ip
    subst p'
    obtain ⟨_, eL, eF⟩ := pay'.unique_l pay
    subst L' F'
    have cert := ultra
    obtain_dep ⟨X', R', Y, W₁, J₀, O₀, V₀, D₀, r, U₀, R₀, q₀, b₀, B₀, S₀, _, g,
      mx', my, earlier, quotient, mdl, _, bij, collapse, _⟩ := ultra
    obtain ⟨ex, er⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx'.1 mx.1
    subst X' R'
    obtain_dep ⟨τ, _, _, map, _, _, copy, _, _, _⟩ := h.limit_leg_copy_l Z lim cone mn target critical
      family coherent trace sub readA rows fn ik hf ip pay ic mx source family₀
      earlier quotient mdl system limit model
    have image y : Nd_top_quotient_image_d P q i y ↔ ∃ x, Rd_entry_d x y τ := by
      constructor
      · intro data
        obtain_dep ⟨f', a, a', u, u', hf', aa, uu, repr⟩ := data
        have eq := cone.function.2 i f' f hf' hf
        subst f'
        obtain_dep ⟨x, _, value⟩ := h.limit_leg_preimage_repr_l Z lim cone mn target critical family trace sub
          readA rows fn ik hf ip pay ic mx source family₀ earlier quotient system limit aa uu repr
        exact ⟨x, ep_copy_repr_l quotient.projection copy aa uu value repr⟩
      · rintro ⟨x, xy⟩
        obtain_dep ⟨_, v, vx, a, C₀, a', C₁, v', tag, aa, classes, tag', vy⟩ := (copy x y).mp xy
        obtain_dep ⟨u, u', _, hu', uu⟩ := classes
        exact ⟨f, a, a', u, u', hf, aa, uu, v', C₁, tag', hu', vy⟩
    have wfY : Wf_rel_d Y W₁ := by
      intro X _ hX
      obtain_dep ⟨y, hy, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) hX
      exact ⟨y, hy, fun x hx xy => minimal x hx ((my.2 x y).mp xy).2.2⟩
    have well : Wf_rel_d B₀ S₀ := wf_of_map_l Z wfY (fn0_of_function_l (ZF.modelsKP Z) collapse.1.1)
      (fun _ _ _ _ xy xx yy => (collapse.relation_l (kp_pair_l (ZF.modelsKP Z)) Z h.tree.omega mdl my.1 xx yy).mp xy)
    exact ⟨j, c₁, Y, W₁, κ, c, p₀, L₀, F₀, σ, b₀, B₀, S₀, g, τ,
      succ, jc₁, my, ik, ic, ip, pay, edge, cert, mdl, bij, collapse, well, map,
      fun y => (fibers n i y ni).symm.trans (image y)⟩
  refine ⟨L, D, p, U, R, e, compressed, same, order, tags, step, relation, actual, ?_⟩
  intro Hd fnHd desc n i ni
  apply Classical.byContradiction
  intro noEscape
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, b₀, B₀, S₀, _, τ,
    _, _, _, _, _, _, _, _, _, mdl, _, _, well, copy, range⟩ := actual n i ni
  apply nd_top_desc_not_in_copy_l Z target.omega mdl model well copy fnHd desc
  intro m y my
  have owned : Nd_top_quotient_image_d P q i y := by
    apply Classical.byContradiction
    intro outside
    exact noEscape ⟨m, y, my, outside⟩
  exact (range y).mp ((fibers n i y ni).mp owned)

end YesMetaZFC.SetTheory.LargeCardinal
