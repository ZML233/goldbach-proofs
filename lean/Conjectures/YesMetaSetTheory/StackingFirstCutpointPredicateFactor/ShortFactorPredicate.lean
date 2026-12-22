import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularFirstCutpointFactor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal

/-! # 短因子的扩张子谓词截迹

用短主图的共尾性把短层中的集合放入一个传递像界。原图和短主图携带
同一个源界的谓词截迹，实际交换式使短因子把该截迹送到原目标。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_delta_cut_image_l
    {j A A' U U' D D' : M.Domain}
    (delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
      (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) j) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ))
    (aa : Rd_entry_d A A' j) (uu : Rd_entry_d U U' j) (dd : Rd_entry_d D D' j)
    (h : Ra_cut_d A U D) : Ra_cut_d A' U' D' := by
  let φ := ra_cut_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (ρ a b c) φ ↔ Ra_cut_d a b c :=
    readₛ ra_cut_sat_l _ _ _ _
  have shift := delta (φ := φ) (ra_cut_delta_l ..) (ra_cut_m_freeClosed _ _ _ rfl rfl rfl)
    (ρ A U D) (ρ A' U' D') (Fin.cases aa (Fin.cases uu (fun _ => dd)))
  exact (read A' U' D').mp (shift.mp ((read A U D).mpr h))

/-- 原限制图搬运源谓词的截迹时，共尾短主图的实际因子保留诱导谓词的有界公式。 -/
theoremₛ stacking_cofinal_short_factor_s0_l
    {A E a V Eₛ b B E' c R d S t T q e j : M.Domain}
    (oa : M.IsOrdinal a) (levA : Ja_value_d E a A)
    (ob : M.IsOrdinal b) (levV : Ja_value_d Eₛ b V) (trB : M.TransitiveSet B)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) (short : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V Eₛ S) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) t B E' T)
    (qMap : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S q src.1 short.1) (cof : Ra_cofinal_d V q)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V B) (comp : It_comp_d q e j)
    (delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
      (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) e) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ))
    (jCuts : ∀ {W W' D D'}, Rd_entry_d W W' j → Rd_entry_d D D' j →
      Ra_cut_d E W D → Ra_cut_d E' W' D') : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) d S t T e short.1 dst.1 := by
  let L := ZF.models_kpi_l Z
  have trA := ja_value_trans_l L levA
  have trV := ja_value_trans_l L levV
  have closedA := ja_value_closed_l L oa levA
  have qFin := qMap.fin_map_l (ZF.modelsKP Z) src short trA trV
  have eMem {x y u v} (xy : Rd_entry_d x y e) (uv : Rd_entry_d u v e) :
      M.mem x u ↔ M.mem y v := by
    let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    let φ : Formula 1 2 := .mem .newest (.bound 1)
    have closedFormula : φ.FreeClosed := by
      simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]
    have shift := delta (φ := φ) (.mem ..) closedFormula
      (ρ x u) (ρ y v) (Fin.cases xy (fun _ => uv))
    simp only [φ, Formula.satisfies_mem_iff] at shift
    exact shift
  have eTrans {x y} (xy : Rd_entry_d x y e) (tx : M.TransitiveSet x) : M.TransitiveSet y := by
    let φ := Formula.isTransitive (.newest : Term 1)
    let ρ (a : M.Domain) : Env M 1 := ⟨fun _ => a, fun _ => a⟩
    have shift := delta (φ := φ) (Formula.isTransitive_delta0 _)
      (Formula.isTransitive_freeClosed _ rfl) (ρ x) (ρ y) (fun _ => xy)
    exact (Formula.satisfies_isTransitive_iff ..).mp
      (shift.mp ((Formula.satisfies_isTransitive_iff ..).mpr tx))
  have eCut {U U' C C'} (uu : Rd_entry_d U U' e) (cc : Rd_entry_d C C' e)
      (cut : Ra_cut_d Eₛ U C) : Ra_cut_d E' U' C' := by
    obtain_dep ⟨x, y, xy, uy⟩ := cof U (inj.1.input_mem_of_pairMember uu)
    obtain_dep ⟨W, wA, trW, xW⟩ := ja_transitive_enclosure_l Z levA
      (qFin.inject.1.input_mem_of_pairMember xy)
    obtain_dep ⟨N, nV, wn⟩ := qFin.inject.1.2.2 W wA
    have trN := qFin.transitive wn trW
    have uN := trN y ((qFin.member xy wn).mp xW) U uy
    obtain_dep ⟨W', _, nw⟩ := inj.1.2.2 N nV
    have trW' := eTrans nw trN
    have uW' := (eMem uu nw).mp uN
    obtain_dep ⟨D, trace⟩ := ra_cut_exists_l (ZF.modelsKP Z) E W
    obtain_dep ⟨P, pV, dp⟩ := qFin.inject.1.2.2 D (closedA.2 W wA D trace)
    obtain_dep ⟨D', _, pd⟩ := inj.1.2.2 P pV
    have shortTrace := qFin.cut wn dp trace
    have longTrace := jCuts ((comp.2 W W').mpr ⟨N, wn, nw⟩)
      ((comp.2 D D').mpr ⟨P, dp, pd⟩) trace
    have shortCut : Ra_cut_d P U C := ra_cut_iff_l.mpr fun x =>
      ((ra_cut_iff_l.mp cut) x).trans (and_congr_right fun hx =>
        (((ra_cut_iff_l.mp shortTrace) x).trans (and_iff_right (trN U uN x hx))).symm)
    have longCut := stacking_delta_cut_image_l (j := e) delta pd uu cc shortCut
    exact ra_cut_iff_l.mpr fun x => ((ra_cut_iff_l.mp longCut) x).trans
      (and_congr_right fun hx =>
        ((ra_cut_iff_l.mp longTrace) x).trans (and_iff_right (trW' U' uW' x hx)))
  have eRud (r : Rd_sym) {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁}
      (aa : Rd_entry_d a₀ a₁ e) (bb : Rd_entry_d b₀ b₁ e)
      (cc : Rd_entry_d c₀ c₁ e) (dd : Rd_entry_d d₀ d₁ e)
      (value : Rd_fun_d r a₀ b₀ c₀ d₀) : Rd_fun_d r a₁ b₁ c₁ d₁ := by
    let ρ (a b c d : M.Domain) : Env M 4 := ⟨fun i => [a, b, c, d].get i, fun _ => d⟩
    let φ := rd_graph_m r (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
    have read a b c d : Formula.satisfies (ρ a b c d) φ ↔ Rd_fun_d r a b c d :=
      rd_graph_sat_l (ZF.modelsKP Z) ..
    have shift := delta (φ := φ) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
      (ρ a₀ b₀ c₀ d₀) (ρ a₁ b₁ c₁ d₁)
      (Fin.cases aa (Fin.cases bb (Fin.cases cc (Fin.cases dd (fun i => i.elim0)))))
    exact (read a₁ b₁ c₁ d₁).mp (shift.mp ((read a₀ b₀ c₀ d₀).mpr value))
  have eFin : Ra_fin_map_d (ZF.modelsKP Z) V Eₛ B E' e :=
    ⟨inj, fun xy uv => eMem xy uv, fun xy h => eTrans xy h,
      fun uu cc h => eCut uu cc h, fun r {_ _ _ _ _ _ _ _} aa bb cc dd h => eRud r aa bb cc dd h⟩
  exact eFin.s0_l Z ⟨b, ob, levV⟩ trB short dst

variable (C : M.Models ZFC)

/-- 3.4 的同一原坍塌读回最早片段，并在实际序列像诱导的语言中验证短因子。 -/
theoremₛ stacking_regular_first_cutpoint_predicate_factor_l
    {ω θ P T k κ γ lam A E B E' p t R S F D U E₀ a b : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wκ : M.mem ω κ) (κlim : M.IsLimitOrdinal κ)
    (lim : M.IsLimitOrdinal θ) (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (trP : M.TransitiveSet P) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p t P T k)
    (κγ : Rd_entry_d κ γ k) (fixed : ∀ ν, M.mem ν κ → Rd_entry_d ν ν k)
    (stackEdge : Rd_entry_d A B k) (eEdge : Rd_entry_d E E' k)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem E' Q ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω P → M.mem f P)
    (largeTarget : ∃ W μ, M.IsPowerSetOf W γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W μ)
    (cert : Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam A E F)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (rows : ∀ x z, Rd_entry_d x z F ↔ M.mem x A ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y k ∧ ∀ s, M.mem s z ↔ M.mem s y ∧ M.mem s lam)
    (oa : M.IsOrdinal a) (levA : Ja_value_d E a A) (heightA : Ra_height_d lam A)
    (ob : M.IsOrdinal b) (levB : Ja_value_d E₀ b B)
    (agree : ∀ x, M.mem x A → (M.mem x E ↔ M.mem x E₀)) :
    ∃ Full W j α H, M.IsPowerSetOf W γ ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Full D W ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Full k D ∧ Je_fragment_d lam Full F ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ γ A E Full ∧
      Stacking_stack_map_d (ZF.modelsKP (ZFC.models_zf_l C)) κ γ A B j ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) j k A ∧ M.IsOrdinal α ∧ M.mem κ α ∧
      Je_fragment_d α Full H ∧ Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ α A E H ∧
      (∀ ξ, M.mem ξ α → Je_cutpoint_d A κ γ j ξ → ∃ D', M.mem D' B ∧ Je_fragment_d ξ H D') ∧
      ((α = γ ∧ H = Full) ∨ Je_cutpoint_d A κ γ j α ∧ ¬ M.mem H B ∧
        ∃ G V L q e, Dj_real_d (ZF.modelsKP (ZFC.models_zf_l C)) κ A γ α B j A G V L ∧ Dj_principal_d κ α A G V L q ∧
          M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) q A V ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) e V B ∧ It_comp_d q e j ∧
          (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
            (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) q) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
          (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
            (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) e) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
          Rd_entry_d κ α q ∧ (∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ q) ∧
          Rd_entry_d α γ e ∧ (∀ ξ, M.mem ξ α → Rd_entry_d ξ ξ e) ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) H q D ∧
          (∀ {c₀ R₀}, M.IsLimitOrdinal a → (sx : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c₀ A E R₀) →
            ∃ Eₛ d₀ S₀ bₛ θₛ h E₁ d₁ S₁,
              ∃ sy : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d₀ V Eₛ S₀, ∃ target : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d₁ B E₁ S₁,
              Dj_ext_predicate_d α G V L j E Eₛ ∧ M.IsLimitOrdinal bₛ ∧ Ja_value_d Eₛ bₛ V ∧
              Ra_cofinal_d V q ∧ Spred_s1map_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c₀ R₀ d₀ S₀ q sx.1 sy.1 ∧
              Ra_height_d θₛ V ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) h q lam ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) h lam θₛ ∧
              (∀ y, M.mem y V → ∃ i l U W, M.mem i a ∧ M.mem l bₛ ∧ Ja_value_d E i U ∧
                Ja_value_d Eₛ l W ∧ Rd_entry_d i l q ∧ Rd_entry_d U W q ∧ M.mem y W) ∧
              Ra_cut_d E' B E₁ ∧ Spred_s0map_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d₀ S₀ d₁ S₁ e sy.1 target.1)) := by
  obtain_dep ⟨Full, W, j, α, H, power, full, restrictFull, fragment, fullCert, stackMap, restrictJ,
    oα, above, selected, shortCert, earlier, split⟩ := stacking_regular_first_cutpoint_factor_l C wf hw
      wκ κlim lim γθ hT trP src dst map κγ fixed stackEdge eEdge smallE closed largeTarget cert
      graph domain rows oa levA heightA ob levB agree
  refine ⟨Full, W, j, α, H, power, full, restrictFull, fragment, fullCert, stackMap, restrictJ,
    oα, above, selected, shortCert, earlier, ?_⟩
  rcases split with atFull | ⟨cut, missing, G, V, L, q, e, real, main, qInj, eInj, comp,
    qDelta, eDelta, qMove, qFixed, eMove, eFixed, restrictH, layer⟩
  · exact .inl atFull
  · refine .inr ⟨cut, missing, G, V, L, q, e, real, main, qInj, eInj, comp,
      qDelta, eDelta, qMove, qFixed, eMove, eFixed, restrictH, ?_⟩
    intro c₀ R₀ aLim sx
    obtain_dep ⟨Eₛ, d₀, S₀, bₛ, θₛ, h, sy, marked, limV, levV, cof, qMap, height, restr, seq, prefixes⟩ :=
      layer aLim sx
    have trT := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT
    have trB := ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) levB
    obtain_dep ⟨E₁, trace⟩ := ra_cut_exists_l (ZF.modelsKP (ZFC.models_zf_l C)) E' B
    obtain_dep ⟨d₁, S₁, target⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C)
      ⟨γ, stackMap.inject.1.output_mem_of_pairMember stackMap.move⟩
      (fun x hx => ((ra_cut_iff_l.mp trace x).mp hx).1)
    have cuts {X X' Y Y'} (xx : Rd_entry_d X X' j) (yy : Rd_entry_d Y Y' j)
        (hit : Ra_cut_d E X Y) : Ra_cut_d E₁ X' Y' := by
      have image := stacking_delta_cut_image_l (j := k)
        (fun dp cp ρ σ par => smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw trP trT src dst map _ cp dp ρ σ par)
        eEdge ((restrictJ.2 X X').mp xx).2 ((restrictJ.2 Y Y').mp yy).2 hit
      have xB := stackMap.inject.1.output_mem_of_pairMember xx
      exact ra_cut_iff_l.mpr fun x => ((ra_cut_iff_l.mp image) x).trans
        (and_congr_right fun hx =>
          (((ra_cut_iff_l.mp trace) x).trans (and_iff_right (trB X' xB x hx))).symm)
    have eMap := stacking_cofinal_short_factor_s0_l (ZFC.models_zf_l C) oa levA limV.1 levV trB sx sy target
      qMap.s0_l cof eInj comp eDelta cuts
    exact ⟨Eₛ, d₀, S₀, bₛ, θₛ, h, E₁, d₁, S₁, sy, target, marked, limV, levV, cof, qMap,
      height, restr, seq, prefixes, trace, eMap⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
