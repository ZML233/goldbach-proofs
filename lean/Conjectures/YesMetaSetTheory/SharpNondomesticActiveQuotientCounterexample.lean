import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderClassLimit
import Conjectures.YesMetaSetTheory.JensenSteelPowerCollapsingUltrapowerHeight.PowerRepresentativePool
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.TopExtenderDescentRestriction
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.TopExtenderLimitHullDiagram
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.ReflectHullFinite
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.TopExtenderLimitPutative
import Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample.TopExtenderLimitCertificationRoot

theorem Conjectures.YesMetaSetTheory.SharpNondomesticActiveQuotientCounterexample :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (CM : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l CM
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω c₀ α T Q G E C d N W P ν J Λ F A J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂ : M.Domain}
    (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω α Q G d N W P) (mn : YesMetaZFC.SetTheory.Internal.Smem_d I d N W)
    (cof : M.IsCofinalOrdinalSequence I C α ν) (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν J N W)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω ν Λ N F) (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω ν Λ N F)
    (trace : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_d N F A) (sub : M.MemberSubset Λ N)
    (readA : ∀ z, M.mem z A ↔ M.mem z N ∧ YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_accept_d E P z)
    (rows : ∀ a U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F → YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_row_d N A a U) (fn : M.IsSetFunction I F)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d D₂ p₂ T₂ R₂ q₂ B₂ S₂) (model : YesMetaZFC.SetTheory.Internal.Smdl_d I b₂ B₂ S₂) (bad : ¬ YesMetaZFC.SetTheory.Wf_rel_d B₂ S₂),
    ∃ β γ T' Q' G' E' j p,
      M.SuccessorOf β α ∧ M.SuccessorOf γ β ∧ YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ γ T' Q' G' E' ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_branch_d γ T' γ ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω d b₂ N B₂ j ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_constants_d N q₂ j ∧
      (∃ p₀, YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p₀ ν Λ F ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω d d b₂ j p₀) ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α d Q' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β b₂ Q' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α p E' ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' α β j ∧
      (∀ i f, M.mem i α → (YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' i α f ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P)) ∧
      (∀ i f, M.mem i α → (YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' i β f ↔ ∃ g, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i g P ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d g j f)) ∧
    ∃ e X Aᵣ Rᵣ D, YesMetaZFC.SetTheory.Internal.Spred_d I e X Aᵣ Rᵣ ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω B₂ D ∧ YesMetaZFC.SetTheory.Wf_desc_d S₂ D ∧
    ∃ H Rₕ b Jₕ Y Rᵧ y Jᵧ L V π,
      YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω Jₕ H Rₕ ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω Jᵧ Y Rᵧ ∧ YesMetaZFC.SetTheory.Internal.Smem_d I b H Rₕ ∧ YesMetaZFC.SetTheory.Internal.Smem_d I y Y Rᵧ ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω b y H Y π ∧ M.CardinalLessOrEqual I H ω ∧ M.mem L H ∧ YesMetaZFC.SetTheory.LargeCardinal.Fs_read_d ω L ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d L V π ∧
    ∃ cₛ eₛ Aₛ Xₛ Rₛ Rₐ r₀ bₛ Bₛ Sₛ r₂ Dₛ αₛ βₛ γₛ Tₛ Qₛ Gₛ Eₛ dₛ jₛ pₛ qₛ D₂ₛ p₂ₛ T₂ₛ R₂ₛ Pₛ Nₛ Wₛ r₁,
      YesMetaZFC.SetTheory.Internal.Smem_d I cₛ Xₛ Rₛ ∧ YesMetaZFC.SetTheory.Internal.Spred_d I eₛ Xₛ Aₛ Rₐ ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω eₛ e Xₛ X r₀ ∧
      YesMetaZFC.SetTheory.Internal.Smdl_d I bₛ Bₛ Sₛ ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω bₛ b₂ Bₛ B₂ r₂ ∧
      M.IsRestrictionOf I r₀ π Xₛ ∧ M.IsRestrictionOf I r₂ π Bₛ ∧
      M.SuccessorOf βₛ αₛ ∧ M.SuccessorOf γₛ βₛ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_diagram_d I ω γₛ Tₛ Qₛ Gₛ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_branch_d γₛ Tₛ γₛ ∧
      M.CardinalLessOrEqual I γₛ ω ∧ M.CardinalLessOrEqual I Xₛ ω ∧ M.CardinalLessOrEqual I Bₛ ω ∧
      (∀ i c X R, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Qₛ → YesMetaZFC.SetTheory.KPair_d M c X R → M.CardinalLessOrEqual I X ω) ∧
      (∀ z, (∀ x, ¬ M.mem x z) → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z cₛ Qₛ) ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d αₛ dₛ Qₛ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d βₛ bₛ Qₛ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d αₛ pₛ Eₛ ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d Gₛ αₛ βₛ jₛ ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I dₛ Nₛ Wₛ ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω dₛ bₛ Nₛ Bₛ jₛ ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω dₛ d Nₛ N r₁ ∧ M.IsRestrictionOf I r₁ π Nₛ ∧
      (∀ x y x' y', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y jₛ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' r₁ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y y' r₂ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' j) ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d D₂ₛ p₂ₛ T₂ₛ R₂ₛ qₛ Bₛ Sₛ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d qₛ q₂ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d D₂ₛ D₂ π ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p₂ₛ p₂ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d T₂ₛ T₂ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d R₂ₛ R₂ π ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Bₛ B₂ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Sₛ S₂ π ∧
      (∀ i i' f f', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i i' π → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d f f' π → M.mem i αₛ →
        (YesMetaZFC.SetTheory.LargeCardinal.It_map_d Gₛ i αₛ f ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f Pₛ)) ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d ω Bₛ Dₛ ∧ YesMetaZFC.SetTheory.Wf_desc_d Sₛ Dₛ ∧ ¬ YesMetaZFC.SetTheory.Wf_rel_d Bₛ Sₛ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Dₛ D π ∧
      (∀ n v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n v D ↔ ∃ w, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n w Dₛ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d w v r₂) ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d cₛ c₀ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d eₛ e π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Aₛ Aᵣ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d bₛ b₂ π ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d αₛ α π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d βₛ β π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d γₛ γ π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Tₛ T' π ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Qₛ Q' π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Gₛ G' π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Eₛ E' π ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d dₛ d π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d jₛ j π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d pₛ p π ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d Pₛ P π ∧
      ∃ (nl : Nonempty {x // M.mem x L}) (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l L nl) 7),
        (ρ.bound 6).val = ω ∧ (ρ.bound 5).val = cₛ ∧ (ρ.bound 4).val = γₛ ∧
        (ρ.bound 3).val = Tₛ ∧ (ρ.bound 2).val = Qₛ ∧ (ρ.bound 1).val = Gₛ ∧ (ρ.bound 0).val = Eₛ ∧
        YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ
          (YesMetaZFC.SetTheory.LargeCardinal.it_tree_core_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) := by
  intro M CM
  dsimp only
  intro ω c₀ α T Q G E C d N W P ν J Λ F A J₂ O₂ V₂ D₂ p₂ T₂ R₂ q₂ b₂ B₂ S₂
    h lim cone mn cof source family coherent trace sub readA rows fn system limit model bad
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l CM
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  obtain ⟨β, γ, T', Q', G', E', j, p, succβ, succγ, tree, branch, map, constants, reflected⟩ :=
    YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.limit_quotient_countable_counterexample_l CM
      h lim cone mn cof source family coherent trace sub readA rows fn system limit model bad
  obtain ⟨_, _, _, _, _, _, j₀, p₀, _, _, _, _, map₀, constants₀, _, payload, active, _⟩ :=
    YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.limit_quotient_putative_tree_l Z
      h lim cone mn cof source sub family coherent trace readA rows fn system limit model
  have fj₀ := YesMetaZFC.SetTheory.InnerModel.fn0_of_function_l K map₀.1.1
  have fj := YesMetaZFC.SetTheory.InnerModel.fn0_of_function_l K map.1.1
  have sameGraph : j₀ = j := fj₀.ext_l Z.1 fj (fun x hx => by
    obtain ⟨v₀, _, edge₀⟩ := map₀.1.1.2.2 x hx
    obtain ⟨v, _, edge⟩ := map.1.1.2.2 x hx
    obtain ⟨u₀, _, B₀, f₀, _, _, sf₀, const₀, fB₀, pair₀, value₀⟩ := constants₀ x v₀ edge₀
    obtain ⟨u, _, B, f, _, _, sf, const, fB, pair, value⟩ := constants x v edge
    have sameValue := YesMetaZFC.SetTheory.LargeCardinal.ep_repr_constant_l Z source family system limit
      (sf₀.function_l source.transitive) (sf.function_l source.transitive) const₀ const
      ⟨u₀, B₀, pair₀, fB₀, value₀⟩ ⟨u, B, pair, fB, value⟩
    exact ⟨v₀, edge₀, sameValue.symm ▸ edge⟩)
  have sameActive : YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω d d b₂ j p₀ := by
    rw [← sameGraph]
    exact active
  exact ⟨β, γ, T', Q', G', E', j, p, succβ, succγ, tree, branch, map, constants,
    ⟨p₀, payload, sameActive⟩, reflected⟩
