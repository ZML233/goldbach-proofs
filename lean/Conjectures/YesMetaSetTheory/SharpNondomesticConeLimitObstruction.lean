import Conjectures.YesMetaSetTheory.SharpNondomesticLimitFullLengthMeasureRows.TopExtenderPredicateHistory
import Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction.TopExtenderConeMaps
import Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction.TopExtenderClassLimitObstruction

theorem Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let conePair := fun (G P N ν i₀ a₀ X₀ i₁ a₁ X₁ f₀ f₁ : M.Domain) =>
    ∃ (νN : M.mem ν N) (aX : M.mem a₀ X₀) (aY : M.mem a₁ X₁),
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i₀ f₀ P ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i₁ f₁ P ∧
      M.IsSetInjectionFromTo I f₀ X₀ N ∧ M.IsSetInjectionFromTo I f₁ X₁ N ∧
      YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X₀ f₀ a₀ ν ∧ YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X₁ f₁ a₁ ν ∧ M.mem a₀ a₁ ∧
      (∃ σ, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i₀ i₁ σ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a₀ a₁ σ) ∧
      let A := YesMetaZFC.SetTheory.InnerModel.rt_model_l X₀ ⟨⟨a₀, aX⟩⟩
      let B := YesMetaZFC.SetTheory.InnerModel.rt_model_l X₁ ⟨⟨a₁, aY⟩⟩
      let C := YesMetaZFC.SetTheory.InnerModel.rt_model_l N ⟨⟨ν, νN⟩⟩
      ∃ (e₀ : A.Domain → C.Domain) (e₁ : B.Domain → C.Domain),
        YesMetaZFC.SetTheory.Pe_d e₀ ∧ YesMetaZFC.SetTheory.Pe_d e₁ ∧
        (∀ x y, e₀ x = y ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y.val f₀) ∧
        (∀ x y, e₁ x = y ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y.val f₁) ∧
        e₀ ⟨a₀, aX⟩ = ⟨ν, νN⟩ ∧ e₁ ⟨a₁, aY⟩ = ⟨ν, νN⟩ ∧
        (e₀ ⟨a₀, aX⟩).val ≠ a₀ ∧ (e₁ ⟨a₁, aY⟩).val ≠ a₁ ∧
        ∀ σ, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i₀ i₁ σ → ∀ x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y.val σ → e₀ x = e₁ y
  (∀ {ω c₀ α T Q G E C d N W P i₀ a₀ c X R i₁ a₁ b Y S : M.Domain}
    (h : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (cone : YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω α Q G d N W P)
    (mn : YesMetaZFC.SetTheory.Internal.Smem_d I d N W) (tn : M.TransitiveSet N)
    (start : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i₀ a₀ C) (row : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i₀ c Q)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (tx : M.TransitiveSet X) (aX : M.mem a₀ X)
    (later : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i₁ a₁ C) (later_row : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i₁ b Q)
    (my : YesMetaZFC.SetTheory.Internal.Smem_d I b Y S) (ty : M.TransitiveSet Y) (aY : M.mem a₁ Y)
    (before : M.mem i₀ i₁),
      ∃ ν, M.IsCofinalOrdinalSequence I C α ν ∧
        ∃ f₀ f₁, conePair G P N ν i₀ a₀ X i₁ a₁ Y f₀ f₁) ∧
  (∀ {ι : Type _} (anchor : ι)
    (G P N ν i κ X f g : ι → M.Domain) (i₀ a₀ X₀ : M.Domain)
    (pairs : ∀ t, conePair (G t) (P t) (N t) (ν t)
      i₀ a₀ X₀ (i t) (κ t) (X t) (f t) (g t))
    (unbounded : ∀ δ, M.IsOrdinal δ → ∃ t, M.mem δ (κ t)),
      ¬ (∀ s t x y z,
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y (f s) → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x z (f t) → y = z)) := by
  intro M Z
  dsimp only
  constructor
  · intro ω c₀ α T Q G E C d N W P i₀ a₀ c X R i₁ a₁ b Y S h lim cone mn tn
      start row mx tx aX later laterRow my ty aY before
    obtain ⟨ν, cofinal, f₀, f₁, pair⟩ :=
      YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.cone_pair_l Z h lim cone mn tn start row mx tx aX later laterRow my ty aY before
    exact ⟨ν, cofinal, f₀, f₁, pair.target_member, pair.left_source, pair.right_source,
      pair.left_leg, pair.right_leg, pair.left_function, pair.right_function,
      pair.left_critical, pair.right_critical, pair.critical_lt, pair.transition, pair.projections⟩
  · intro ι anchor G P N ν i κ X f g i₀ a₀ X₀ pairs unbounded
    refine YesMetaZFC.SetTheory.LargeCardinal.nd_unbounded_cone_pair_family_obstruction_l Z anchor G P N ν i κ X f g i₀ a₀ X₀ (fun t => ?_) unbounded
    obtain ⟨νN, aX, aY, left, right, lf, rf, lc, rc, lt, edge, projections⟩ := pairs t
    exact ⟨νN, aX, aY, left, right, lf, rf, lc, rc, lt, edge, projections⟩
