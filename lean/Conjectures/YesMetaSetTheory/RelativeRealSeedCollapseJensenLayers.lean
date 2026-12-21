import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import Conjectures.YesMetaSetTheory.RelativeRealSeedCollapseJensenLayers.RealSeedLayer

theorem Conjectures.YesMetaSetTheory.RelativeRealSeedCollapseJensenLayers :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (z : M.Models YesMetaZFC.SetTheory.ZF) {ω B S C X k f β : M.Domain},
  YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d z ω B S →
    M.TransitiveSet C →
      M.TransitiveSet X →
        ∀ (ωX : M.mem ω X) (BX : M.mem B X) {nc : Nonempty { x // M.mem x C }} {nx : Nonempty { x // M.mem x X }},
          (YesMetaZFC.SetTheory.InnerModel.rt_model_l C nc).Models YesMetaZFC.SetTheory.ZF →
            ∀ (zX : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Models YesMetaZFC.SetTheory.ZF),
              YesMetaZFC.SetTheory.Descriptive.Baire_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP zX)) ⟨ω, ωX⟩ ⟨B, BX⟩ →
                YesMetaZFC.SetTheory.Structure.IsSetInjectionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP z)) k C X →
                  (∀ (a b x y : M.Domain), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x k → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b y k → (M.mem a b ↔ M.mem x y)) →
                    (∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n),
                        YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed φ →
                          ∀ (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l C nc) n) (τ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx) n),
                            (∀ (i : Fin n), YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
                              (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies τ φ)) →
                      YesMetaZFC.SetTheory.Internal.Omega_std_d ω →
                        (∀ (x : M.Domain), (∃ a, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x k) ↔ ∃ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x f) →
                          (∀ (x : M.Domain), M.mem x B → ∃ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x f) →
                            M.IsOrdinal β →
                              (∀ (x : M.Domain), M.mem x β ↔ M.mem x X ∧ M.IsOrdinal x) →
                                YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d S β X →
                                  YesMetaZFC.SetTheory.InnerModel.Rd_entry_d S S k ∧
                                    (∀ (x : M.Domain), M.mem x S → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x k) ∧
                                      ∃ α,
                                        M.IsOrdinal α ∧
                                          (∀ (x : M.Domain), M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x) ∧
                                            YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d S α C ∧
                                              (∀ (x : M.Domain), M.mem x C → YesMetaZFC.SetTheory.InnerModel.Relative.Lr_d z x) ∧
                                                ∀ (a b : M.Domain),
                                                  M.IsOrdinal a →
                                                    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b k →
                                                      M.IsOrdinal b ∧
                                                        ∃ P Q, YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d S a P ∧ YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d S b Q ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d P Q k := by
  exact @YesMetaZFC.SetTheory.Internal.er_real_relative_layer_l
