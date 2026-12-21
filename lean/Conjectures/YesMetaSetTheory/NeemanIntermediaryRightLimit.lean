import Conjectures.YesMetaSetTheory.NeemanCofinalPrefixAssembly.IntermediaryPrefixAssembly
import Conjectures.YesMetaSetTheory.NeemanCanonicalSwitchLimit.ShrubCanonicalLimit
import Conjectures.YesMetaSetTheory.NeemanIntermediaryRightLimit.IntermediaryRightLimit

theorem Conjectures.YesMetaSetTheory.NeemanIntermediaryRightLimit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω root len α T Q G E Θ A T₀ N₀ J₀ Q' G' B d Y S P : M.Domain} {F : Fin 7 → M.Domain}
    (columns : YesMetaZFC.SetTheory.LargeCardinal.It_intermediary_prefix_columns_d Z ω α T A F)
    (tree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω root len T Q G E)
    (witness : YesMetaZFC.SetTheory.LargeCardinal.It_drop_witness_d Z ω len Q G E Θ)
    (literal : ∀ i c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c)
    (hα : M.mem α len) (limit : M.IsLimitOrdinal α)
    (mid : YesMetaZFC.SetTheory.LargeCardinal.It_diagram_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω α T₀ N₀ J₀) (copy : YesMetaZFC.SetTheory.LargeCardinal.It_diagram_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω α T₀ Q' G')
    (orderRead : ∀ i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j T₀ ↔ M.mem j α ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j T)
    (midLiteral : ∀ i b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b N₀ → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) b)
    (copyInside : ∀ i, M.mem i α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i α T → M.mem i B)
    (copyTarget : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S) (copyLegs : YesMetaZFC.SetTheory.LargeCardinal.It_embedding_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω B Q' G' d Y S P)
    (elementary : ∀ n β H i f a X V b W R, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n β A → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n H (F 6) →
      (M.mem i β ∨ i = β) → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i a N₀ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b Q' →
      YesMetaZFC.SetTheory.Internal.Smdl_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) a X V → YesMetaZFC.SetTheory.Internal.Smdl_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) b W R → YesMetaZFC.SetTheory.Internal.Smap_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω a b X W f)
    (square : ∀ n β H i j f g τ ρ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n β A → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n H (F 6) →
      (M.mem j β ∨ j = β) → M.mem i j →
      (∀ s, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s T → M.mem s α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s j T → ¬ YesMetaZFC.SetTheory.LargeCardinal.It_witness_switch_d T G Θ s) →
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d J₀ i j f → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' i j g → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i τ H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j ρ H →
      ∀ x y u v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u τ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u v g → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y v ρ),
    ∃ U : Fin 7 → M.Domain, ∃ Switch D C L A₀ p H₀ R₀ q c N W J τ,
      (∀ s, M.mem s Switch ↔ YesMetaZFC.SetTheory.LargeCardinal.It_witness_switch_d T G Θ s) ∧
      (∀ i, M.mem i C ↔ M.mem i α ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i α T ∧ ∀ s, M.mem s D → M.mem s i) ∧
      (∀ i, M.mem i α → ∃ j, M.mem j C ∧ M.mem i j) ∧
      (∀ i s, M.mem i C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s T → M.mem s α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s α T → ¬ M.mem s Switch) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_system_d C L N₀ J₀ A₀ p H₀ R₀ ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p H₀ R₀ q N W ∧
      YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c N W ∧ M.TransitiveSet N ∧ YesMetaZFC.SetTheory.LargeCardinal.It_cone_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω C N₀ J₀ c N W J ∧
      YesMetaZFC.SetTheory.Internal.Smap_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω c d N Y τ ∧
      (∀ a, M.IsSetFunction (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) (U a) ∧ M.IsDomainOf (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) α (U a) ∧
        ∀ n β H, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n β A → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n H (F a) →
          ∀ i, (M.mem i β ∨ 4 ≤ a.val ∧ i = β) → ∀ f, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f (U a) ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f H) ∧
      (∀ z y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z y τ ↔ ∃ i f g j x u, M.mem i C ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f (U 6) ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i g P ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j J ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x z j ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u f ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u y g) ∧
      ∀ n β H i f g j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n β A → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d n H (F 6) →
        (M.mem i β ∨ i = β) → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i g P → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j J →
        ∃ h, YesMetaZFC.SetTheory.LargeCardinal.It_comp_d f g h ∧ YesMetaZFC.SetTheory.LargeCardinal.It_comp_d j τ h := by
  intro M Z ω root len α T Q G E Θ A T₀ N₀ J₀ Q' G' B d Y S P F
    columns tree witness literal hα limit mid copy orderRead midLiteral copyInside copyTarget copyLegs
    elementary square
  exact YesMetaZFC.SetTheory.LargeCardinal.It_intermediary_prefix_columns_d.limit_right_l Z columns tree witness literal hα limit
    mid copy orderRead midLiteral copyInside copyTarget copyLegs elementary square
