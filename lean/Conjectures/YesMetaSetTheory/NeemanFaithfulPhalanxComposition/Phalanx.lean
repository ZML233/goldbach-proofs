import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.RhoMaximalBranch
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.Card.Aleph.Basic

/-! # Neeman 定义 4.1.10–4.1.11

模型、截点和嵌入都用内部函数图表示。共同秩层由各节点的相对层级读出。
完全忠实性使用较早源节点模型中的基数后继。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- `α` 是末节点，`length` 是模型表的定义域。截点序列到 `α` 为止。 -/
structure It_phalanx_d (α length Q H : M.Domain) : Prop where
  ordinal : M.IsOrdinal α
  length_spec : M.SuccessorOf length α
  model_function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q
  model_domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) length Q
  models : ∀ i a, Rd_entry_d i a Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) a
  cuts : It_rho_labels_d Z α H
  cut_mem : ∀ i a X R ρ, Rd_entry_d i a Q →
    Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R → Rd_entry_d i ρ H → M.mem ρ X
  common_rank : ∀ i j a b X R Y S ρ, M.mem i j → Rd_entry_d i a Q → Rd_entry_d j b Q →
    Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R → Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S →
    Rd_entry_d i ρ H → ∃ V, M.mem V X ∧ M.mem V Y ∧ Vr_d X ρ V ∧ Vr_d Y ρ V

theoremₛ It_phalanx_d.model_l {α length Q H i}
    (phalanx : It_phalanx_d Z α length Q H) (hi : M.mem i length) :
    ∃ a X R, Rd_entry_d i a Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R ∧ M.TransitiveSet X := by
  obtain_dep ⟨a, row⟩ := (phalanx.model_domain i).mp hi
  obtain_dep ⟨X, R, model, trans⟩ := phalanx.models i a row
  exact ⟨a, X, R, row, model, trans⟩

/-- 同指标的初等图逐项送截点到截点，并在各较早节点的截取层及截点上相合。 -/
structure It_phalanx_embedding_d (ω length Q H Q' H' P : M.Domain) : Prop where
  function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P
  domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) length P
  elementary : ∀ i a b X R Y S f, Rd_entry_d i a Q → Rd_entry_d i b Q' →
    Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R → Smem_d (kp_pair_l (ZF.modelsKP Z)) b Y S →
    Rd_entry_d i f P → Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b X Y f
  cut : ∀ i ρ ρ' f, Rd_entry_d i ρ H → Rd_entry_d i ρ' H' → Rd_entry_d i f P →
    Rd_entry_d ρ ρ' f
  agree : ∀ i j a X R ρ V f g, M.mem i j → Rd_entry_d i a Q →
    Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R → Rd_entry_d i ρ H →
    M.mem V X → Vr_d X ρ V → Rd_entry_d i f P → Rd_entry_d j g P →
    ∀ x, M.mem x V ∨ x = ρ → ∃ y, Rd_entry_d x y f ∧ Rd_entry_d x y g

/-- 在带隶属呈示的传递模型内部解释基数后继。 -/
noncomputable def It_cardinal_successor_d (X ρ ν : M.Domain) : Prop :=
  ∃ hρ : M.mem ρ X, ∃ hν : M.mem ν X,
    Formula.satisfies
      (⟨Fin.cases ⟨ν, hν⟩ (fun _ => ⟨ρ, hρ⟩), fun _ => ⟨ρ, hρ⟩⟩ :
        Env (rt_model_l X ⟨⟨ρ, hρ⟩⟩) 2)
      (Formula.isCardinalSuccessor kpair_convention_l .newest (.bound 1))

/-- 定义 4.1.11 的第 4 条。比较所有实际图在较早源节点的后继基数秩层上的值。 -/
structure It_phalanx_completely_faithful_d (Q H P : M.Domain) : Prop where
  levels : ∀ i a X R ρ, Rd_entry_d i a Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R →
    Rd_entry_d i ρ H → ∃ ν V, It_cardinal_successor_d X ρ ν ∧ M.mem V X ∧ Vr_d X ν V
  agree : ∀ i j a X R ρ ν V f g, M.mem i j → Rd_entry_d i a Q →
    Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R →
    Rd_entry_d i ρ H → It_cardinal_successor_d X ρ ν → M.mem V X → Vr_d X ν V →
    Rd_entry_d i f P → Rd_entry_d j g P →
    ∀ x, M.mem x V → ∃ y, Rd_entry_d x y f ∧ Rd_entry_d x y g

end YesMetaZFC.SetTheory.LargeCardinal
