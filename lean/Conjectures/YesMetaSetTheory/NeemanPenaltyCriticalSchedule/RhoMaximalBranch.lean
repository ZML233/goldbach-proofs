import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TailOrdinalFixation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.Pmax.Prep.MASyntax

/-! # ρ-极大树的枝与局部界

记录逐阶段的 ρ 和实际后继边的临界点读数。ρ-非重叠比较临界点与
较早的标签，ρ-完全性说明同一条超幂边将临界点送过所属标签。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure It_rho_labels_d (α H : M.Domain) : Prop where
  function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H
  domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α H
  ordinals : ∀ i ρ, Rd_entry_d i ρ H → M.IsOrdinal ρ
  increasing : ∀ i j ρ σ, M.mem i j → Rd_entry_d i ρ H → Rd_entry_d j σ H → M.mem ρ σ

structure It_rho_moves_d (ω T Q G E B H : M.Domain) : Prop where
  stages : ∀ i a, M.mem i B → Rd_entry_d i a Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) a
  /-- A successor arrow is the active extender step with its actual payload.
  Non-overlap puts every label before the parent below or at κ and puts κ
  strictly below the parent's label. Completeness puts the owner label below j(κ). -/
  edge : ∀ i j n a X R f, M.mem i B → M.mem j B → M.SuccessorOf j n →
    It_pred_d T i j → Rd_entry_d i a Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R →
    It_map_d G i j f →
    ∃ p κ L F κ' owner target, Rd_entry_d n owner Q ∧ Rd_entry_d j target Q ∧
      Rd_entry_d n p E ∧ It_payload_d p κ L F ∧ It_active_d Z ω owner a target f p ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ κ' ∧
      (∀ ρ, Rd_entry_d i ρ H → M.mem κ ρ) ∧
      (∀ s ρ, M.mem s i → Rd_entry_d s ρ H → M.MemberSubset ρ κ) ∧
      ∀ ρ, Rd_entry_d n ρ H → M.mem ρ κ'

/-- The table of values of ρ_{<i} is an internal function graph. -/
set_predicate It_rho_floor_d / it_rho_floor_m (H i ρ) in M :=
  ⟪∀ x, x ∈ ρ ↔ ∃ j ∈ i, ∃ r, rd_entry0_sat_l(j, r, H) ∧ x ∈ r⟫

theoremₛ It_rho_labels_d.floor_exists_l {α H} (labels : It_rho_labels_d Z α H) :
    ∃ A, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α A ∧
      ∀ i a, Rd_entry_d i a A ↔ M.mem i α ∧ It_rho_floor_d H i a := by
  have hKP := ZF.modelsKP Z
  obtain_dep ⟨V, range⟩ := ZF.exists_range_of_setFunction Z (kp_pair_l hKP) labels.function labels.domain
  obtainₛ D, R, A, f, values := ⟪i ∈ α ↦ a | It_rho_floor_d(H, i, a)⟫ using (kp_pair_l hKP)
  case total =>
    intro i _
    obtainₛ F, fs := ⟪r ∈ V | ∃ j ∈ i, rd_entry0_sat_l(j, r, H)⟫
    obtainₛ a, un := ⟪⋃ F⟫
    exact ⟨a, fun x => (un x).trans ⟨
      fun ⟨r, hr, hx⟩ => by
        obtain_dep ⟨_, j, hj, jr⟩ := (fs r).mp hr
        exact ⟨j, hj, r, jr, hx⟩,
      fun ⟨j, hj, r, jr, hx⟩ =>
        ⟨r, (fs r).mpr ⟨(range r).mpr ⟨j, jr⟩, j, hj, jr⟩, hx⟩⟩⟩
  case unique =>
    intro i _ a b ha hb
    exact Z.1.eq_of_same_members a b (fun x => (ha x).trans (hb x).symm)
  exact ⟨A, f.1, f.2.1, values⟩

theoremₛ It_rho_labels_d.floor_ordinal_l {α H i a} (labels : It_rho_labels_d Z α H)
    (floor : It_rho_floor_d H i a) : M.IsOrdinal a := by
  have hKP := ZF.modelsKP Z
  obtain_dep ⟨V, range⟩ := ZF.exists_range_of_setFunction Z (kp_pair_l hKP) labels.function labels.domain
  obtainₛ F, fs := ⟪r ∈ V | ∃ j ∈ i, rd_entry0_sat_l(j, r, H)⟫
  have union : M.IsUnionOf a F := fun x => (floor x).trans ⟨
    fun ⟨j, hj, r, jr, hx⟩ => ⟨r, (fs r).mpr ⟨(range r).mpr ⟨j, jr⟩, j, hj, jr⟩, hx⟩,
    fun ⟨r, hr, hx⟩ => by
      obtain_dep ⟨_, j, hj, jr⟩ := (fs r).mp hr
      exact ⟨j, hj, r, jr, hx⟩⟩
  exact Structure.IsOrdinal.of_union hKP union (fun r hr => by
    obtain_dep ⟨_, j, _, h⟩ := (fs r).mp hr
    exact labels.ordinals j r h)

theoremₛ It_rho_labels_d.floor_successor_l {α H j n a ρ} (labels : It_rho_labels_d Z α H)
    (succ : M.SuccessorOf j n) (floor : It_rho_floor_d H j a) (label : Rd_entry_d n ρ H) : a = ρ := by
  apply Z.1.eq_of_same_members
  intro x
  refine ⟨?_, fun hx => (floor x).mpr ⟨n, succ.predecessor_mem, ρ, label, hx⟩⟩
  intro hx
  obtain_dep ⟨t, tj, r, label', xr⟩ := (floor x).mp hx
  rcases (succ t).mp tj with tn | eq
  · exact (labels.ordinals n ρ label).transitive r (labels.increasing t n r ρ tn label' label) x xr
  · have e := Z.1.eq_of_same_members t n eq
    exact labels.function.2 n r ρ (e ▸ label') label ▸ xr

include Z in
/-- The first branch point above i is an actual successor stage with tree predecessor i. -/
theoremₛ It_branch_d.next_successor_l {α T B i} (order : It_order_d α T)
    (lim : M.IsLimitOrdinal α) (branch : It_branch_d α T B) (hi : M.mem i B) :
    ∃ j n, M.mem j B ∧ M.SuccessorOf j n ∧ It_pred_d T i j := by
  have hiα := branch.subset i hi
  have trans {a b c} (hc : M.mem c α) (ab : M.mem a b) (bc : M.mem b c) :=
    (order.ordinal.mem hc).transitive b bc a ab
  obtain_dep ⟨t, ht, it⟩ := lim.2.2 i hiα
  obtain_dep ⟨j₀, hj₀, le⟩ := branch.cofinal t ht
  have ij₀ := le.elim (fun e => e ▸ it) (trans (branch.subset j₀ hj₀) it)
  obtainₛ C, read := ⟪j ∈ B | i ∈ j⟫
  obtain_dep ⟨j, hjC, least⟩ := order.ordinal.least_eq_l Z.1
    (fun q hq => branch.subset q ((read q).mp hq).1) ⟨j₀, (read j₀).mpr ⟨hj₀, ij₀⟩⟩
  obtain_dep ⟨hj, ij⟩ := (read j).mp hjC
  have hjα := branch.subset j hj
  have noBetween {v} (iv : M.mem i v) (vj : M.mem v j) (hv : M.mem v B) : False := by
    rcases least v ((read v).mpr ⟨hv, iv⟩) with eq | jv
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) j (eq.symm ▸ vj)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) j (trans hjα jv vj)
  rcases (order.ordinal.mem hjα).classify Z.1 with none | ⟨n, _, succ⟩ | limit
  · exact (none i ij).elim
  · obtain_dep ⟨k, pred⟩ := order.predecessor n j hjα succ
    have kα := order.ordinal.transitive j hjα k pred.1
    have kj := (pred.2 k).mpr (Or.inr (order.refl k kα))
    have ik := ((pred.2 i).mp (branch.forward_l order hi hj (Or.inr ij))).elim
      (fun eq => (KP.mem_irrefl_d (ZF.modelsKP Z) j (eq ▸ ij)).elim) id
    rcases order.forward i k ik with rfl | lt
    · exact ⟨j, n, hj, succ, pred⟩
    · exact (noBetween lt pred.1 (branch.down k j kj hj)).elim
  · obtain_dep ⟨r, rj, ir⟩ := limit.2.2 i ij
    obtain_dep ⟨v, vj, vjT, above⟩ := order.cofinal j hjα limit r rj
    have iv := above.elim (fun eq => eq ▸ ir)
      (trans (order.ordinal.transitive j hjα v vj) ir)
    exact (noBetween iv vj (branch.down v j vjT hj)).elim

end YesMetaZFC.SetTheory.LargeCardinal
