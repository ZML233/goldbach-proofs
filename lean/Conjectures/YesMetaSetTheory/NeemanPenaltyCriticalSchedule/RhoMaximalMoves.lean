import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.RhoMaximalBranch
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement

/-! # 从实际扩展器读取 ρ-极大树的局部临界点

用操作表中的载荷恢复同一条超幂边。所属模型的相对幂集与有限幂子集
一致性解释施加源中的测度。临界点由超幂计算，前驱的最小性给出非重叠。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对同一条活动边计算临界点及其像的支撑下界。 -/
private theorem it_active_critical_support_l {ω c d b f p κ L F X R Y S N W K K'}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R) (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N W)
    (tn : M.TransitiveSet N) (power : Sc_power_d X)
    (payload : It_payload_d p κ L F) (active : It_active_d Z ω c d b f p) :
    ∃ κ', Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) Y f κ κ' ∧ M.MemberSubset L κ' := by
  let Kp := ZF.modelsKP Z
  obtain_dep ⟨loc, agree, ultra⟩ := active.read_l Z owner parent mx my mn tn payload
  obtain_dep ⟨ok, oL⟩ := loc.ordinals_l Kp owner.transitive owner.code
  obtain_dep ⟨_, hκ, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have κL : M.mem κ L := pre.1.2.2.2.2.1
  obtain_dep ⟨K₀, ownerκ⟩ := owner.rebase_l hκ (ok.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l Z owner.omega owner.transitive mx owner.theory hκ ok)
  obtain_dep ⟨K₁, parentκ⟩ := agree.subset_l.alphabet_l Z ownerκ parent ok
  have rev : Ea_agree_d ω κ Y X := fun n D A hn ds sub => (agree n D A hn ds sub).symm
  have family := (loc.measures_l Z owner.omega (ownerκ.read_source_l Z) ownerκ.code
    ownerκ.theory (fun _ D _ hD _ => power D hD)).transfer_l agree
  have j := ultra.elementary_l Z my.1 mn.1
  obtain_dep ⟨κ', _, image⟩ := j.1.1.2.2 κ parentκ.cardinal_mem
  have critical := ultra.critical_l Z parentκ family ownerκ rev loc κL my mn image
  have coherent := (loc.coherent_l Z (ownerκ.read_source_l Z) ownerκ.code).transfer_l Z agree
  have atoms := loc.atoms_l Z (ownerκ.read_source_l Z) ownerκ.code
  have normal := (loc.normal_l Z (ownerκ.read_source_l Z) ownerκ.code).transfer_l
    Z ownerκ parentκ rev.subset_l
  exact ⟨κ', critical, ultra.support_l Z parentκ family coherent atoms normal ok oL my mn image⟩

/-- 若操作表使用实际扩展器，支撑超过其所属 ρ，且前驱是临界点首次低于
ρ 的阶段，则实际共尾枝满足严格临界点证明所用的逐边条件。 -/
theoremₛ It_tree_d.rho_moves_of_support_l {ω c₀ θ U Q G E B H}
    (tree : It_tree_d Z ω c₀ θ U Q G E)
    (branch : It_branch_d θ U B) (labels : It_rho_labels_d Z θ H)
    (stages : ∀ i a, M.mem i θ → Rd_entry_d i a Q →
      ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R ∧ M.TransitiveSet X ∧ Sc_power_d X)
    (active : ∀ n p, Rd_entry_d n p E → ∃ κ L F, It_payload_d p κ L F)
    (support : ∀ n p κ L F ρ, Rd_entry_d n p E → It_payload_d p κ L F →
      Rd_entry_d n ρ H → M.mem ρ L)
    (least : ∀ n i j p κ L F, M.SuccessorOf j n → It_pred_d U i j →
      Rd_entry_d n p E → It_payload_d p κ L F →
      (∀ ρ, Rd_entry_d i ρ H → M.mem κ ρ) ∧
      ∀ q ρ, M.mem q i → Rd_entry_d q ρ H → ¬ M.mem κ ρ) :
    It_rho_moves_d Z ω U Q G E B H := by
  let Kp := ZF.modelsKP Z
  let diagram := tree.diagram
  let order := diagram.order
  have sourceAt i a (hi : M.mem i θ) (row : Rd_entry_d i a Q) :
      ∃ X R K, Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R ∧ Sc_power_d X := by
    obtain_dep ⟨X, R, model, trans, power⟩ := stages i a hi row
    obtain_dep ⟨Y, S, K, other, source⟩ := (tree.sources i a row).mem_l Z ⟨X, R, model, trans⟩
    obtain_dep ⟨eX, eR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) other.1 model.1
    subst Y S
    exact ⟨X, R, K, model, source, power⟩
  refine ⟨?_, ?_⟩
  · intro i a hi row
    obtain_dep ⟨X, R, model, trans, _⟩ := stages i a (branch.subset i hi) row
    exact ⟨X, R, model, trans⟩
  · intro i j n a Y S f hi hj succ pred row my hf
    have hiθ := branch.subset i hi
    have hjθ := branch.subset j hj
    have hnθ := order.ordinal.transitive j hjθ n succ.predecessor_mem
    obtain_dep ⟨k, c, d, b, g, p, pred', ownerRow, parentRow, targetRow, hg, hp, step⟩ :=
      tree.steps n j hjθ succ
    have e := pred'.unique_l Z order pred hjθ
    subst k
    have e := diagram.model_function.2 i d a parentRow row
    subst d
    have e := diagram.map_unique_l Z hg hf
    subst g
    obtain_dep ⟨κ, L, F, payload⟩ := active n p hp
    have real : It_active_d Z ω c a b f p := by
      rcases step with ⟨empty, _, _, _⟩ | real
      · obtain_dep ⟨s, pk, _⟩ := payload
        obtain_dep ⟨x, _, _, _, hx⟩ := pk
        exact (empty x ((hx x).mpr (Or.inl rfl))).elim
      · exact real
    obtain_dep ⟨X, R, K, mx, owner, power⟩ := sourceAt n c hnθ ownerRow
    obtain_dep ⟨Y₀, S₀, K', my₀, parent, _⟩ := sourceAt i a hiθ row
    obtain_dep ⟨eY, eS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my₀.1 my.1
    subst Y₀ S₀
    obtain_dep ⟨N, W, mn, tn, _⟩ := stages j b hjθ targetRow
    obtain_dep ⟨κ', crit, large⟩ :=
      it_active_critical_support_l Z owner parent mx my mn tn power payload real
    obtain_dep ⟨below, earlier⟩ := least n i j p κ L F succ pred hp payload
    refine ⟨p, κ, L, F, κ', c, b, ownerRow, targetRow, hp, payload, real, crit, below, ?_, ?_⟩
    · intro q ρ qi label
      rcases KP.ordinal_trichotomy_l Kp (labels.ordinals q ρ label) crit.ordinal with eq | less | greater
      · exact fun x hx => eq ▸ hx
      · exact crit.ordinal.transitive ρ less
      · exact (earlier q ρ qi label greater).elim
    · intro ρ label
      exact large ρ (support n p κ L F ρ hp payload label)

end YesMetaZFC.SetTheory.LargeCardinal
