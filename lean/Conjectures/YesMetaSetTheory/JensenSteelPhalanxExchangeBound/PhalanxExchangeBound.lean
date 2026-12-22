import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxSuccessorMeasure

/-! # 原后继的前驱交换点与稳定性

在前驱严格早于扩张子拥有者的分支，从原交换点列读取临界点的严格界。
完整前驱中任何短双射都把交换点的隶属关系编到临界点以下。将原关系码
交给拥有者坍塌，恢复同一双射，违反交换点在拥有者中的基数性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- CMIP 的最早前驱法则。在实际活动载荷下，原树前驱是原交换序数列中
    首个严格超过该载荷临界点的位置。 -/
noncomputable def Js_first_exchange_d (T E νTable : M.Domain) : Prop :=
  ∀ i s p κ L F, M.SuccessorOf s i → Rd_entry_d i p E → It_payload_d p κ L F →
    ∀ k, M.mem k s → (It_pred_d T k s ↔
      (∃ ν, Rd_entry_d k ν νTable ∧ M.mem κ ν) ∧
      ∀ h μ, M.mem h k → Rd_entry_d h μ νTable → ¬ M.mem κ μ)

private theoremₛ js_phalanx_no_short_exchange_bijection_l
    {ω κ K X V J P R cut a f : M.Domain}
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X V) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J P R)
    (back : Ea_subset_d ω κ X P) (oCut : M.IsOrdinal cut) (κcut : M.mem κ cut)
    (cardinal : ∀ b g, M.mem b cut → M.mem g P → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g b cut)
    (short : a = κ ∨ M.mem a κ) (fX : M.mem f X) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a cut) : False := by
  have aP := short.elim (fun eq => eq.symm ▸ owner.cardinal_mem)
    (owner.transitive κ owner.cardinal_mem a)
  have aCut := short.elim (fun eq => eq.symm ▸ κcut) (oCut.transitive κ κcut a)
  have aκ : M.MemberSubset a κ := short.elim (fun eq x hx => eq ▸ hx) ((oCut.mem κcut).transitive a)
  obtain_dep ⟨W, hW, bound, iso⟩ := ep_transitive_code_l Z parent oCut.transitive fX bij
  have fP := (back.collapse_l Z parent owner aP
    ((owner.cardinal_small_l (ZF.modelsKP Z)).mono_l aκ) hW (fun p hp => by
      obtain_dep ⟨x, hx, y, hy, pair⟩ := bound p hp
      exact ⟨x, aκ x hx, y, aκ y hy, pair⟩) iso).2
  exact cardinal a f aCut fP bij

/-- 引理 4.8 的 `ξ < α` 分支。交换点的内部基数性属于原拥有者，短双射
    只能在同一个完整施加前驱中取。所得 `κ⁺` 和同一原正规测度共同触发
    原前缀的稳定性条款 (2)。 -/
theoremₛ js_phalanx_exchange_overflow_obstruction_l
    {ω Ω T Q E νTable cutTable i s k c b P R X V p κ L F H U ν cut γ : M.Domain}
    (hω : M.IsOmega ω) (sources : ∀ h d, Rd_entry_d h d Q → It_source_d Z ω d)
    (first : Js_first_exchange_d T E νTable)
    (funν : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) νTable) (succ : M.SuccessorOf s i)
    (pred : It_pred_d T k s) (earlier : M.mem k i)
    (hc : Rd_entry_d i c Q) (hb : Rd_entry_d k b Q)
    (move : Rd_entry_d i p E) (payload : It_payload_d p κ L F)
    (νRow : Rd_entry_d k ν νTable) (cutRow : Rd_entry_d k cut cutTable)
    (exchange : ∀ h v l, M.mem h i → Rd_entry_d h v νTable → Rd_entry_d h l cutTable →
      M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l P ∧
        ∀ a f, M.mem a l → M.mem f P → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a l)
    (mp : Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R) (tp : M.TransitiveSet P) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) b X V) (tx : M.TransitiveSet X)
    (oΩ : M.IsOrdinal Ω) (noΩ : ¬ M.mem Ω P) (height : Ra_height_d Ω X)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L F) (agree : Ea_agree_d ω κ P X)
    (cf : Js_internal_cofinality_d X κ γ) (measure : Js_owner_measure_d Z ω P κ L F H U)
    (stable : ∀ δ, Js_internal_cardinal_successor_d Z X κ δ → (δ = cut ∨ M.mem δ cut) →
      ∀ (hκ : M.mem κ P) (hU : M.mem U P),
        ¬ Nm_measure_d (M := rt_model_l P ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨U, hU⟩) : False := by
  obtain_dep ⟨⟨v, vRow, κv⟩, _⟩ := (first i s p κ L F succ move payload k pred.1).mp pred
  have κν : M.mem κ ν := (funν.2 k v ν vRow νRow) ▸ κv
  obtain ⟨oCut, νcut, cutP, cardinal⟩ := exchange k ν cut earlier νRow cutRow
  have κcut := νcut κ κν
  have cutΩ : M.mem cut Ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oCut oΩ with eq | lt | gt
    · exact (noΩ (eq ▸ cutP)).elim
    · exact lt
    · exact (noΩ (tp cut cutP Ω gt)).elim
  have cutX := ((height cut).mp cutΩ).1
  obtain_dep ⟨P', R', _, mp', owner⟩ := (sources i c hc).mem_l Z ⟨P, R, mp, tp⟩
  obtain ⟨eqP, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mp'.1 mp.1
  subst P' R'
  obtain_dep ⟨X', V', _, mx', parent⟩ := (sources k b hb).mem_l Z ⟨X, V, mx, tx⟩
  obtain ⟨eqX, eqV⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx'.1 mx.1
  subst X' V'
  obtain_dep ⟨hκ, hU, normal⟩ := measure.2.2.2
  obtain_dep ⟨_, _, _, _, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  have pre := ((Formula.satisfies_conj_iff _ _ _).mp sat).1
  simp only [ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have hωκ := cf.ordinal.transitive ω (show M.mem ω κ from pre.2.2.1)
  obtain_dep ⟨_, ownerκ⟩ := owner.rebase_l hκ hωκ
    (sc_ordinal_small_l Z hω tp mp owner.theory hκ cf.ordinal)
  obtain_dep ⟨_, parentκ⟩ := parent.rebase_l cf.member hωκ
    (sc_ordinal_small_l Z hω tx mx parent.theory cf.member cf.ordinal)
  have back : Ea_subset_d ω κ X P := fun n D A hn space sub =>
    (agree n D A hn space sub).mpr
  obtain_dep ⟨δ, next, bound⟩ := js_phalanx_internal_successor_bound_l Z parentκ cutX oCut κcut
    (fun a f small fX bij =>
      js_phalanx_no_short_exchange_bijection_l Z parentκ ownerκ back oCut κcut cardinal small fX bij)
  exact stable δ next bound hκ hU normal

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
