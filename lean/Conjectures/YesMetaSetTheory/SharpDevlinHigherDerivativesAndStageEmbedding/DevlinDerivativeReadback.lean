import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinDerivativeReal
import Conjectures.YesMetaSetTheory.SharpDevlinHigherDerivativesAndStageEmbedding.DevlinHullReadback

/-! # 从同一导集图、坐标图和公式实数读回实际壳逆图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 每个坐标都来自截后原行的实际逆坍塌。一个逆图将原临界点送到该坐标，
    同时固定所有后行及其坐标。公式实数使用这一份坐标图。 -/
theoremₛ sharp_devlin_derivative_readback_l (ZC : M.Models ZFC)
    {ω κ θ τ χ U F W c R : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (wκ : M.mem ω κ) (layer : Jh_value_d κ C)
    (height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ))
    (γ : ((rt_model_l C hn)).Domain) (critical : M.IsOrdinal γ.val)
    (e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain) (elem : Pe_d e)
    (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → e x = x)
    (fixedZero : ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val κ →
      Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x.val → e x = x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) τ U F)
    (ord : M.IsOrdinal χ)
    (root : ∀ x, M.mem x U ↔ M.mem x χ ∧ M.mem γ.val x ∧
      Sharp_gamma_zero_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ.val x)
    (top : Rd_entry_d θ W F) (point : M.mem κ W) (lim : M.IsLimitOrdinal θ) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ T G d E H D,
      (∀ x, M.mem x T ↔ M.mem x κ ∧ Sharp_gamma_zero_d I γ.val x) ∧
      SharpTailHistory_d I θ T G ∧
      (∀ i A, M.PairMember I i A G ↔ M.mem i θ ∧ ∃ V, M.PairMember I i V F ∧
        ∀ x, M.mem x A ↔ M.mem x V ∧ M.mem x κ) ∧
      M.mem d C ∧ (∀ x, ¬ M.mem x d) ∧
      M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
      (∀ i y, Rd_entry_d i y E ↔ M.mem i θ ∧ Sharp_history_coordinate_d I ω c C d γ.val G i y) ∧
      (∀ x, M.mem x H ↔ ∃ i, Rd_entry_d i x E) ∧
      (∀ x, M.mem x H → M.mem x κ ∧ M.mem γ.val x) ∧
      Mc_shift_d I ω c C d d H ∧ Mc_indiscernible_d I ω c C d d H ∧
      Sharp_pure_real_d I ω C R H D ∧
      ∀ i y, Rd_entry_d i y E → ∃ A, Rd_entry_d i A G ∧
        ∃ X P Q a S, SharpOrdinalHull_d hn γ A X ∧ Mc_iso_d X C P ∧
          Smem_d I a C S ∧ M.IsSetBijectionFromTo I Q C X ∧ Smap_d I ω a a C C Q ∧
          (∀ x z, Rd_entry_d x z Q ↔ Rd_entry_d z x P) ∧ ¬ M.mem γ.val X ∧
          ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ (∀ x, Rd_entry_d (j x).val x.val P) ∧
            (j γ).val = y ∧ (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val γ.val → j x = x) ∧
            M.IsOrdinal y ∧ M.mem γ.val y ∧ M.mem y X ∧ Rd_entry_d γ.val y Q ∧
            (∀ x, M.mem x X → M.mem x y → M.mem x γ.val) ∧
            ∀ l B, M.mem i l → Rd_entry_d l B G →
              (∀ x, M.mem x B → Rd_entry_d x x Q ∧
                ∃ K L O, McOrdinalSection_d I X P x x K L O ∧ M.IsWellOrderType I L K x) ∧
              ∃ Y, SharpOrdinalHull_d hn γ B Y ∧ M.MemberSubset Y X ∧
                (∀ x, M.mem x Y → Rd_entry_d x x Q) ∧
                ∀ z, Rd_entry_d l z E → M.mem z Y ∧ M.mem y z ∧ Rd_entry_d z z Q := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have card := ((root κ).mp ((history.read θ W top κ).mp point).1).2.2.1.1
  obtain ⟨T, G, d, E, H, D, typed, restricted, read, dC, empty, bij, inc, coords,
      range, bounds, shifts, ind, real, _⟩ :=
    sharp_devlin_derivative_pure_real_l ZC hw standard model wκ layer height γ critical
      e elem moved fixedLower fixedZero history ord root top point lim
  have base (x : M.Domain) (hx : M.mem x T) : M.mem x κ ∧ M.IsCardinal I x :=
    let h := (typed x).mp hx
    ⟨h.1, h.2.1.1⟩
  have fixed (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val T) : e x = x :=
    let h := (typed x.val).mp hx
    fixedZero x h.1 h.2
  have nontrivial : e γ ≠ γ := by
    intro same
    exact KP.mem_irrefl_d k γ.val (congrArg Subtype.val same ▸ moved)
  refine ⟨T, G, d, E, H, D, typed, restricted, read, dC, empty, bij, inc, coords,
    range, bounds, shifts, ind, real, ?_⟩
  intro i y iy
  have hi := ((coords i y).mp iy).1
  obtain ⟨A, iA⟩ := (restricted.sequence.2.2 i).mp hi
  obtain ⟨_, V, iV, cut⟩ := (read i A).mp iA
  obtain ⟨B, J, prefixMembers, bijB, _⟩ :=
    SharpTailHistory_d.derivative_prefix_l I Z history root hi iV top κ point
  have same := Z.1.eq_of_same_members B A (fun x => (prefixMembers x).trans (cut x).symm)
  subst B
  exact ⟨A, iA, SharpTailHistory_d.devlin_hull_readback_l ZC hw standard model card wκ
    layer γ critical elem nontrivial fixedLower fixed base restricted iA ⟨J, bijB.1⟩
    dC empty coords iy⟩

end YesMetaZFC.SetTheory.InnerModel
