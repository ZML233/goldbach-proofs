import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.PureFormulaReal
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TailCoordinates
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition

/-! # Devlin §4.2 的坐标尾片读出同一公式实数

在非零极限索引中，每个截点之后可取一个实际 ω 长的坐标片段。
将 i 映到 τ+i，再复合原历史的坐标图。每个片段与原坐标集读出同一实数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- τ+i 构造指定尾片的真实图及其范围。 -/
theoremₛ sharp_coordinate_omega_window_l {ω θ τ E H : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (cut : M.mem τ θ)
    (enum : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) :
    ∃ L w, M.MemberSubset L H ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w ω L ∧
      M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) w ω ∧
      (∀ x, M.mem x L ↔ ∃ i, Rd_entry_d i x w) ∧
      ∀ i x, Rd_entry_d i x w ↔ M.mem i ω ∧
        ∃ a, M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) a τ i ∧ Rd_entry_d a x E := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtainₛ f, ff, graph := ⟪i ∈ ω ↦ a ∈ θ | Formula.satisfies_isOrdinalAddition_iff(a,τ,i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    exact fun i hi => (ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) τ (ow.mem hi)).imp fun a h => h.1
  case unique =>
    intro i hi a b ha hb
    obtain_dep ⟨_, _, unique⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) τ (ow.mem hi)
    exact (unique a ha).trans (unique b hb).symm
  case bound =>
    exact fun i _ hi ha => ZF.oa_finite_bound_l Z (kp_pair_l (ZF.modelsKP Z)) hw lim cut hi ha
  obtainₛ w, wf, comp := ⟪E ∘ f⟫ via ff, enum
  obtainₛ L, range := ⟪ranₛ(w)⟫
  have sub : M.MemberSubset L H := fun x hx =>
    ((range x).mp hx).elim fun _ entry => wf.output_mem_of_pairMember entry
  have wL : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w ω L := ⟨wf.1, wf.2.1,
    fun i hi => (wf.2.2 i hi).imp fun x hx => ⟨(range x).mpr ⟨i,hx.2⟩,hx.2⟩⟩
  have ordinal {i x} (ix : Rd_entry_d i x w) : M.IsOrdinal x := by
    obtain_dep ⟨_, a, ia, ax⟩ := (comp i x).mp ix
    exact inc.1.2 a (ff.output_mem_of_pairMember ia) x ax
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) w ω := by
    refine ⟨⟨⟨ow,wL.1,wL.2.1⟩, fun _ _ _ hx => ordinal hx⟩, ?_⟩
    intro i hi j hj ij x y ix jy
    obtain_dep ⟨_, a, ia, ax⟩ := (comp i x).mp ix
    obtain_dep ⟨_, b, jb, by'⟩ := (comp j y).mp jy
    have step := (ZF.ordinalAddition_values_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) (lim.1.mem cut) (ow.mem hi) (ow.mem hj)
      ((graph i a).mp ia).2 ((graph j b).mp jb).2).mpr ij
    exact inc.2 a (ff.output_mem_of_pairMember ia) b (ff.output_mem_of_pairMember jb) step x y ax by'
  refine ⟨L,w,sub,wL,increasing,range,fun i x => ?_⟩
  exact (comp i x).trans (and_congr_right fun hi =>
    exists_congr fun a => and_congr
      ⟨fun ia => ((graph i a).mp ia).2, fun add => (graph i a).mpr ⟨hi,add⟩⟩ Iff.rfl)

variable {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

omit Z in
/-- 从同一尾集历史构造纯隶属公式实数。不同截点的真实 ω 长尾片
    都读取这份实数，原坐标图继续逐行读取历史中的最小坐标。 -/
theoremₛ sharp_tail_history_pure_real_l (ZC : M.Models ZFC)
    {ω κ θ U F c R : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (wκ : M.mem ω κ) (layer : Jh_value_d κ C)
    (height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ))
    (γ : (rt_model_l C hn).Domain) (critical : M.IsOrdinal γ.val)
    (e : (rt_model_l C hn).Domain → (rt_model_l C hn).Domain) (elem : Pe_d e)
    (moved : M.mem γ.val (e γ).val)
    (fixedLower : ∀ x : (rt_model_l C hn).Domain, M.mem x.val γ.val → e x = x)
    (fixedBase : ∀ x : (rt_model_l C hn).Domain, M.mem x.val U → e x = x)
    (base : ∀ x, M.mem x U → M.mem x κ ∧
      M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x)
    (history : SharpTailHistory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ U F)
    (large : ∀ i V, Rd_entry_d i V F →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ V)
    (lim : M.IsLimitOrdinal θ) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ b E H D, M.mem b C ∧ (∀ t, ¬ M.mem t b) ∧
      M.IsSetBijectionFromTo I E θ H ∧ M.IsIncreasingOrdinalSequence I E θ ∧
      (∀ i y, Rd_entry_d i y E ↔
        M.mem i θ ∧ Sharp_history_coordinate_d I ω c C b γ.val F i y) ∧
      (∀ x, M.mem x H ↔ ∃ i, Rd_entry_d i x E) ∧
      (∀ x, M.mem x H → M.mem x κ ∧ M.mem γ.val x) ∧
      Mc_shift_d I ω c C b b H ∧ Mc_indiscernible_d I ω c C b b H ∧
      Sharp_pure_real_d I ω C R H D ∧
      ∀ τ, M.mem τ θ → ∃ L w, M.MemberSubset L H ∧ M.IsSetFunctionFromTo I w ω L ∧
        M.IsIncreasingOrdinalSequence I w ω ∧ (∀ x, M.mem x L ↔ ∃ i, Rd_entry_d i x w) ∧
        (∀ i x, Rd_entry_d i x w ↔ M.mem i ω ∧
          ∃ a, M.IsOrdinalAddition I a τ i ∧ Rd_entry_d a x E) ∧
        Sharp_pure_real_d I ω C R L D := by
  let z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  let N := rt_model_l C hn
  obtain_dep ⟨zero, empty, zω⟩ := hw.1.1
  have zC : M.mem zero C := (height zero (hw.members_areOrdinals k zero zω)).mpr
    (card.1.transitive ω wκ zero zω)
  have nz : ∃ y, M.mem y γ.val := by
    apply Classical.byContradiction
    intro no
    let ρ : Env N 1 := ⟨fun _ => γ, fun _ => γ⟩
    let φ : Formula 1 1 := Formula.isEmpty .newest
    have hφ : φ.FreeClosed := Formula.isEmpty_freeClosed _ rfl
    have start : Formula.satisfies ρ φ := (Formula.satisfies_isEmpty_iff ρ .newest).mpr
      (fun y hy => no ⟨y.val,hy⟩)
    have finish := (elem φ hφ ρ).mp start
    exact ((Formula.satisfies_isEmpty_iff (image_env_l e ρ) .newest).mp finish) γ moved
  have low := critical.empty_mem_of_nonempty k nz empty
  obtain_dep ⟨b,E,H,_,empty',bij,increasing,read,_,range,bounds,shift,ind⟩ :=
    sharp_tail_history_coordinates_l ZC (B := zero) (u₀ := zero)
      hw standard model card wκ layer height γ critical e elem moved fixedLower fixedBase base history large
      (fun x hx => (empty x hx).elim) low
  have eq : b = zero := z.1.eq_of_same_members b zero
    (fun x => ⟨fun h => (empty' x h).elim, fun h => (empty x h).elim⟩)
  subst b
  have HC : M.MemberSubset H C := fun x hx =>
    (height x (card.1.mem (bounds x hx).1)).mpr (bounds x hx).1
  obtain_dep ⟨D, real⟩ := sharp_pure_real_exists_l z ω C R H
  refine ⟨zero,E,H,D,zC,empty,bij,increasing,read,range,bounds,shift,ind,real,?_⟩
  intro τ hτ
  obtain_dep ⟨L,w,sub,wL,wi,ran,readW⟩ :=
    sharp_coordinate_omega_window_l z hw lim hτ bij.1.1 increasing
  exact ⟨L,w,sub,wL,wi,ran,readW,real.window_l z hw model.1 HC zC ind sub wL wi⟩

end YesMetaZFC.SetTheory.InnerModel
