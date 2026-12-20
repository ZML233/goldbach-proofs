import YesMetaZFC.SetTheory.LargeCardinal.Extender.SkolemSource
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition

/-! # 目标模型内的序数加 ω

用目标模型已有的有限序列集写出加法的有界判据。随后对实际属于该模型的
ω 序列应用内部有界性。整个论证允许背景中的 δ 具有可数共尾度。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 有限后继链的任一坐标都是原序数加法的相应值。 -/
private theoremₛ it_finite_add_read_l {ω δ θ e s g : M.Domain}
    (hw : M.IsOmega ω) (hs : M.mem s ω) (z : ∀ x, ¬ M.mem x e)
    (fn : Fn0_d s δ g) (base : Rd_entry_d e θ g)
    (step : ∀ i j, M.mem i s → M.mem j s → ∀ a b, M.mem a δ → M.mem b δ →
      M.SuccessorOf j i → Rd_entry_d i a g → Rd_entry_d j b g → M.SuccessorOf b a) :
    ∀ i a, M.mem i s → Rd_entry_d i a g → M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) a θ i := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have all : ∀ i, M.mem i ω → M.mem i s →
      ∀ a, Rd_entry_d i a g → M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) a θ i := by
    apply hw.induction (fun i => M.mem i s → ∀ a, Rd_entry_d i a g → M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) a θ i)
    · obtainₛ D, spec := ⟪i ∈ ω | i ∈ s →
        ∀ a, rd_entry0_sat_l(i,a,g) → Formula.satisfies_isOrdinalAddition_iff(a,θ,i)⟫ using (kp_pair_l (ZF.modelsKP Z))
      exact ⟨D, spec⟩
    · intro z' empty hz' a za
      have ee := Z.1.eq_of_empty_l empty z
      subst z'
      have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 e a θ za base
      exact (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) z).mpr eq
    · intro i hi ih j next hj b jb
      have his := (ow.mem hs).transitive j hj i next.predecessor_mem
      obtain_dep ⟨a, ha, ia⟩ := fn.2.1 i his
      exact (ZF.ordinalAddition_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) (ow.mem hi) next).mpr
        ⟨a, ih his a ia, step i j his hj a b ha (fn.bound_l jb).2 next ia jb⟩
  exact fun i a hi ia => all i (ow.transitive s hs i hi) hi a ia

/-- 相对源中的实际加法序列。有限见证用同一集合中的函数图表示。 -/
theoremₛ it_intermediary_omega_sequence_l {ω δ θ P R c K : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K P R) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R)
    (hδ : M.mem δ P) (lim : M.IsLimitOrdinal δ) (below : M.mem θ δ) :
    ∃ f, M.mem f P ∧ Fn0_d ω δ f ∧
      ∀ n y, Rd_entry_d n y f → M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) y θ n := by
  have hw := source.omega
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have hθ := source.transitive δ hδ θ below
  obtain_dep ⟨e, hz, he⟩ := hw.1.1
  obtain_dep ⟨D, hD, space⟩ := (source.sequences_l (ZF.modelsKP Z)).1 δ hδ
  let ρ : Env M 5 := ⟨Fin.cases D (Fin.cases δ (Fin.cases θ (Fin.cases e (fun _ => ω)))), fun _ => ω⟩
  let chain : Formula 1 9 := Formula.forallMem (.bound 1) <|
    Formula.forallMem (.bound 2) <| Formula.forallMem (.bound 7) <| Formula.forallMem (.bound 8) <|
      .imp
        (.conj (KP.succ0_m (.bound 2) (.bound 3))
          (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 4)) (rd_entry0_m (.bound 2) .newest (.bound 4))))
        (KP.succ0_m .newest (.bound 1))
  let φ : BinarySchema 5 := {
    code := closedₛ[by simp -implicitDefEqProofs [chain, Definitional.Formula.FreeClosed]]
      (Formula.existsMem (.bound 6) <| Formula.existsMem (.bound 3) <|
      .conj (KP.succ0_m (.bound 1) (.bound 3)) <|
      .conj (fn0_m (.bound 1) (.bound 5) .newest) <|
      .conj (rd_entry0_m (.bound 7) (.bound 6) .newest) <|
      .conj (rd_entry0_m (.bound 3) (.bound 2) .newest) chain) }
  have sat n y : φ.denote ρ n y ↔
      ∃ s, M.mem s ω ∧ ∃ g, M.mem g D ∧
        M.SuccessorOf s n ∧ Fn0_d s δ g ∧ Rd_entry_d e θ g ∧ Rd_entry_d n y g ∧
        ∀ i, M.mem i s → ∀ j, M.mem j s → ∀ a, M.mem a δ → ∀ b, M.mem b δ →
          (M.SuccessorOf j i ∧ Rd_entry_d i a g ∧ Rd_entry_d j b g) → M.SuccessorOf b a := by
    simp only [φ, chain, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      KP.succ0_sat_l Z.1, fn0_sat_l Z.1, rd_entry0_sat_l Z.1]; rfl
  obtain ⟨_, sum, _⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) θ ow
  obtain ⟨q, recursion, _⟩ := sum
  have qValue {i y} (hi : M.mem i ω) (iy : Rd_entry_d i y q) : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) y θ i :=
    recursion.recursionValue_of_pairMember hi iy
  have qFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) q ω δ :=
    ⟨recursion.1.2.1, recursion.1.2.2, fun i hi =>
      ((recursion.1.2.2 i).mp hi).imp fun y iy =>
        ⟨ZF.oa_finite_bound_l Z (kp_pair_l (ZF.modelsKP Z)) hw lim below hi (qValue hi iy), iy⟩⟩
  have total n (hn : M.mem n ω) : ∃ y, M.mem y δ ∧ φ.denote ρ n y := by
    obtain_dep ⟨s, next, hs⟩ := hw.1.2 n hn
    obtainₛ g, restrict := ⟪q ↾ s⟫ using (kp_pair_l (ZF.modelsKP Z))
    have read := restrict.isSetFunctionFromTo qFn (ow.transitive s hs)
    have fn := fn0_of_function_l (ZF.modelsKP Z) read
    have en : M.mem e s := (ow.mem hs).empty_mem_of_nonempty (ZF.modelsKP Z) ⟨n, next.predecessor_mem⟩ hz
    obtain_dep ⟨a, _, ea⟩ := fn.2.1 e en
    have eq := (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) hz).mp (qValue he ((restrict.2 e a).mp ea).2)
    subst a
    obtain_dep ⟨y, hy, ny⟩ := fn.2.1 n next.predecessor_mem
    refine ⟨y, hy, (sat n y).mpr ⟨s, hs, g, (space g).mpr ⟨s, hs, read⟩, next, fn, ea, ny, ?_⟩⟩
    intro i hi j hj a _ b _ links
    have oi := ow.mem (ow.transitive s hs i hi)
    have av := qValue (ow.transitive s hs i hi) ((restrict.2 i a).mp links.2.1).2
    have bv := qValue (ow.transitive s hs j hj) ((restrict.2 j b).mp links.2.2).2
    obtain_dep ⟨v, hv, step⟩ := (ZF.ordinalAddition_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) oi links.1).mp bv
    obtain_dep ⟨_, _, unique⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) θ oi
    have same := (unique v hv).trans (unique a av).symm
    exact same ▸ step
  have chainDelta : chain.IsDelta0 :=
    .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.conj (KP.succ0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
        (KP.succ0_delta_l ..)))))
  have bounded : Definitional.Project.Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.existsMem _ (.conj (KP.succ0_delta_l ..)
      (.conj (fn0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) chainDelta)))))
  obtain_dep ⟨f, hf, fn, read⟩ := sc_uniform_source_l Z hw source.transitive model source.theory φ bounded ρ
    (Fin.cases hD (Fin.cases hδ (Fin.cases hθ (Fin.cases (source.transitive ω source.omega_mem e he)
      (fun _ => source.omega_mem))))) source.omega_mem hδ total
  refine ⟨f, hf, fn, ?_⟩
  intro n y ny
  obtain_dep ⟨s, hs, g, _, next, fn', base, entry, step⟩ := (sat n y).mp (read n y ny)
  exact it_finite_add_read_l Z hw hs hz fn' base
    (fun i j hi hj a b ha hb next ia jb => step i hi j hj a ha b hb ⟨next, ia, jb⟩)
    n y next.predecessor_mem entry

/-- 由目标自身的 ω 有界性得到严格界。返回的同一有限加法图有一个低于 δ 的值域界。 -/
theoremₛ it_intermediary_omega_bound_l {ω δ θ P R c K : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K P R) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R)
    (hδ : M.mem δ P) (lim : M.IsLimitOrdinal δ) (below : M.mem θ δ)
    (regular : Sc_omega_bound_d ω P δ) :
    ∃ ℓ f b, M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) ℓ θ ω ∧ M.IsLimitOrdinal ℓ ∧ M.mem θ ℓ ∧ M.mem ℓ δ ∧
      M.mem f P ∧ M.mem b δ ∧ Fn0_d ω b f ∧
      ∀ n y, Rd_entry_d n y f → M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) y θ n := by
  obtain_dep ⟨f, hf, fn, add⟩ := it_intermediary_omega_sequence_l Z source model hδ lim below
  obtain_dep ⟨b, hb, bound⟩ := regular f hf fn
  have ow := source.omega.isOrdinal (ZF.modelsKP Z)
  have oθ := lim.1.mem below
  obtain_dep ⟨ℓ, sum, _⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) θ ow
  have limit := (ZF.ordinalAddition_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) oθ).limit_value
    (source.omega.isLimitOrdinal (ZF.modelsKP Z)) sum
  obtain_dep ⟨e, hz, he⟩ := source.omega.1.1
  have zero := (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) hz).mpr (show θ = θ from rfl)
  have θℓ := (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow sum).mpr (Or.inr ⟨e, he, zero⟩)
  have valueIn n y (hn : M.mem n ω) (vy : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) y θ n) : M.mem y b := by
    obtain_dep ⟨z, _, nz⟩ := fn.2.1 n hn
    obtain_dep ⟨_, _, unique⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) θ (ow.mem hn)
    have eq := (unique z (add n z nz)).trans (unique y vy).symm
    exact eq ▸ bound n z nz
  have small : M.MemberSubset ℓ b := fun x hx =>
    ((ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow sum).mp hx).elim
      (fun h => (lim.1.mem hb).transitive θ (valueIn e θ he zero) x h)
      (fun ⟨n, hn, vy⟩ => valueIn n x hn vy)
  exact ⟨ℓ, f, b, sum, limit, θℓ, ordinal_down_l (ZF.modelsKP Z) limit.1 lim.1 small hb, hf, hb,
    fn.retarget_l bound, add⟩

end YesMetaZFC.SetTheory.LargeCardinal
