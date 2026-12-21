import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.SuccessorCutpoint
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 原切点以下的有限支撑求值

用同一 Jensen 源和同一原移位证明：源内函数在较小序数的全部有限列上，
落在临界点以下的值有共同的严格界。在源层统一选取这些界，原切点的
一元函数闭性便约束任意内部有限支撑的实际求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Momega_seed_bound_d / momega_seed_bound_m (n κ D f i b) in M using ext :=
  ⟪∀ a ∈ D, Fn0_d(n, i, a) → ∀ y ∈ κ, rd_entry0_sat_l(a, y, f) → y ∈ b⟫

private theorem momega_seed_bound_delta_l {d} (n κ D f i b : Term d) :
    (momega_seed_bound_m n κ D f i b).IsDelta0 :=
  .forallMem _ (.imp (fn0_delta_l ..)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))))

variable (Z : M.Models ZF)

/-- 所有坐标都低于同一个固定序数时，原移位固定该实际有限列。 -/
private theoremₛ momega_seed_tuple_fixed_l
    {ω κ k K X R P Y Q j n i a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (hn : M.mem n ω) (hi : M.mem i κ) (ha : Fn0_d n i a) :
    Rd_entry_d a a j := by
  have tx := source.transitive
  have nκ := crit.ordinal.transitive ω (ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty crit) n hn
  have aK := (source.finite_l (ZF.modelsKP Z) a).mpr
    ⟨n, hn, fn0_function_l (ZF.modelsKP Z) (ha.mono_target_l (crit.ordinal.transitive i hi))⟩
  have shift : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1
  obtain_dep ⟨a', _, aa⟩ := shift.2.2 a (tx K source.finite.mem_l a aK)
  have fa' := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty (crit.fixed n nκ) (crit.fixed i hi) aa).mp ha
  have same : a = a' := ha.ext_l Z.1 fa' (fun t ht => by
    obtain_dep ⟨x, hx, tx'⟩ := ha.2.1 t ht
    have tt := crit.fixed t (crit.ordinal.transitive n nκ t ht)
    have xx := crit.fixed x (crit.ordinal.transitive i hi x hx)
    exact ⟨x, tx', (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty tt xx aa).mp tx'⟩)
  exact same.symm ▸ aa

private theoremₛ momega_seed_bound_exists_l
    {ω κ k K X R P Y Q j n D D' f f' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (κk : M.mem κ k) (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (dd : Rd_entry_d D D' j) (ff : Rd_entry_d f f' j) (fn : Fn0_d D X f) :
    ∀ i, M.mem i κ → ∃ b, M.mem b κ ∧ Momega_seed_bound_d n κ D f i b := by
  have tx := source.transitive
  have nκ := crit.ordinal.transitive ω (ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty crit) n hn
  have shift : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1
  obtain_dep ⟨_, C, cX, fC⟩ := source.function_l Z (shift.input_mem_of_pairMember ff) fn
  obtain_dep ⟨C', _, cc⟩ := shift.2.2 C cX
  have fC' := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty dd cc ff).mp fC
  intro i hi
  apply Classical.byContradiction
  intro unbounded
  let φ : Formula 1 5 := Formula.forallMem (.bound 1)
    (.neg (momega_seed_bound_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest))
  let env (δ H g : M.Domain) : Env M 5 :=
    ⟨Fin.cases n (Fin.cases δ (Fin.cases H (Fin.cases g (fun _ => i)))), fun _ => n⟩
  have read δ H g : Formula.satisfies (env δ H g) φ ↔
      ∀ b, M.mem b δ → ¬ Momega_seed_bound_d n δ H g i b := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
      momega_seed_bound_sat_l Z.1] <;> rfl
  have closed : φ.FreeClosed := (Formula.forallMem_freeClosed ..).mpr ⟨rfl,
    momega_seed_bound_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩
  have transfer := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty φ closed
    (.forallMem _ (.neg (momega_seed_bound_delta_l ..))) (env κ D f) (env k D' f')
    (Fin.cases (crit.fixed n nκ) (Fin.cases crit.image (Fin.cases dd (Fin.cases ff (fun _ => crit.fixed i hi)))))
  have bad := (read k D' f').mp (transfer.mp ((read κ D f).mpr
    (fun b hb bound => unbounded ⟨b, hb, bound⟩))) κ κk
  apply bad
  intro a _ ha y yk ay
  have aD := (space a).mpr (ha.mono_target_l (crit.ordinal.transitive i hi))
  have aa := momega_seed_tuple_fixed_l Z source ty emb crit hn hi ha
  obtain_dep ⟨x, hx, ax⟩ := fn.2.1 a aD
  obtain_dep ⟨x', _, xx⟩ := shift.2.2 x hx
  have ax' := (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty aa xx ff).mp ax
  have eq := (fn0_function_l (ZF.modelsKP Z) fC').1.2 a x' y ax' ay
  have mem := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty (n := 2) (.mem (.bound 0) (.bound 1))
    (by simp [Definitional.Formula.FreeClosed]) (.mem ..)
    ⟨Fin.cases x (fun _ => κ), fun _ => x⟩ ⟨Fin.cases x' (fun _ => k), fun _ => x'⟩
    (Fin.cases xx (fun _ => crit.image))
  simp only [Formula.satisfies_mem_iff] at mem
  have xκ := mem.mpr (eq.symm ▸ yk)
  have fix := shift.1.2 x x x' (crit.fixed x xκ) xx
  exact eq ▸ fix ▸ xκ

/-- 非零极限界内的实际内部有限列落在同一个严格前缀内。 -/
private theoremₛ momega_seed_prefix_l
    (Z : M.Models ZF)
    {ω n ξ a : M.Domain} (hw : M.IsOmega ω) (hn : M.mem n ω) (lim : M.IsLimitOrdinal ξ)
    (ha : Fn0_d n ξ a) :
    ∃ i, M.mem i ξ ∧ Fn0_d n i a := by
  have aFunction := fn0_function_l (ZF.modelsKP Z) ha
  obtain_dep ⟨A, ran⟩ := ZF.exists_range_of_setFunction Z (kp_pair_l (ZF.modelsKP Z)) aFunction.1 aFunction.2.1
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) a n A := fun x hx => by
    obtain_dep ⟨i, edge⟩ := (ran x).mp hx
    exact ⟨i, (ha.bound_l edge).1, edge⟩
  have rangeFn : Fn0_d n A a := ha.retarget_l (fun i x edge => (ran x).mpr ⟨i, edge⟩)
  have finiteN : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω n := ⟨n, hn, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h)⟩
  have finite := ZF.finite_image_l (kp_pair_l (ZF.modelsKP Z)) Z hw finiteN (fn0_function_l (ZF.modelsKP Z) rangeFn) onto
  have sub : M.MemberSubset A ξ := fun x hx => by
    obtain_dep ⟨i, edge⟩ := (ran x).mp hx
    exact (ha.bound_l edge).2
  have union : M.IsUnionOf ξ ξ := fun x =>
    ⟨lim.2.2 x, fun ⟨i, hi, xi⟩ => lim.1.transitive i hi x xi⟩
  obtain_dep ⟨i, hi, bound⟩ := ZF.finite_union_bound_l (kp_pair_l (ZF.modelsKP Z)) Z hw lim.1 union lim.2.1 finite sub
  exact ⟨i, hi, ha.retarget_l (fun t x tx => bound x ((ran x).mpr ⟨t, tx⟩))⟩

/-- 原一元函数切点对落在临界点像以下的全部有限支撑种子求值闭合。 -/
theoremₛ sharp4MOmega_cut_seed_value_l
    {ω A α X P Y Q j κ k ξ K R n a D f y : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (cut : Je_cutpoint_d X κ k j ξ) (κξ : M.mem κ ξ) (lim : M.IsLimitOrdinal ξ)
    (hn : M.mem n ω) (ha : Fn0_d n ξ a) (space : Ep_space_d κ n D)
    (fX : M.mem f X) (fn : Fn0_d D X f) (eval : Ee_value_d j a f y) (yk : M.mem y k) :
    M.mem y ξ := by
  have tx := source.transitive
  have nκ := crit.ordinal.transitive ω (ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty crit) n hn
  have shift : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1
  have DX := source.space_mem_l Z hn space
  obtain_dep ⟨D', _, dd⟩ := shift.2.2 D DX
  obtain_dep ⟨f', ff, ay⟩ := eval
  have all := momega_seed_bound_exists_l Z source ty emb crit
    (crit.ordinal_image.transitive ξ cut.1 κ κξ) hn space dd ff fn
  let ψ : Delta0BinarySchema 4 := {
    code := closedₛ momega_seed_bound_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest (.bound 1)
    delta0 := deltaₛ momega_seed_bound_delta_l .. }
  let ρ : Env M 4 := ⟨Fin.cases n (Fin.cases κ (Fin.cases D (fun _ => f))), fun _ => n⟩
  have sat b i : ψ.toBinarySchema.denote ρ b i ↔ Momega_seed_bound_d n κ D f i b := by
    simp only [ψ, schema_read, momega_seed_bound_sat_l Z.1] <;> rfl
  obtain_dep ⟨g, gX, fng, bounds⟩ := ja_uniform_l Z oa level crit.source crit.source ψ ρ
    (Fin.cases (tx κ crit.source n nκ) (Fin.cases crit.source (Fin.cases DX (fun _ => fX))))
    (fun i hi => (all i hi).imp fun b hb => ⟨hb.1, (sat b i).mpr hb.2⟩)
  obtain_dep ⟨g', _, gg⟩ := shift.2.2 g gX
  let φ : Formula 1 5 := Formula.forallMem (.bound 1) (Formula.forallMem (.bound 2)
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 6))
      (momega_seed_bound_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)))
  let env (δ H u v : M.Domain) : Env M 5 :=
    ⟨Fin.cases n (Fin.cases δ (Fin.cases H (Fin.cases u (fun _ => v)))), fun _ => n⟩
  have read δ H u v : Formula.satisfies (env δ H u v) φ ↔
      ∀ i, M.mem i δ → ∀ b, M.mem b δ → Rd_entry_d i b v → Momega_seed_bound_d n δ H u i b := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1, momega_seed_bound_sat_l Z.1] <;> rfl
  have closed : φ.FreeClosed := (Formula.forallMem_freeClosed ..).mpr ⟨rfl,
    (Formula.forallMem_freeClosed ..).mpr ⟨rfl, ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      momega_seed_bound_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩⟩⟩
  have transfer := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty φ closed
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (momega_seed_bound_delta_l ..))))
    (env κ D f g) (env k D' f' g')
    (Fin.cases (crit.fixed n nκ) (Fin.cases crit.image (Fin.cases dd (Fin.cases ff (fun _ => gg)))))
  have target := (read k D' f' g').mp (transfer.mp ((read κ D f g).mpr
    (fun i _ b _ edge => (sat b i).mp (bounds i b edge))))
  obtain_dep ⟨i, hi, prefixFit⟩ := momega_seed_prefix_l Z source.omega hn lim ha
  have ik := crit.ordinal_image.transitive ξ cut.1 i hi
  have moved := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty crit.image crit.image gg).mp fng
  obtain_dep ⟨b, bk, ib⟩ := moved.2.1 i ik
  have bξ := cut.2 g gX fng g' gg i hi b ib
  obtain_dep ⟨_, C, cX, fC⟩ := source.function_l Z fX fn
  obtain_dep ⟨C', _, cc⟩ := shift.2.2 C cX
  have fC' := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb tx ty dd cc ff).mp fC
  have aD' := (fC'.bound_l ay).1
  have yb := target i ik b bk ib a aD' prefixFit y yk ay
  exact lim.1.transitive b bξ y yb

end YesMetaZFC.SetTheory.InnerModel

