import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.CommonMeasuredPrefix
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.StandardEmbedding

/-! # 从同一个正规测度窗口生产实际短阶段 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal Descriptive
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {ω B S u₀ : M.Domain}

/-- 短枚举是原图的实际限制。其所有值由同一个短项商的逆坍塌图覆盖。 -/
structure SharpSeedMeasuredStage_d (W : SharpSeedMeasuredWindow_m Z ω B S u₀)
    (δ C k E L : M.Domain) : Prop where
  stage : SharpSeedMeasuredPrefix_d Z W δ C k
  restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) E W.enumeration δ
  enumerates : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E δ L
  increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E δ
  represented : ∀ x, M.mem x L → ∃ a, Rd_entry_d a x k

private theorem measured_stage_range_l {C X β k D f R x : M.Domain}
    (chart : SharpSeedTermCollapse_d Z S C X β k D f R)
    {t : M.Domain} (ht : M.mem t D) (tx : Rd_entry_d t x f) : ∃ a, Rd_entry_d a x k := by
  obtain ⟨_, _, _, _, _, _, quotient, iso, read⟩ := chart.collapse
  obtain ⟨p, _, tp⟩ := quotient.classes.function.2.1 t ht
  obtain ⟨a, _, pa⟩ := iso.function.2.1 p (quotient.classes.function.bound_l tp).2
  exact ⟨a, (read a x).mpr ⟨p, pa, quotient.commute t p x tp tx⟩⟩

/-- 全词域与每个短词域由同一个枚举和正规测度构造。坍塌器消费相应的实际取值图。 -/
theorem sharp_seed_measured_window_data_l {κ U H e c X R : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tr : M.TransitiveSet X) (point : M.mem u₀ X) (base : M.MemberSubset B X)
    (ordinals : M.MemberSubset κ X) (measure : Nm_measure_d κ U) (large : M.mem H U)
    (ready : Ep_ready_d (kp_pair_l (ZF.modelsKP Z)) ω κ c X B u₀ H) (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e κ)
    (collapse : ∀ {L V A T P D f}, M.MemberSubset L H →
      (∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L) → Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T P D f →
      ∃ C k, SharpSeedTermCollapse_d Z S C X κ k D f R) :
    ∃ W : SharpSeedMeasuredWindow_m Z ω B S u₀, W.height = κ ∧ W.measureSet = U ∧ W.enumeration = e ∧
      W.target = X ∧ W.code = c ∧ W.indiscernibles = H ∧
      ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
        ∃ C k E L, SharpSeedMeasuredStage_d Z W δ C k E L := by
  obtainₛ V, union := ⟪B ∪ H⟫
  have into : M.MemberSubset V X := fun x hx => ((union x).mp hx).elim (base x)
    (fun h => ordinals x (measure.ultra.1.1 H large x h))
  obtain_dep ⟨A, T, P, D, f, terms⟩ := et_flat_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw c point into
  obtain ⟨C, k, chart⟩ := collapse (fun _ hx => hx) union terms
  let W : SharpSeedMeasuredWindow_m Z ω B S u₀ :=
    ⟨X, κ, c, R, U, H, e, V, A, T, P, D, f, C, k, lim, source, measure, large,
      ready, terms, union, en, inc, chart⟩
  refine ⟨W, rfl, rfl, rfl, rfl, rfl, rfl, fun δ od below => ?_⟩
  obtain ⟨L, V₀, P₀, D₀, f₀, E, init, restrict, en₀, inc₀, union₀, short, _⟩ :=
    terms.prefix_l Z hw od.1 (lim.1.transitive δ below) union en.1.1 inc
  have sub : M.MemberSubset L H := fun x hx => ((init x).mp hx).elim
    fun i hi => en.1.1.output_mem_of_pairMember hi.2
  obtain ⟨C₀, k₀, chart₀⟩ := collapse sub union₀ short
  have represented x (hx : M.mem x L) : ∃ a, Rd_entry_d a x k₀ := by
    obtain ⟨t, tx⟩ := short.seed_l Z hw source tr ((union₀ x).mpr (Or.inr hx))
    exact measured_stage_range_l Z chart₀ (short.graph.input_mem_of_pairMember tx) tx
  exact ⟨C₀, k₀, E, L,
    ⟨⟨od, below, L, V₀, A, T, P₀, D₀, f₀, init, union₀, short, chart₀⟩, restrict, en₀, inc₀, represented⟩⟩

/-- 同一正规测度和实际枚举给出全词域及每个极限短阶段。 -/
theorem sharp_seed_measured_window_l {κ U H e c X R : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tr : M.TransitiveSet X) (point : M.mem u₀ X) (base : M.MemberSubset B X)
    (ordinals : M.MemberSubset κ X) (measure : Nm_measure_d κ U) (large : M.mem H U)
    (ready : Ep_ready_d (kp_pair_l (ZF.modelsKP Z)) ω κ c X B u₀ H) (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e κ)
    (collapse : ∀ {L V A T P D f}, M.MemberSubset L H →
      (∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L) → Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T P D f →
      ∃ C k, SharpSeedTermCollapse_d Z S C X κ k D f R) :
    ∃ W : SharpSeedMeasuredWindow_m Z ω B S u₀, W.height = κ ∧ W.measureSet = U ∧ W.enumeration = e ∧
      ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ →
        ∃ C k E L, SharpSeedMeasuredStage_d Z W δ C k E L := by
  obtain ⟨W, hκ, hU, he, _, _, _, stages⟩ :=
    sharp_seed_measured_window_data_l Z hw lim source tr point base ordinals measure large ready en inc collapse
  exact ⟨W, hκ, hU, he, stages⟩

namespace SharpSeedMeasuredStage_d
variable {W : SharpSeedMeasuredWindow_m Z ω B S u₀} {δ C k E L : M.Domain}

/-- 原枚举在共同指标上取相同值时，实际短枚举逐边延伸。 -/
theorem enumeration_extends_l (a : SharpSeedMeasuredStage_d Z W δ C k E L)
    {W' : SharpSeedMeasuredWindow_m Z ω B S u₀}
    {γ C' k' F N : M.Domain} (b : SharpSeedMeasuredStage_d Z W' γ C' k' F N)
    (sub : M.MemberSubset δ γ)
    (agree : ∀ i x y, Rd_entry_d i x W.enumeration → Rd_entry_d i y W'.enumeration → x = y) :
    ∀ i x, Rd_entry_d i x E → Rd_entry_d i x F := by
  intro i x ix
  obtain ⟨hi, edge⟩ := (a.restrict.2 i x).mp ix
  obtain ⟨y, _, iy⟩ := b.enumerates.1.1.2.2 i (sub i hi)
  have eq := agree i x y edge ((b.restrict.2 i y).mp iy).2
  exact eq.symm ▸ iy

private theorem member_graph_l {C X β k : M.Domain} (d : SharpSeedLayerMap_d Z S C X β k)
    {a b x y : M.Domain} (ax : Rd_entry_d a x k) (by₀ : Rd_entry_d b y k) :
    M.mem a b ↔ M.mem x y := by
  let a₀ : (rt_model_l C d.source_nonempty).Domain := ⟨a, d.graph.input_mem_of_pairMember ax⟩
  let b₀ : (rt_model_l C d.source_nonempty).Domain := ⟨b, d.graph.input_mem_of_pairMember by₀⟩
  let x₀ : (rt_model_l X d.target_nonempty).Domain := ⟨x, d.graph.output_mem_of_pairMember ax⟩
  let y₀ : (rt_model_l X d.target_nonempty).Domain := ⟨y, d.graph.output_mem_of_pairMember by₀⟩
  let ρ : Env (rt_model_l C d.source_nonempty) 2 := ⟨Fin.cases a₀ (fun _ => b₀), fun _ => a₀⟩
  let τ : Env (rt_model_l X d.target_nonempty) 2 := ⟨Fin.cases x₀ (fun _ => y₀), fun _ => x₀⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((d.elementary φ ⟨rfl, rfl⟩ ρ τ (Fin.cases ax (fun _ => by₀))).trans
      (Formula.satisfies_mem_iff τ .newest (.bound 1)))

/-- 把短枚举沿同一逆坍塌图拉回。拉回图严格递增，故源层含有所有短指标。 -/
theorem source_covers_length_l (a : SharpSeedMeasuredStage_d Z W δ C k E L) :
    M.MemberSubset δ C := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, chart⟩ := a.stage.realization
  let d := chart.layer
  obtain ⟨Y, range⟩ := ZF.exists_range_of_setFunction Z (kp_pair_l (ZF.modelsKP Z)) d.graph.1 d.graph.2.1
  have kf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) k C Y :=
    ⟨d.graph.1, d.graph.2.1, fun x hx =>
      (d.graph.2.2 x hx).imp fun y hy => ⟨(range y).mpr ⟨x, hy.2⟩, hy.2⟩⟩
  have kb : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C Y := ⟨⟨kf, chart.injection.2⟩,
    fun y hy => ((range y).mp hy).imp fun x xy => ⟨kf.input_mem_of_pairMember xy, xy⟩⟩
  obtain ⟨h, inv, read⟩ := ZF.exists_inverseBijectionWithPairs Z (kp_pair_l (ZF.modelsKP Z)) kb
  have eY := a.enumerates.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (fun x hx => (range x).mpr (a.represented x hx))
  obtain ⟨j, jf, js⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) eY inv.1.1
  have grows s t x y (st : M.mem s t) (sx : Rd_entry_d s x j) (ty : Rd_entry_d t y j) : M.mem x y := by
    obtain ⟨hs, b, sb, bx⟩ := (js s x).mp sx
    obtain ⟨ht, c, tc, cy⟩ := (js t y).mp ty
    exact (member_graph_l Z d ((read b x).mp bx) ((read c y).mp cy)).mpr
      (a.increasing.2 s hs t ht st b c sb tc)
  intro i hi
  obtain ⟨x, hx, ix⟩ := jf.2.2 i hi
  obtain ⟨_, b, ib, bx⟩ := (js i x).mp ix
  have ob := a.increasing.1.2 i hi b ib
  have ox := (er_ordinal_l Z d.source_transitive d.target_transitive d.graph d.elementary
    ((read b x).mp bx)).mpr ob
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (a.stage.limit.1.mem hi) ox with eq | lt | gt
  · exact eq.symm ▸ hx
  · exact d.source_transitive x hx i lt
  · exact (nm_no_drop_l (kp_pair_l (ZF.modelsKP Z)) Z a.stage.limit.1 jf grows i x ix gt).elim

/-- 一个短生成元以下若缺少实际逆图的值，则短阶段移动某个序数。 -/
theorem moves_of_gap_l (a : SharpSeedMeasuredStage_d Z W δ C k E L)
    {i b y : M.Domain} (ib : Rd_entry_d i b E) (yb : M.mem y b)
    (gap : ¬ ∃ x, Rd_entry_d x y k) :
    ∃ x z, M.IsOrdinal x ∧ Rd_entry_d x z k ∧ z ≠ x := by
  let d := a.stage.layer_l Z
  have ob := a.increasing.1.2 i (a.enumerates.1.1.input_mem_of_pairMember ib) b ib
  obtain ⟨x, xb⟩ := a.represented b (a.enumerates.1.1.output_mem_of_pairMember ib)
  have ox := (er_ordinal_l Z d.source_transitive d.target_transitive d.graph d.elementary xb).mpr ob
  rcases Classical.em (b = x) with eq | moved
  · have bC : M.mem b C := eq.symm ▸ d.graph.input_mem_of_pairMember xb
    obtain ⟨z, _, yz⟩ := d.graph.2.2 y (d.source_transitive b bC y yb)
    exact ⟨y, z, ob.mem yb, yz, fun zy => gap ⟨y, zy ▸ yz⟩⟩
  · exact ⟨x, b, ox, xb, moved⟩

end SharpSeedMeasuredStage_d

/-- 同一评价窗口的实际恒等图是短阶段比较所需的内部初等图。 -/
theorem SharpSeedMeasuredWindow_m.self_extension_l (W : SharpSeedMeasuredWindow_m Z ω B S u₀)
    (hw : M.IsOmega ω) (δ : M.Domain) : SharpSeedMeasuredExtension_d Z W W δ := by
  obtain ⟨F, map, read⟩ := smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (c := W.code) (X := W.target) hw
  exact ⟨⟨F, map, fun a b ab => ((read a b).mp ab).2⟩, fun _ _ _ edge => edge⟩

/-- 给同一测度窗口的短阶段应用共同前缀比较。 -/
theorem sharp_seed_one_measured_window_compatible_l {ι : Type v}
    (W : SharpSeedMeasuredWindow_m Z ω B S u₀) (hw : M.IsOmega ω)
    (δ C g E L : ι → M.Domain) (stage : ∀ i, SharpSeedMeasuredStage_d Z W (δ i) (C i) (g i) (E i) (L i)) :
    ∀ i j a x y, Rd_entry_d a x (g i) → Rd_entry_d a y (g j) → x = y :=
  sharp_seed_common_measured_prefix_compatible_l Z (fun _ => W) δ C g hw
    (fun i => (stage i).stage) (fun i _ _ => W.self_extension_l Z hw (δ i))

/-- 评价层包含于由同一传递种子生成的整个相对类。 -/
noncomputable def SharpSeedMeasuredWindow_m.toClass_m (W : SharpSeedMeasuredWindow_m Z ω B S u₀)
    (x : (rt_model_l W.target W.fullChart.layer.target_nonempty).Domain) :
    (la_model_l S (ZF.models_kpi_l Z)).Domain :=
  ⟨x.val, W.height, W.target, ⟨W.limit.1, W.fullChart.layer.level⟩, x.property⟩

/-- 各窗口在同一相对类中的原值包含初等时，用恒等图和短枚举延伸构造窗口比较。 -/
theorem sharp_seed_measured_extension_of_class_l {W W' : SharpSeedMeasuredWindow_m Z ω B S u₀}
    {δ C k E L γ C' k' F' N : M.Domain} (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (subHeight : M.MemberSubset W.height W'.height)
    (left : Pe_d (W.toClass_m Z)) (right : Pe_d (W'.toClass_m Z))
    (a : SharpSeedMeasuredStage_d Z W δ C k E L) (b : SharpSeedMeasuredStage_d Z W' γ C' k' F' N)
    (extend : ∀ i x, Rd_entry_d i x E → Rd_entry_d i x F') :
    SharpSeedMeasuredExtension_d Z W W' δ := by
  have sub := ja_mono_l S (ZF.models_kpi_l Z) subHeight W.fullChart.layer.level W'.fullChart.layer.level
  obtain ⟨F, identity, read⟩ := smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (c := W.code) (X := W.target) hw
  have inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F W.target W'.target :=
    ⟨identity.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub, identity.1.2⟩
  have diagonal (x y) (xy : Rd_entry_d x y F) : x = y :=
    ((read x y).mp xy).2
  let A := rt_model_l W.target W.fullChart.layer.target_nonempty
  let A' := rt_model_l W'.target W'.fullChart.layer.target_nonempty
  let J := la_model_l S (ZF.models_kpi_l Z)
  have elementary {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env A n) (τ : Env A' n)
      (pair : ∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val F) :
      Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
    let ρJ : Env J n := image_env_l (M := A) (N := J) (W.toClass_m Z) ρ
    let τJ : Env J n := image_env_l (M := A') (N := J) (W'.toClass_m Z) τ
    have same : ρJ.bound = τJ.bound :=
      funext fun i => Subtype.ext (diagonal _ _ (pair i))
    exact (left φ closed ρ).trans
      ((Formula.closed_env_l φ closed (ρ := ρJ) (η := τJ) same).trans (right φ closed τ).symm)
  refine ⟨⟨F, smap_of_standard_elementary_l Z hw standard W.source W'.source
    W.fullChart.layer.target_transitive W'.fullChart.layer.target_transitive inj elementary, diagonal⟩, ?_⟩
  intro i x hi ix
  exact ((b.restrict.2 i x).mp (extend i x ((a.restrict.2 i x).mpr ⟨hi, ix⟩))).2

variable {ι : Type v} (window : ι → SharpSeedMeasuredWindow_m Z ω B S u₀)
  (δ C g E L : ι → M.Domain)

/-- 阶段族的两项实际条件可分别从单阶段资料读出。 -/
private theorem sharp_seed_measured_stage_family_l (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (stage : ∀ i, SharpSeedMeasuredStage_d Z (window i) (δ i) (C i) (g i) (E i) (L i))
    (heightMono : ∀ i j, M.MemberSubset (δ i) (δ j) → M.MemberSubset (window i).height (window j).height)
    (reflects : ∀ i, Pe_d ((window i).toClass_m Z))
    (names : M.Domain → M.Domain)
    (read : ∀ i a x, Rd_entry_d a x (window i).enumeration → x = names a)
    (unbounded : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (δ i)) :
    (∀ i j, M.MemberSubset (δ i) (δ j) →
      SharpSeedMeasuredExtension_d Z (window i) (window j) (δ i)) ∧
    ∀ a, M.IsOrdinal a → ∃ i, M.mem a (C i) := by
  refine ⟨?_, ?_⟩
  · intro i j sub
    have extend := (stage i).enumeration_extends_l Z (stage j) sub
      (fun a x y ax ay => (read i a x ax).trans (read j a y ay).symm)
    exact sharp_seed_measured_extension_of_class_l Z hw standard (heightMono i j sub)
      (reflects i) (reflects j) (stage i) (stage j) extend
  · intro a oa
    obtain ⟨i, ai⟩ := unbounded a oa
    exact ⟨i, (stage i).source_covers_length_l Z a ai⟩

/-- 当短指标在背景的所有序数上共尾时，用各阶段原图在整个 L(X) 上读回移位。 -/
theorem sharp_lx_class_shift_of_measured_stages_l
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ts : M.TransitiveSet S)
    (stage : ∀ i, SharpSeedMeasuredStage_d Z (window i) (δ i) (C i) (g i) (E i) (L i))
    (heightMono : ∀ i j, M.MemberSubset (δ i) (δ j) → M.MemberSubset (window i).height (window j).height)
    (reflects : ∀ i, Pe_d ((window i).toClass_m Z))
    (names : M.Domain → M.Domain)
    (read : ∀ i a x, Rd_entry_d a x (window i).enumeration → x = names a)
    (unbounded : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (δ i))
    (gap : ∃ i s b y, Rd_entry_d s b (E i) ∧ M.mem y b ∧ ¬ ∃ a, Rd_entry_d a y (g i)) :
    let X := la_model_l S (ZF.models_kpi_l Z)
    ∃ j : X.Domain → X.Domain, Pe_d j ∧
      (∀ x y : X.Domain, j x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      (∀ x : X.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  obtain ⟨extension, cofinal⟩ := sharp_seed_measured_stage_family_l Z window δ C g E L hw standard
    stage heightMono reflects names read unbounded
  obtain ⟨i, s, b, y, sb, yb, missing⟩ := gap
  obtain ⟨a, v, oa, av, different⟩ := (stage i).moves_of_gap_l Z sb yb missing
  exact sharp_lx_class_shift_of_common_measured_prefix_l Z window δ C g hw ts
    (fun i => (stage i).stage) extension cofinal ⟨i, a, v, oa, av, different⟩

/-- 对规范的原实数种子，保留整个种子、全部成员和原实数的固定性。 -/
theorem sharp_lr_class_shift_of_measured_stages_l
    (seed : Lr_seed_d Z ω B S) (standard : Omega_std_d ω)
    (stage : ∀ i, SharpSeedMeasuredStage_d Z (window i) (δ i) (C i) (g i) (E i) (L i))
    (heightMono : ∀ i j, M.MemberSubset (δ i) (δ j) → M.MemberSubset (window i).height (window j).height)
    (reflects : ∀ i, Pe_d ((window i).toClass_m Z))
    (names : M.Domain → M.Domain)
    (read : ∀ i a x, Rd_entry_d a x (window i).enumeration → x = names a)
    (unbounded : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (δ i))
    (gap : ∃ i s b y, Rd_entry_d s b (E i) ∧ M.mem y b ∧ ¬ ∃ a, Rd_entry_d a y (g i)) :
    let R := lr_model_l Z
    ∃ j : R.Domain → R.Domain, Pe_d j ∧
      (∀ x y : R.Domain, j x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      (∀ x : R.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      (∀ x : R.Domain, M.mem x.val B → j x = x) ∧
      ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  obtain ⟨extension, cofinal⟩ := sharp_seed_measured_stage_family_l Z window δ C g E L seed.1.1 standard
    stage heightMono reflects names read unbounded
  obtain ⟨i, s, b, y, sb, yb, missing⟩ := gap
  obtain ⟨a, v, oa, av, different⟩ := (stage i).moves_of_gap_l Z sb yb missing
  exact sharp_lr_class_shift_of_common_measured_prefix_l Z window δ C g seed
    (fun i => (stage i).stage) extension cofinal ⟨i, a, v, oa, av, different⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
