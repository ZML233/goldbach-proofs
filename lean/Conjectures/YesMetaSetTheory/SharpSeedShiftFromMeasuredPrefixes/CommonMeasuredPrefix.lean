import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.MeasuredQuotientGraphs
import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.CofinalOrdinalGraphs
import YesMetaZFC.Model.SetTheory.Reflection.WeakSkolemTransport

/-! # 从实际共同测度前缀读出逆坍塌图的相容性 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 供各前缀比较的一份实际全项图和坍塌图。 -/
structure SharpSeedMeasuredWindow_m (ω B S u₀ : M.Domain) where
  target : M.Domain
  height : M.Domain
  code : M.Domain
  relation : M.Domain
  measureSet : M.Domain
  indiscernibles : M.Domain
  enumeration : M.Domain
  seeds : M.Domain
  formulas : M.Domain
  labels : M.Domain
  parameters : M.Domain
  terms : M.Domain
  values : M.Domain
  collapse : M.Domain
  inverse : M.Domain
  limit : M.IsLimitOrdinal height
  source : Smem_d (kp_pair_l (ZF.modelsKP Z)) code target relation
  measure : Nm_measure_d height measureSet
  large : M.mem indiscernibles measureSet
  ready : Ep_ready_d (kp_pair_l (ZF.modelsKP Z)) ω height code target B u₀ indiscernibles
  fullTerms : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω code target u₀ seeds formulas labels parameters terms values
  seedUnion : ∀ x, M.mem x seeds ↔ M.mem x B ∨ M.mem x indiscernibles
  enumerates : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) enumeration height indiscernibles
  increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) enumeration height
  fullChart : SharpSeedTermCollapse_d Z S collapse target height inverse terms values relation

variable {ω B S u₀ : M.Domain}

/-- 一个指定极限长度的实际短项图。词域与商可独立重建。 -/
structure SharpSeedMeasuredPrefix_d (window : SharpSeedMeasuredWindow_m Z ω B S u₀)
    (δ C k : M.Domain) : Prop where
  limit : M.IsLimitOrdinal δ
  below : M.mem δ window.height
  realization : ∃ L V A T P D f,
    Bp_initial_d (kp_pair_l (ZF.modelsKP Z)) window.enumeration δ L ∧
    (∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L) ∧
    Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω window.code window.target u₀ V A T P D f ∧
    SharpSeedTermCollapse_d Z S C window.target window.height k D f window.relation

/-- 取值域的实际初等包含与指定长度上枚举的逐项延拓。 -/
structure SharpSeedMeasuredExtension_d (W W' : SharpSeedMeasuredWindow_m Z ω B S u₀)
    (δ : M.Domain) : Prop where
  inclusion : ∃ F, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω W.code W'.code W.target W'.target F ∧
    ∀ a b, Rd_entry_d a b F → a = b
  enumeration : ∀ i x, M.mem i δ → Rd_entry_d i x W.enumeration → Rd_entry_d i x W'.enumeration

private theorem measured_prefix_inclusion_entry_l {X Y F x : M.Domain}
    (map : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F X Y)
    (diagonal : ∀ a b, Rd_entry_d a b F → a = b)
    (hx : M.mem x X) : Rd_entry_d x x F := by
  obtain ⟨y, _, xy⟩ := map.1.2.2 x hx
  have eq : x = y := diagonal x y xy
  exact eq.symm ▸ xy

private theorem measured_prefix_flat_retarget_l
    {c d X Y R R' F V A T P D f : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y R')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y F)
    (diagonal : ∀ a b, Rd_entry_d a b F → a = b)
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T P D f) :
    Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u₀ V A T P D f := by
  have fixed {x} (hx : M.mem x X) : Rd_entry_d x x F :=
    measured_prefix_inclusion_entry_l Z map.1 diagonal hx
  have sub : M.MemberSubset X Y := fun x hx => map.1.1.output_mem_of_pairMember (fixed hx)
  have transport {t x} (tx : Rd_entry_d t x f) : Wsk_choice_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u₀ t x := by
    obtain ⟨l, hl, s, hs, pair⟩ := (terms.domain t).mp (terms.graph.input_mem_of_pairMember tx)
    obtain ⟨a, ha, i, hi, label⟩ := (terms.labels l).mp hl
    obtain ⟨n, hn, fs⟩ := (terms.params s).mp hs
    obtain ⟨m, G, r, formula⟩ := (terms.codes a).mp ha
    have fsX := fs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) terms.subset
    have fsY := fsX.mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub
    have args : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) n F s s := by
      intro j _ x y jx xy
      exact diagonal x y xy ▸ jx
    have value := (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP Z)) label pair).mp ((terms.values t x).mp tx).2
    exact (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP Z)) label pair).mpr
      ((map.wsk_value_l (kp_pair_l (ZF.modelsKP Z)) Z hw source.1 target.1 formula hi hn fsX fsY args (fixed terms.point)
        (fixed (terms.graph.output_mem_of_pairMember tx))).mp value)
  refine ⟨sub u₀ terms.point, fun x hx => sub x (terms.subset x hx), terms.codes, terms.labels,
    terms.params, terms.domain, terms.graph.mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub, ?_⟩
  intro t x
  constructor
  · intro tx
    exact ⟨terms.graph.input_mem_of_pairMember tx, transport tx⟩
  · rintro ⟨ht, choice⟩
    obtain ⟨y, _, ty⟩ := terms.graph.2.2 t ht
    exact wsk_choice_unique_l (kp_pair_l (ZF.modelsKP Z)) (transport ty) choice ▸ ty

private theorem measured_prefix_collapse_retarget_l
    {c d X Y R R' F C β γ k D f C' l : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y R')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y F)
    (diagonal : ∀ a b, Rd_entry_d a b F → a = b)
    (short : SharpSeedTermCollapse_d Z S C X β k D f R)
    (long : SharpSeedLayerMap_d Z S C' Y γ l) :
    SharpSeedTermCollapse_d Z S C Y γ k D f R' := by
  have fixed {x} (hx : M.mem x X) : Rd_entry_d x x F :=
    measured_prefix_inclusion_entry_l Z map.1 diagonal hx
  have sub : M.MemberSubset X Y := fun x hx => map.1.1.output_mem_of_pairMember (fixed hx)
  let old := short.layer
  let A := rt_model_l C old.source_nonempty
  let X₀ := rt_model_l X old.target_nonempty
  let Y₀ := rt_model_l Y long.target_nonempty
  have graph := old.graph.mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub
  have elem {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env A n) (τ : Env Y₀ n)
      (pairs : ∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) :
      Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
    let η : Env X₀ n := ⟨fun i => ⟨(τ.bound i).val, old.graph.output_mem_of_pairMember (pairs i)⟩,
      fun _ => ⟨S, old.graph.output_mem_of_pairMember old.seed⟩⟩
    let η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1) n := ⟨η.bound, η.free⟩
    let τ' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R') target.1.2.1) n := ⟨τ.bound, τ.free⟩
    have transfer := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw source.1 target.1 map φ closed η' τ'
      (fun i => fixed (η.bound i).property)
    exact (old.elementary φ closed ρ η pairs).trans
      ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source old.target_nonempty φ η).trans
        (transfer.trans (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) target long.target_nonempty φ τ).symm))
  obtain ⟨E, q, Q, v₀, P, h, quotient, iso, read⟩ := short.collapse
  have newQuotient : Et_quotient_d D f Y R' E q Q v₀ P :=
    ⟨quotient.kernel, quotient.equivalence, quotient.classes, quotient.values.mono_target_l sub,
      quotient.commute, quotient.injective, quotient.relation, fun a b x y ax by₀ =>
        (quotient.atoms a b x y ax by₀).trans
          (map.relation_l (kp_pair_l (ZF.modelsKP Z)) Z hw source.1 target.1
            (fixed (quotient.values.bound_l ax).2) (fixed (quotient.values.bound_l by₀).2))⟩
  exact ⟨⟨old.source_transitive, long.target_transitive, old.source_nonempty, long.target_nonempty,
      old.source_zf, long.target_zf, graph, elem, old.seed, old.seed_members,
      long.height, long.cut, long.level⟩,
    ⟨graph, short.injection.2⟩, E, q, Q, v₀, P, h, newQuotient, iso, read⟩

namespace SharpSeedMeasuredPrefix_d
variable {W W' : SharpSeedMeasuredWindow_m Z ω B S u₀} {δ C k : M.Domain}

theorem layer_l (p : SharpSeedMeasuredPrefix_d Z W δ C k) :
    SharpSeedLayerMap_d Z S C W.target W.height k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, chart⟩ := p.realization
  exact chart.layer

/-- 将同一短项商读入更长阶段的实际取值域。枚举只需在原短长度上延拓。 -/
theorem retarget_l (p : SharpSeedMeasuredPrefix_d Z W δ C k) (hw : M.IsOmega ω)
    (below : M.mem δ W'.height) (extension : SharpSeedMeasuredExtension_d Z W W' δ) :
    SharpSeedMeasuredPrefix_d Z W' δ C k := by
  obtain ⟨F, map, diagonal⟩ := extension.inclusion
  obtain ⟨L, V, A, T, P, D, f, initial, union, flat, chart⟩ := p.realization
  have newInitial : Bp_initial_d (kp_pair_l (ZF.modelsKP Z)) W'.enumeration δ L := by
    intro x
    refine (initial x).trans ⟨?_, ?_⟩
    · rintro ⟨i, hi, ix⟩
      exact ⟨i, hi, extension.enumeration i x hi ix⟩
    · rintro ⟨i, hi, ix⟩
      have iW := W.limit.1.transitive δ p.below i hi
      obtain ⟨y, _, iy⟩ := W.enumerates.1.1.2.2 i iW
      have same : y = x := W'.enumerates.1.1.1.2 i y x (extension.enumeration i y hi iy) ix
      exact ⟨i, hi, same ▸ iy⟩
  exact ⟨p.limit, below, L, V, A, T, P, D, f, newInitial, union,
    measured_prefix_flat_retarget_l Z hw W.source W'.source map diagonal flat,
    measured_prefix_collapse_retarget_l Z hw W.source W'.source map diagonal chart W'.fullChart.layer⟩

/-- 原逆坍塌图在同一个实际全项图上逐边延伸。 -/
theorem into_full_l (p : SharpSeedMeasuredPrefix_d Z W δ C k) (hw : M.IsOmega ω) :
    ∀ a x, Rd_entry_d a x k → Rd_entry_d a x W.inverse := by
  obtain ⟨b, _, edge⟩ := W.enumerates.1.1.2.2 δ p.below
  obtain ⟨_, _, _, _, _, _, _, initial, union, flat, chart⟩ := p.realization
  exact sharp_seed_measured_quotient_prefix_l Z hw W.limit p.limit edge W.measure W.large W.ready
    W.fullTerms W.seedUnion W.enumerates W.increasing initial union flat chart W.fullChart

/-- 同一实际窗口的独立短词可直接比较其逆图。 -/
theorem compatible_l (p : SharpSeedMeasuredPrefix_d Z W δ C k)
    {δ' C' k' : M.Domain} (q : SharpSeedMeasuredPrefix_d Z W δ' C' k') (hw : M.IsOmega ω) :
    ∀ a x y, Rd_entry_d a x k → Rd_entry_d a y k' → x = y := by
  intro a x y ax ay
  exact W.fullChart.layer.graph.1.2 a x y (p.into_full_l Z hw a x ax) (q.into_full_l Z hw a y ay)

/-- 同一窗口和长度下，逆图与源层与前缀重建的选择无关。 -/
theorem choice_l (p : SharpSeedMeasuredPrefix_d Z W δ C k)
    {C' k' : M.Domain} (q : SharpSeedMeasuredPrefix_d Z W δ C' k') :
    C = C' ∧ k = k' := by
  obtain ⟨_, _, _, _, _, _, _, initial, union, flat, chart⟩ := p.realization
  obtain ⟨_, _, _, _, _, _, _, initial', union', flat', chart'⟩ := q.realization
  exact sharp_seed_quotient_prefix_choice_l Z initial initial' union union' flat flat' chart chart'

end SharpSeedMeasuredPrefix_d

variable {ι : Type v} (window : ι → SharpSeedMeasuredWindow_m Z ω B S u₀)
  (δ C g : ι → M.Domain)

/-- 比较两短段的长度来选实际完整窗口。初等包含和枚举延拓只比较
    原评价模型与实际序数名字，短商的逆图相容性由坍塌图比较推出。 -/
theorem sharp_seed_common_measured_prefix_compatible_l (hw : M.IsOmega ω)
    (stage : ∀ i, SharpSeedMeasuredPrefix_d Z (window i) (δ i) (C i) (g i))
    (extension : ∀ i j, M.MemberSubset (δ i) (δ j) →
      SharpSeedMeasuredExtension_d Z (window i) (window j) (δ i)) :
    ∀ i j a x y, Rd_entry_d a x (g i) → Rd_entry_d a y (g j) → x = y := by
  have compare (i j : ι) (le : δ i = δ j ∨ M.mem (δ i) (δ j)) :
      ∀ a x y, Rd_entry_d a x (g i) → Rd_entry_d a y (g j) → x = y := by
    have sub : M.MemberSubset (δ i) (δ j) := fun a ha =>
      le.elim (fun eq => eq ▸ ha) (fun lt => (stage j).limit.1.transitive (δ i) lt a ha)
    have below : M.mem (δ i) (window j).height :=
      le.elim (fun eq => eq.symm ▸ (stage j).below)
        (fun lt => (window j).limit.1.transitive (δ j) (stage j).below (δ i) lt)
    have p := (stage i).retarget_l Z hw below (extension i j sub)
    rcases le with eq | _
    · have p' : SharpSeedMeasuredPrefix_d Z (window j) (δ j) (C i) (g i) := by
        simpa only [eq] using p
      have same : g i = g j := (p'.choice_l Z (stage j)).2
      intro a x y ax ay
      exact ((stage j).layer_l Z).graph.1.2 a x y (same ▸ ax) ay
    · exact p.compatible_l Z (stage j) hw
  intro i j a x y ax ay
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (stage i).limit.1 (stage j).limit.1 with eq | lt | gt
  · exact compare i j (Or.inl eq) a x y ax ay
  · exact compare i j (Or.inr lt) a x y ax ay
  · exact (compare j i (Or.inr gt) a y x ay ax).symm

/-- 共尾族的共同测度前缀给出 L(X) 上的实际图读回，并固定种子及其所有成员。 -/
theorem sharp_lx_class_shift_of_common_measured_prefix_l (hw : M.IsOmega ω) (ts : M.TransitiveSet S)
    (stage : ∀ i, SharpSeedMeasuredPrefix_d Z (window i) (δ i) (C i) (g i))
    (extension : ∀ i j, M.MemberSubset (δ i) (δ j) →
      SharpSeedMeasuredExtension_d Z (window i) (window j) (δ i))
    (domainCofinal : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (C i))
    (moved : ∃ i a b, M.IsOrdinal a ∧ Rd_entry_d a b (g i) ∧ b ≠ a) :
    let L := la_model_l S (ZF.models_kpi_l Z)
    ∃ j : L.Domain → L.Domain, Pe_d j ∧
      (∀ x y : L.Domain, j x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      (∀ x : L.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  have compatible := sharp_seed_common_measured_prefix_compatible_l Z window δ C g hw stage extension
  exact sharp_lx_class_shift_of_ordinal_graphs_l Z hw ts C (fun i => (window i).target)
    (fun i => (window i).height) g (fun i => (stage i).layer_l Z)
    (fun i j a b c _ => compatible i j a b c) domainCofinal moved

/-- 对相对构造取原实数种子时，同一组实际逆图给出规范 L(ℝ) 上的移位。 -/
theorem sharp_lr_class_shift_of_common_measured_prefix_l (seed : Lr_seed_d Z ω B S)
    (stage : ∀ i, SharpSeedMeasuredPrefix_d Z (window i) (δ i) (C i) (g i))
    (extension : ∀ i j, M.MemberSubset (δ i) (δ j) →
      SharpSeedMeasuredExtension_d Z (window i) (window j) (δ i))
    (domainCofinal : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (C i))
    (moved : ∃ i a b, M.IsOrdinal a ∧ Rd_entry_d a b (g i) ∧ b ≠ a) :
    let R := lr_model_l Z
    ∃ j : R.Domain → R.Domain, Pe_d j ∧
      (∀ x y : R.Domain, j x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      (∀ x : R.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      (∀ x : R.Domain, M.mem x.val B → j x = x) ∧
      ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  have compatible := sharp_seed_common_measured_prefix_compatible_l Z window δ C g seed.1.1 stage extension
  exact sharp_lr_class_shift_of_ordinal_graphs_l Z seed C (fun i => (window i).target)
    (fun i => (window i).height) g (fun i => (stage i).layer_l Z)
    (fun i j a b c _ => compatible i j a b c) domainCofinal moved

end YesMetaZFC.SetTheory.InnerModel.Relative
