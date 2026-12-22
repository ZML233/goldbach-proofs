import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredStageProducer

/-! # 原短项在较长种子商中的实际取值 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theorem named_flat_term_transfer_l
    {ω u₀ V V' c c' X X' R R' F A T P D f A' T' P' D' f' : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' X X' F) (diagonal : ∀ x y, Rd_entry_d x y F → x = y)
    (left : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T P D f)
    (right : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c' X' u₀ V' A' T' P' D' f')
    (sub : M.MemberSubset V V') {t x : M.Domain} (edge : Rd_entry_d t x f) :
    Rd_entry_d t x f' := by
  have fixed {y : M.Domain} (hy : M.mem y X) : Rd_entry_d y y F := by
    obtain ⟨z, _, yz⟩ := map.1.1.2.2 y hy
    exact (diagonal y z yz).symm ▸ yz
  obtain ⟨ht, choice⟩ := (left.values t x).mp edge
  obtain ⟨l, hl, s, hs, word⟩ := (left.domain t).mp ht
  obtain ⟨a, ha, j, hj, label⟩ := (left.labels l).mp hl
  obtain ⟨n, hn, names⟩ := (left.params s).mp hs
  obtain ⟨m, G, r, form⟩ := (left.codes a).mp ha
  have names' := names.mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub
  have label' : M.mem l T' := (right.labels l).mpr
    ⟨a, (right.codes a).mpr ⟨m, G, r, form⟩, j, hj, label⟩
  have term' : M.mem t D' := (right.domain t).mpr
    ⟨l, label', s, (right.params s).mpr ⟨n, hn, names'⟩, word⟩
  have slots : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) n F s s := by
    intro i _ y z iy yz
    exact diagonal y z yz ▸ iy
  have value := (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP Z)) label word).mp choice
  have value' := (map.wsk_value_l (kp_pair_l (ZF.modelsKP Z)) Z hw source.1 target.1 form hj hn
    (names.mono_target_l (kp_pair_l (ZF.modelsKP Z)) left.subset) (names'.mono_target_l (kp_pair_l (ZF.modelsKP Z)) right.subset) slots
    (fixed left.point) (fixed (left.graph.output_mem_of_pairMember edge))).mp value
  exact (right.values t x).mpr ⟨term', (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP Z)) label word).mpr value'⟩

private theorem named_collapse_term_l {ω c X u₀ V A T P D f S C β k R a x : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T P D f)
    (chart : SharpSeedTermCollapse_d Z S C X β k D f R) (edge : Rd_entry_d a x k) :
    ∃ t, Rd_entry_d t x f := by
  obtain ⟨_, _, _, _, _, _, quotient, _, read⟩ := chart.collapse
  obtain ⟨p, _, px⟩ := (read a x).mp edge
  obtain ⟨t, tp⟩ := (quotient.classes.range p).mp (quotient.values.bound_l px).1
  obtain ⟨y, _, ty⟩ := terms.graph.2.2 t (quotient.classes.function.bound_l tp).1
  have yx := (fn0_function_l (ZF.modelsKP Z) quotient.values).1.2 p y x
    (quotient.commute t p y tp ty) px
  exact ⟨t, yx ▸ ty⟩

/-- 原取值图的每一行在由该图形成的商中给出一条实际逆图边。 -/
theorem SharpSeedTermCollapse_d.term_entry_l {ω c X u₀ V A T P D f S C β k R t x : M.Domain}
    (chart : SharpSeedTermCollapse_d Z S C X β k D f R)
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T P D f) (edge : Rd_entry_d t x f) :
    ∃ a, Rd_entry_d a x k := by
  obtain ⟨_, _, _, _, _, _, quotient, iso, read⟩ := chart.collapse
  obtain ⟨p, _, tp⟩ := quotient.classes.function.2.1 t (terms.graph.input_mem_of_pairMember edge)
  obtain ⟨a, _, pa⟩ := iso.function.2.1 p (quotient.classes.function.bound_l tp).2
  exact ⟨a, (read a x).mpr ⟨p, pa, quotient.commute t p x tp edge⟩⟩

/-- 原短逆图的每一边都由同一实际项在两份全取值图中见证。该项的参数
    来自短枚举和原名字集，所以较长初段也实际取这个值，并延伸原逆图。 -/
theorem SharpSeedMeasuredPrefix_d.long_term_read_l {ω B S u₀ δ C k γ C' k' : M.Domain}
    {W W' : SharpSeedMeasuredWindow_m Z ω B S u₀}
    (left : SharpSeedMeasuredPrefix_d Z W δ C k) (right : SharpSeedMeasuredPrefix_d Z W' γ C' k')
    (hw : M.IsOmega ω) (sub : M.MemberSubset δ γ)
    (extension : SharpSeedMeasuredExtension_d Z W W' δ) :
    ∀ a x, Rd_entry_d a x k →
      ∃ t, Rd_entry_d t x W.values ∧ Rd_entry_d t x W'.values ∧ Rd_entry_d a x k' := by
  obtain ⟨F, map, diagonal⟩ := extension.inclusion
  obtain ⟨F₀, idMap, idRead⟩ := smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (c := W.code) (X := W.target) hw
  have diag₀ (x y : M.Domain) (xy : Rd_entry_d x y F₀) := ((idRead x y).mp xy).2
  obtain ⟨L, V, A, T, P, D, f, initial, union, flat, chart⟩ := left.realization
  obtain ⟨L', V', A', T', P', D', f', initial', union', flat', chart'⟩ := right.realization
  have short_into_long : M.MemberSubset L L' := by
    intro x hx
    obtain ⟨i, hi, ix⟩ := (initial x).mp hx
    exact (initial' x).mpr ⟨i, sub i hi, extension.enumeration i x hi ix⟩
  have short_into_full : M.MemberSubset L W.indiscernibles := by
    intro x hx
    obtain ⟨i, _, ix⟩ := (initial x).mp hx
    exact W.enumerates.1.1.output_mem_of_pairMember ix
  have long_into_full : M.MemberSubset L' W'.indiscernibles := by
    intro x hx
    obtain ⟨i, _, ix⟩ := (initial' x).mp hx
    exact W'.enumerates.1.1.output_mem_of_pairMember ix
  have below : M.mem δ W'.height := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) left.limit.1 right.limit.1 with eq | lt | gt
    · exact eq.symm ▸ right.below
    · exact W'.limit.1.transitive γ right.below δ lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) γ (sub γ gt)).elim
  have along := (left.retarget_l Z hw below extension).into_full_l Z hw
  have along' := right.into_full_l Z hw
  intro a x ax
  obtain ⟨t, tx⟩ := named_collapse_term_l Z flat chart ax
  have old := named_flat_term_transfer_l Z hw W.source W.source idMap diag₀ flat W.fullTerms
    (fun y hy => (W.seedUnion y).mpr (((union y).mp hy).imp_right (short_into_full y))) tx
  have new := named_flat_term_transfer_l Z hw W.source W'.source map diagonal flat W'.fullTerms
    (fun y hy => (W'.seedUnion y).mpr (((union y).mp hy).imp_right
      (fun h => long_into_full y (short_into_long y h)))) tx
  have short := named_flat_term_transfer_l Z hw W.source W'.source map diagonal flat flat'
    (fun y hy => (union' y).mpr (((union y).mp hy).imp_right (short_into_long y))) tx
  obtain ⟨a', a'x⟩ := chart'.term_entry_l Z flat' short
  have equal := W'.fullChart.injection.2 a a' x (along a x ax) (along' a' x a'x)
  exact ⟨t, old, new, equal.symm ▸ a'x⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
