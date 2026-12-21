import YesMetaZFC.Model.SetTheory.EM.BlueprintImage
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeSharpCode

/-! # 全部内部相对锐锋码沿成员满映射的搬运 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u v

variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ x y, N.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)

include inj full

private theoremₛ sharp_relative_sformula_image_l {ω q l F r : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (φ : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r) :
    Sformula_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e q) (e l) (e F) (e r) :=
  ⟨image_kpair_l e full φ.1, (image_sfm_l e inj full Z W hw hw').mp φ.2.1,
    (image_member_l e inj full).mpr φ.2.2⟩

private theoremₛ sharp_relative_number_image_l {ω q d : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q d) :
    Sc_num_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e q) (e d) := by
  obtain_dep ⟨l, F, r, G, c, φ, rows, seq, last⟩ := num
  have row := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have node {x y : M.Domain} (h : Sc_node_d (kp_pair_l (ZF.modelsKP Z)) x y) : Sc_node_d (kp_pair_l (ZF.modelsKP W)) (e x) (e y) := by
    obtain_dep ⟨k, p, i, j, t, kp, ij, it, kt⟩ := h
    exact ⟨e k, e p, e i, e j, e t, image_kpair_l e full kp, image_kpair_l e full ij,
      oc_pair_image_l Z W e inj full it, oc_pair_image_l Z W e inj full kt⟩
  have rows' : Sc_rows_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e l) (e F) (e G) := by
    refine ⟨image_function_l (hEN := W.1) (hPN := KP.exists_pair (ZF.modelsKP W))
      e inj full rows.1, fun i w => ⟨?_, ?_⟩⟩
    · intro iw
      have preimage : ∃ j z : M.Domain, Entry_d M j z G ∧ e j = i ∧ e z = w :=
        (image_entries_l e full rows.1.1.1 i w).mp iw
      obtain_dep ⟨j, z, jz, rfl, rfl⟩ := preimage
      obtain_dep ⟨hj, x, jx, xz⟩ := (rows.2 j z).mp jz
      exact ⟨(image_member_l e inj full).mpr hj, e x, (row j x F).mp jx, node xz⟩
    · rintro ⟨hi, x, ix, xw⟩
      have relF : ∀ p, M.mem p F → ∃ a b, KPair_d M p a b := (φ.2.1.2.1).2.1.1
      have preimage : ∃ j y : M.Domain, Entry_d M j y F ∧ e j = i ∧ e y = x :=
        (image_entries_l e full relF i x).mp ix
      obtain_dep ⟨j, y, jy, rfl, rfl⟩ := preimage
      obtain_dep ⟨z, _, jz⟩ := rows.1.2.2 j ((image_member_l e inj full).mp hi)
      obtain_dep ⟨_, y', jy', y'z⟩ := (rows.2 j z).mp jz
      have eq := φ.2.1.2.1.2.1.2 j y y' jy jy'
      subst y'
      exact sc_node_unique_l (kp_pair_l (ZF.modelsKP W)) W (node y'z) xw ▸ (row j z G).mp jz
  exact ⟨e l, e F, e r, e G, e c, sharp_relative_sformula_image_l Z W e inj full hw hw' φ,
    rows', oc_seq_image_l Z W e inj full hw seq, oc_pair_image_l Z W e inj full last⟩

/-- 成员满映射搬运同一个实数的全部码位。回拉的是目标内部的有限函数图。 -/
theoremₛ Sharp_relative_real_d.image_l {ω c X R zero a H D : M.Domain}
    (code : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a H zero D)
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (ha : M.mem a X)
    (empty : ∀ x, ¬ M.mem x zero) (inside : M.MemberSubset H X)
    (ordinals : ∀ x, M.mem x H → M.IsOrdinal x) :
    Sharp_relative_real_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e c) (e X) (e zero) (e a) (e H) (e zero) (e D) := by
  have hw' := image_omega_kp_l e inj full Z (ZF.modelsKP W) hw
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have emptyFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) zero zero zero := by
    have seq := Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP Z)) empty
    exact ⟨seq.2.1, seq.2.2, fun j hj => (empty j hj).elim⟩
  have zeroω := hw.empty_mem_l Z.1 empty
  have truth {n q l F r s : M.Domain} (hn : M.mem n ω) (φ : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r)
      (tuple : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n H) :
      Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a n q zero s ↔
        Mc_truth_d (kp_pair_l (ZF.modelsKP W)) (e ω) (e c) (e X) (e zero) (e a) (e n) (e q) (e zero) (e s) :=
    image_mc_truth_l Z W e inj full hw hw' src.1 (fun x hx => (empty x hx).elim)
      ha hn zeroω emptyFn (tuple.mono_target_l (kp_pair_l (ZF.modelsKP Z)) inside) φ
  intro v
  constructor
  · intro hv
    obtain ⟨b, hb, rfl⟩ := (full D v).mp hv
    obtain ⟨bω, witness⟩ := (code b).mp hb
    obtain_dep ⟨q, n, l, F, r, d, hn, num, pair, φ, read⟩ := witness
    refine ⟨mem.mpr bω, e q, e n, e l, e F, e r, e d, mem.mpr hn,
      sharp_relative_number_image_l Z W e inj full hw hw' num, oc_pair_image_l Z W e inj full pair,
      sharp_relative_sformula_image_l Z W e inj full hw hw' φ, ?_⟩
    intro s fn inc
    obtain_dep ⟨n', s', _, tuple, eq, rfl⟩ := image_finite_function_pull_l Z W e inj full hw hw'
      (mem.mpr hn) (fn0_function_l (ZF.modelsKP W) fn)
    have same := inj eq
    subst n'
    have ordered := (bp_inc_image_l Z W e inj full tuple (hw.members_areOrdinals (ZF.modelsKP Z) n hn) ordinals).mpr inc
    exact (truth hn φ tuple).mp (read s' (fn0_of_function_l (ZF.modelsKP Z) tuple) ordered)
  · rintro ⟨vω, witness⟩
    obtain ⟨b, bω, rfl⟩ := (full ω v).mp vω
    obtain_dep ⟨q, n, l, F, r, d, hn, num, pair, φ, read⟩ := witness
    obtain ⟨n₀, hn₀, rfl⟩ := (full ω n).mp hn
    obtain_dep ⟨l₀, F₀, program, rfl, rfl⟩ := image_sfm_pull_l e inj full Z W hw hw' φ.2.1
    obtain ⟨r₀, hr₀, rfl⟩ := (full l₀ r).mp φ.2.2
    obtain_dep ⟨q₀, qpair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total F₀ r₀
    have φ₀ : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q₀ l₀ F₀ r₀ := ⟨qpair, program, hr₀⟩
    have sameQ := kpair_unique_l N W.1 (image_kpair_l e full qpair) φ.1
    subst q
    obtain_dep ⟨d₀, num₀⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw φ₀
    have sameD := sc_num_unique_l (kp_pair_l (ZF.modelsKP W)) W (sharp_relative_number_image_l Z W e inj full hw hw' num₀) num
    subst d
    obtain_dep ⟨b₀, pair₀⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
      (hw.members_areOrdinals (ZF.modelsKP Z) d₀ (sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num₀)) (hw.members_areOrdinals (ZF.modelsKP Z) n₀ hn₀)
    have sameB := inj (oc_pair_unique_l (kp_pair_l (ZF.modelsKP W)) W (oc_pair_image_l Z W e inj full pair₀) pair)
    subst b₀
    apply mem.mpr
    refine (code b).mpr ⟨bω, q₀, n₀, l₀, F₀, r₀, d₀, hn₀, num₀, pair₀, φ₀, ?_⟩
    intro s fn inc
    have tuple := fn0_function_l (ZF.modelsKP Z) fn
    have moved := image_function_l (hEN := W.1) (hPN := KP.exists_pair (ZF.modelsKP W)) e inj full tuple
    have ordered := (bp_inc_image_l Z W e inj full tuple (hw.members_areOrdinals (ZF.modelsKP Z) n₀ hn₀) ordinals).mp inc
    exact (truth hn₀ φ₀ tuple).mpr (read (e s) (fn0_of_function_l (ZF.modelsKP W) moved) ordered)

end YesMetaZFC.SetTheory.InnerModel
