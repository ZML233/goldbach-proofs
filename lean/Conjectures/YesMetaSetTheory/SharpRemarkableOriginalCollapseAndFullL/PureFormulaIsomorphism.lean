import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaReal
import YesMetaZFC.Model.SetTheory.Reflection.WeakSkolemTransport

/-! # Transport of the literal real along the collapse of its relation -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ sharp_mapped_query_l {ω c X R d Y S f n s t a l F r : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f) (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n)
    (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) (tf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t n Y)
    (st : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) n f s t) :
    Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω X R a s ↔ Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω Y S a t := by
  obtainₛ A, hA := ⟪n ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ D, hD := ⟪n ⟶ Y⟫ using (kp_pair_l (ZF.modelsKP Z))
  have checks : Smf_agree_d Z ω X R Y S f := ((smap_finite_iff_l Z hw src dst).mp map).2
  have hs := (hA s).mpr sf
  have ht := (hD t).mpr tf
  exact (sft_query_l Z (R := R) ha hn bound hA hs).trans
    ((checks hn ha.2.1 bound hA hD r ha.2.2 s t hs ht st).trans
      (sft_query_l Z (R := S) ha hn bound hD ht).symm)

private theoremₛ sharp_empty_mc_decode_l
    {ω c X B u a n m p s f : M.Domain} (hw : M.IsOmega ω)
    (empty : ∀ x, ¬ M.mem x B) (hn : M.mem n ω) (hm : M.mem m ω)
    (params : Fn0_d m B p) (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X)
    (fill : Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω u n s f) :
    Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u n a p s ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f := by
  let pf := fn0_function_l (ZF.modelsKP Z) params
  have zero (i : M.Domain) (hi : M.mem i m) : False := by
    obtain_dep ⟨x, hx, _⟩ := pf.2.2 i hi
    exact empty x hx
  have tail : Fs_tail_d (kp_pair_l (ZF.modelsKP Z)) n m s p := ⟨pf.1.1, fun i x =>
    ⟨fun ix => (zero i (pf.input_mem_of_pairMember ix)).elim, fun h => (zero i h.1).elim⟩⟩
  have cut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s s n := ⟨sf.1.1, fun i x =>
    ⟨fun ix => ⟨sf.input_mem_of_pairMember ix, ix⟩, And.right⟩⟩
  exact mc_truth_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw hm pf hn ((ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) zero).mpr rfl)
    sf cut tail fill

private theoremₛ sharp_empty_mc_map_l
    {ω c X d Y f B u v n m p s t a l F r : M.Domain}
    (hw : M.IsOmega ω) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f) (uv : Rd_entry_d u v f)
    (empty : ∀ x, ¬ M.mem x B) (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (hn : M.mem n ω) (hm : M.mem m ω) (params : Fn0_d m B p)
    (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) (tf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t n Y)
    (st : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) n f s t) :
    Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u n a p s ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω d Y B v n a p t := by
  obtain_dep ⟨g, gs, gx⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) sf (map.1.1.input_mem_of_pairMember uv)
  obtain_dep ⟨h, ht, hy⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) tf (map.1.1.output_mem_of_pairMember uv)
  obtain_dep ⟨C, codes, truth⟩ := map.2
  exact (sharp_empty_mc_decode_l (c := c) Z hw empty hn hm params sf gs).trans
    ((truth a g h ((codes a).mpr ⟨l, F, r, ha⟩) gx hy (st.fill_l (kp_pair_l (ZF.modelsKP Z)) map.1.1.1 uv gs ht)).trans
      (sharp_empty_mc_decode_l (c := d) Z hw empty hn hm params tf ht).symm)

/-- An actual graph transporting the ordinal generators of the coded model preserves
    each literal formula bit. It also transports indiscernibility with the two default
    points corresponding along the full model isomorphism, and preserves the blueprint
    on any common pool of legal tasks. -/
theoremₛ Sharp_pure_real_d.isomorphic_generators_l
    {ω c X R d Y S f θ H E B u v real : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R θ real) (hw : M.IsOmega ω)
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f) (uv : Rd_entry_d u v f)
    (empty : ∀ x, ¬ M.mem x B) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u θ)
    (ord : M.IsOrdinal θ) (ordH : ∀ x, M.mem x H → M.IsOrdinal x)
    (inside : M.MemberSubset θ X) (imageInside : M.MemberSubset H Y)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (order : ∀ {a b x y}, Rd_entry_d a x E → Rd_entry_d b y E → (M.mem a b ↔ M.mem x y))
    (edge : ∀ {a x}, Rd_entry_d a x E → Rd_entry_d a x f) :
    Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω Y S H real ∧ Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω d Y B v H ∧
      ∀ {J Δ}, (∀ {j a n p}, M.mem j J → Mc_task_d (kp_pair_l (ZF.modelsKP Z)) j a n p →
        ∃ l F r m, Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r ∧ M.mem n ω ∧ M.mem m ω ∧ Fn0_d m B p) →
        Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u θ J Δ → Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω d Y B v H J Δ := by
  have push {n s : M.Domain} (hs : Fn0_d n θ s)
      (si : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n) :
      ∃ t, Fn0_d n H t ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t n ∧ Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) n f s t := by
    let sf := fn0_function_l (ZF.modelsKP Z) hs
    obtain_dep ⟨t, tf, goes⟩ := smap_assign_exists_l (kp_pair_l (ZF.modelsKP Z)) Z en.1.1 sf
    have read {i a x : M.Domain} (hi : M.mem i n) (ia : Rd_entry_d i a s) (ix : Rd_entry_d i x t) :
        Rd_entry_d a x E := by
      obtain_dep ⟨y, _, ay⟩ := en.1.1.2.2 a (sf.output_mem_of_pairMember ia)
      exact tf.1.2 i y x (goes i hi a y ia ay) ix ▸ ay
    have ti : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t n := by
      refine ⟨⟨⟨si.1.1.1, tf.1, tf.2.1⟩, fun _ _ x ix => ordH x (tf.output_mem_of_pairMember ix)⟩, ?_⟩
      intro i hi k hk ik x y ix ky
      obtain_dep ⟨a, _, ia⟩ := sf.2.2 i hi
      obtain_dep ⟨b, _, kb⟩ := sf.2.2 k hk
      exact (order (read hi ia ix) (read hk kb ky)).mp (si.2 i hi k hk ik a b ia kb)
    refine ⟨t, fn0_of_function_l (ZF.modelsKP Z) tf, ti, ?_⟩
    intro i hi a x ia ax
    obtain_dep ⟨y, _, ay⟩ := en.1.1.2.2 a (sf.output_mem_of_pairMember ia)
    exact map.1.1.1.2 a y x (edge ay) ax ▸ goes i hi a y ia ay
  obtainₛ inv, invBij, inverse := ⟪invₛ(E)⟫ via en
  have pull {n t : M.Domain} (ht : Fn0_d n H t)
      (ti : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t n) :
      ∃ s, Fn0_d n θ s ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n ∧ Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) n f s t := by
    let tf := fn0_function_l (ZF.modelsKP Z) ht
    obtain_dep ⟨s, sf, goes⟩ := smap_assign_exists_l (kp_pair_l (ZF.modelsKP Z)) Z invBij.1.1 tf
    have read {i a x : M.Domain} (hi : M.mem i n) (ia : Rd_entry_d i a s) (ix : Rd_entry_d i x t) :
        Rd_entry_d a x E := by
      obtain_dep ⟨b, _, xb⟩ := invBij.1.1.2.2 x (tf.output_mem_of_pairMember ix)
      have eq := sf.1.2 i b a (goes i hi x b ix xb) ia
      exact (inverse x a).mp (eq ▸ xb)
    have si : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n := by
      refine ⟨⟨⟨ti.1.1.1, sf.1, sf.2.1⟩, fun _ _ a ia => ord.mem (sf.output_mem_of_pairMember ia)⟩, ?_⟩
      intro i hi k hk ik a b ia kb
      obtain_dep ⟨x, _, ix⟩ := tf.2.2 i hi
      obtain_dep ⟨y, _, ky⟩ := tf.2.2 k hk
      exact (order (read hi ia ix) (read hk kb ky)).mpr (ti.2 i hi k hk ik x y ix ky)
    refine ⟨s, fn0_of_function_l (ZF.modelsKP Z) sf, si, ?_⟩
    intro i hi a x ia ax
    obtain_dep ⟨y, _, iy⟩ := tf.2.2 i hi
    exact map.1.1.1.2 a y x (edge (read hi ia iy)) ax ▸ iy
  have query {a l F r n s t : M.Domain} (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
      (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n) (hs : Fn0_d n θ s) (ht : Fn0_d n H t)
      (st : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) n f s t) : Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω X R a s ↔ Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω Y S a t :=
    sharp_mapped_query_l Z hw src dst map ha hn bound
      (fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l inside)) (fn0_function_l (ZF.modelsKP Z) (ht.mono_target_l imageInside)) st
  have taskTruth {a l F r n m p s t : M.Domain} (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
      (hn : M.mem n ω) (hm : M.mem m ω) (params : Fn0_d m B p)
      (hs : Fn0_d n θ s) (ht : Fn0_d n H t) (st : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) n f s t) :
      Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u n a p s ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω d Y B v n a p t :=
    sharp_empty_mc_map_l Z hw map uv empty ha hn hm params
      (fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l inside)) (fn0_function_l (ZF.modelsKP Z) (ht.mono_target_l imageInside)) st
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine (code b).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
    · rintro ⟨a, n, l, F, r, q, hn, num, pair, ha, bound, all⟩
      refine ⟨a, n, l, F, r, q, hn, num, pair, ha, bound, ?_⟩
      intro t ht ti
      obtain_dep ⟨s, hs, si, st⟩ := pull ht ti
      exact (query ha hn bound hs ht st).mp (all s hs si)
    · rintro ⟨a, n, l, F, r, q, hn, num, pair, ha, bound, all⟩
      refine ⟨a, n, l, F, r, q, hn, num, pair, ha, bound, ?_⟩
      intro s hs si
      obtain_dep ⟨t, ht, ti, st⟩ := push hs si
      exact (query ha hn bound hs ht st).mpr (all t ht ti)
  · intro a l F r n m p s t ha hn hm params hs ht si ti
    obtain_dep ⟨s', hs', si', es⟩ := pull hs si
    obtain_dep ⟨t', ht', ti', et⟩ := pull ht ti
    have first := taskTruth ha hn hm params hs' hs es
    have second := taskTruth ha hn hm params ht' ht et
    exact first.symm.trans ((ind a l F r n m p s' t' ha hn hm params hs' ht' si' ti').trans second)
  · intro J Δ legal blueprint j
    refine (blueprint j).trans (and_congr_right fun hj => ⟨?_, ?_⟩)
    · rintro ⟨a, n, p, task, all⟩
      obtain_dep ⟨l, F, r, m, ha, hn, hm, params⟩ := legal hj task
      refine ⟨a, n, p, task, fun t ht ti => ?_⟩
      obtain_dep ⟨s, hs, si, st⟩ := pull ht ti
      exact (taskTruth ha hn hm params hs ht st).mp (all s hs si)
    · rintro ⟨a, n, p, task, all⟩
      obtain_dep ⟨l, F, r, m, ha, hn, hm, params⟩ := legal hj task
      refine ⟨a, n, p, task, fun s hs si => ?_⟩
      obtain_dep ⟨t, ht, ti, st⟩ := push hs si
      exact (taskTruth ha hn hm params hs ht st).mpr (all t ht ti)

end YesMetaZFC.SetTheory.InnerModel
