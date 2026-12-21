import YesMetaZFC.Model.SetTheory.EM.BlueprintLong
import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthTable
import YesMetaZFC.Model.SetTheory.Reflection.SkolemImage

/-! # 同一编码源上的有限查询与平坦项值 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (ZM : M.Models ZF) (ZN : N.Models ZF)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include ZM ZN inj full

theoremₛ bl_row_sformula_image_l {ω a l F r : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (ha : Sformula_d (kp_pair_l (ZF.modelsKP ZM)) ω a l F r) :
    Sformula_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e a) (e l) (e F) (e r) :=
  ⟨image_kpair_l e full ha.1, (YesMetaZFC.SetTheory.Internal.image_sfm_l e inj full ZM ZN hw hw').mp ha.2.1,
    (image_member_l e inj full).mpr ha.2.2⟩

/-- The program, its coordinates and the interpreting set structure stay fixed. -/
theoremₛ bl_row_finite_query_image_l {ω X R a l F r n s : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (ha : Sformula_d (kp_pair_l (ZF.modelsKP ZM)) ω a l F r)
    (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP ZM)) F n) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) s n X) :
    Sft_query_d (kp_pair_l (ZF.modelsKP ZM)) ω X R a s ↔ Sft_query_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e X) (e R) (e a) (e s) := by
  obtainₛ E, space := ⟪n ⟶ X⟫ using (kp_pair_l (ZF.modelsKP ZM))
  have form := bl_row_sformula_image_l ZM ZN e inj full hw hw' ha
  have bound' := image_sbound_l e inj full ZM ZN hw' ha.2.1 hn bound
  have space' := image_finite_space_l e inj full ZM ZN hw hw' hn space
  have fn' := image_function_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) e inj full fn
  exact (sft_query_l ZM ha hn bound space ((space s).mpr fn)).trans
    ((image_finite_sat_l (R := R) (s := s) e inj full ZM ZN hw hw' ha.2.1 hn bound space ha.2.2).trans
      (sft_query_l ZN form ((image_member_l e inj full).mpr hn) bound' space'
        ((space' (e s)).mpr fn')).symm)

theoremₛ bl_row_alphabet_image_l {α B₀ A o p : M.Domain}
    (abc : Ep_alphabet_d α B₀ A o p) : Ep_alphabet_d (e α) (e B₀) (e A) (e o) (e p) := by
  refine ⟨fun h => abc.distinct (inj h), fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨t, ht, rfl⟩ := (full A x).mp hx
    rcases (abc.read t).mp ht with ⟨b, hb, pair⟩ | ⟨i, hi, pair⟩
    · exact Or.inl ⟨e b, (image_member_l e inj full).mpr hb, image_kpair_l e full pair⟩
    · exact Or.inr ⟨e i, (image_member_l e inj full).mpr hi, image_kpair_l e full pair⟩
  · rintro (⟨b, hb, pair⟩ | ⟨i, hi, pair⟩)
    · obtain ⟨b₀, hb₀, rfl⟩ := (full B₀ b).mp hb
      obtain_dep ⟨t, tag⟩ := (kp_pair_l (ZF.modelsKP ZM)).total o b₀
      exact (full A x).mpr ⟨t, (abc.read t).mpr (Or.inl ⟨b₀, hb₀, tag⟩),
        kpair_unique_l N ZN.1 (image_kpair_l e full tag) pair⟩
    · obtain ⟨i₀, hi₀, rfl⟩ := (full α i).mp hi
      obtain_dep ⟨t, tag⟩ := (kp_pair_l (ZF.modelsKP ZM)).total p i₀
      exact (full A x).mpr ⟨t, (abc.read t).mpr (Or.inr ⟨i₀, hi₀, tag⟩),
        kpair_unique_l N ZN.1 (image_kpair_l e full tag) pair⟩

private theoremₛ bl_row_inst_image_l {m A Q X o p w f t : M.Domain}
    (ne : o ≠ p) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) w m A)
    (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) f Q X) (tf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) t m X)
    (inst : Ep_inst_d o p w f t) : Ep_inst_d (e o) (e p) (e w) (e f) (e t) := by
  have entry := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP ZM)) ZN.1
  have read (i x : M.Domain) (ix : Rd_entry_d i x t) :
      ∃ a, Rd_entry_d (e i) a (e w) ∧ Ep_read_d (e o) (e p) (e f) a (e x) := by
    obtain_dep ⟨a, ia, hx⟩ := (inst i x).mp ix
    refine ⟨e a, (entry i a w).mp ia, ?_⟩
    rcases hx with same | ⟨j, tag, jx⟩
    · exact Or.inl (image_kpair_l e full same)
    · exact Or.inr ⟨e j, image_kpair_l e full tag, (entry j x f).mp jx⟩
  have wf := image_function_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) e inj full word
  have fn := image_function_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) e inj full ff
  have readUnique {a y z : N.Domain} (hy : Ep_read_d (e o) (e p) (e f) a y)
      (hz : Ep_read_d (e o) (e p) (e f) a z) : y = z := by
    rcases hy with hy | ⟨j, jy, vy⟩ <;> rcases hz with hz | ⟨k, kz, vz⟩
    · exact (kpair_injective_l N hy hz).2
    · exact (ne (inj (kpair_injective_l N hy kz).1)).elim
    · exact (ne (inj (kpair_injective_l N hz jy).1)).elim
    · obtain rfl := (kpair_injective_l N jy kz).2
      exact fn.1.2 j y z vy vz
  intro i x
  constructor
  · intro ix
    obtain_dep ⟨j, y, jy, rfl, rfl⟩ := (image_entries_l e full tf.1.1 i x).mp ix
    exact read j y jy
  · rintro ⟨a, ia, ax⟩
    obtain_dep ⟨j, b, jb, rfl, rfl⟩ := (image_entries_l e full word.1.1 i a).mp ia
    obtain_dep ⟨y, _, jy⟩ := tf.2.2 j (word.input_mem_of_pairMember jb)
    obtain_dep ⟨c, jc, cy⟩ := read j y jy
    have eq := wf.1.2 (e j) c (e b) jc ((entry j b w).mp jb)
    have same := readUnique (eq ▸ cy) ax
    exact same ▸ (entry j y t).mp jy

private theoremₛ bl_row_wsk_value_image_l {ω c X R B a i n s : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (src : Smdl_d (kp_pair_l (ZF.modelsKP ZM)) c X R)
    (point : M.mem B X) {l F r : M.Domain} (form : Sformula_d (kp_pair_l (ZF.modelsKP ZM)) ω a l F r)
    (iω : M.mem i ω) (nω : M.mem n ω) (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) s n X)
    {x : M.Domain} (hx : Wsk_value_d (kp_pair_l (ZF.modelsKP ZM)) ω c X B a i s x) :
    Wsk_value_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e c) (e X) (e B) (e a) (e i) (e s) (e x) := by
  have wit (y : M.Domain) (hy : M.mem y X) := image_ssk_wit_l e inj full ZM ZN hw hw' src point form iω nω sf hy
  have unique (y : M.Domain) : Wsk_unique_d (kp_pair_l (ZF.modelsKP ZM)) ω c X B a i s y ↔
      Wsk_unique_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e c) (e X) (e B) (e a) (e i) (e s) (e y) := by
    constructor
    · intro h
      refine ⟨(image_member_l e inj full).mpr h.1, (wit y h.1).mp h.2.1, ?_⟩
      intro z hz ht
      obtain ⟨w, hwX, rfl⟩ := (full X z).mp hz
      exact congrArg e (h.2.2 w hwX ((wit w hwX).mpr ht))
    · intro h
      have hy := (image_member_l e inj full).mp h.1
      exact ⟨hy, (wit y hy).mpr h.2.1,
        fun z hz ht => inj (h.2.2 (e z) ((image_member_l e inj full).mpr hz) ((wit z hz).mp ht))⟩
  rcases hx with hx | ⟨none, eq⟩
  · exact Or.inl ((unique x).mp hx)
  · refine Or.inr ⟨?_, congrArg e eq⟩
    rintro ⟨y, hy⟩
    obtain ⟨z, _, rfl⟩ := (full X y).mp hy.1
    exact none ⟨z, (unique z).mpr hy⟩

/-- Both readings give the value of the actual word under the actual assignment.
The finite instantiation supplies the same parameter graph in the two sources. -/
theoremₛ bl_row_eval_common_l {ω c X R B α B₀ A o p l w a i len F r m Q f : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (src : Smdl_d (kp_pair_l (ZF.modelsKP ZM)) c X R) (point : M.mem B X)
    (abc : Ep_alphabet_d α B₀ A o p) (sub : M.MemberSubset B₀ X)
    (label : KPair_d M l a i) (iω : M.mem i ω) (form : Sformula_d (kp_pair_l (ZF.modelsKP ZM)) ω a len F r)
    (mω : M.mem m ω) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) w m A)
    (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) f Q X) (covers : Bl_covers_d p w f) :
    ∃ x, Ep_eval_d (kp_pair_l (ZF.modelsKP ZM)) ω c X B o p l w f x ∧
      Ep_eval_d (kp_pair_l (ZF.modelsKP ZN)) (e ω) (e c) (e X) (e B) (e o) (e p) (e l) (e w) (e f) (e x) := by
  obtain_dep ⟨t, tf, inst⟩ := Ep_inst_d.exists_l ZM abc sub word ff (by
    intro j b k jb bk
    obtain_dep ⟨y, ky⟩ := covers k ⟨j, b, jb, bk⟩
    exact ff.input_mem_of_pairMember ky)
  obtain_dep ⟨q, pair⟩ := ((kp_pair_l (ZF.modelsKP ZM))).total l t
  obtain_dep ⟨x, _, value⟩ := wsk_value_total_l (kp_pair_l (ZF.modelsKP ZM)) (ω := ω) (c := c) (a := a) (i := i) (s := t) point
  have moved := bl_row_wsk_value_image_l ZM ZN e inj full hw hw' src point form iω mω tf value
  have tf' := image_function_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) e inj full tf
  exact ⟨x, ⟨t, q, tf.1.1, inst, pair, (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP ZM)) label pair).mpr value⟩,
    ⟨e t, e q, tf'.1.1, bl_row_inst_image_l ZM ZN e inj full abc.distinct word ff tf inst,
      image_kpair_l e full pair, (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP ZN))
        (image_kpair_l e full label) (image_kpair_l e full pair)).mpr moved⟩⟩

end YesMetaZFC.SetTheory.Internal
