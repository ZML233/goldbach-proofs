import Conjectures.YesMetaSetTheory.SharpEmLimitSupportFromNormalMeasure.BlueprintLongDecode
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintStretchMap

/-! # 实际编码词的逐槽后继 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Bl_successor_letter_d / bl_successor_letter_m (o p a b) in M :=
  ⟪(a = b ∧ ∃ x, KPair_d(a, o, x)) ∨
    (∃ i j, KPair_d(a, p, i) ∧ KPair_d(b, p, j) ∧ Formula.satisfies_isSuccessor_iff(j, i))⟫

/-- 两个实际词在同一组槽位取值。基集标签保持，序数标签逐槽取后继。 -/
set_predicate Bl_successor_word_d / bl_successor_word_m (o p w v) in M :=
  ⟪(∀ i a, Rd_entry_d(i, a, w) → ∃ b, Rd_entry_d(i, b, v) ∧ Bl_successor_letter_d(o, p, a, b)) ∧
    (∀ i b, Rd_entry_d(i, b, v) → ∃ a, Rd_entry_d(i, a, w) ∧ Bl_successor_letter_d(o, p, a, b))⟫

set_predicate Bl_successor_row_d / bl_successor_row_m (o p a b) in M :=
  ⟪∃ l w v, KPair_d(a, l, w) ∧ KPair_d(b, l, v) ∧ Bl_successor_word_d(o, p, w, v)⟫

variable {α B₀ A o p : M.Domain}

include Z in
private theoremₛ bl_successor_letter_unique_l (ne : o ≠ p) {a b b' : M.Domain}
    (left : Bl_successor_letter_d o p a b) (right : Bl_successor_letter_d o p a b') : b = b' := by
  rcases left with ⟨ab, x, ax⟩ | ⟨i, j, ai, bj, next⟩
  · rcases right with ⟨ab', _, _⟩ | ⟨i, j, ai, _, _⟩
    · exact (Z.1.eq_of_same_members a b ab).symm.trans (Z.1.eq_of_same_members a b' ab')
    · exact (ne (kpair_injective_l M ax ai).1).elim
  · rcases right with ⟨_, x, ax⟩ | ⟨i', j', ai', b'j', next'⟩
    · exact (ne (kpair_injective_l M ax ai).1).elim
    · obtain rfl := (kpair_injective_l M ai ai').2
      obtain rfl := Structure.SuccessorOf.eq Z.1 next next'
      exact (kp_pair_l (ZF.modelsKP Z)).unique bj b'j'

/-- 在对象模型内逐槽生成一个真实的后继词。 -/
theoremₛ bl_successor_word_exists_l {ω W : M.Domain} (abc : Ep_alphabet_d α B₀ A o p)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A W) (s : (({i : M.Domain // M.mem i α})) → (({i : M.Domain // M.mem i α})))
    (next : ∀ i, M.SuccessorOf (s i).val i.val) {w : M.Domain} (wW : M.mem w W) :
    ∃ v, M.mem v W ∧ Bl_successor_word_d o p w v := by
  obtain_dep ⟨n, nω, word⟩ := (words w).mp wW
  obtainₛ v, vf, read := ⟪i ∈ n ↦ b ∈ A | ∃ a, Rd_entry_d(i, a, w) ∧
    Bl_successor_letter_d(o, p, a, b)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨a, aA, atA⟩ := word.2.2 i hi
    rcases (abc.read a).mp aA with ⟨b, _, ab⟩ | ⟨k, kα, ak⟩
    · exact ⟨a, a, atA, Or.inl ⟨fun _ => Iff.rfl, b, ab⟩⟩
    · let k₀ : ({i : M.Domain // M.mem i α}) := ⟨k, kα⟩
      obtain_dep ⟨b, bsk⟩ := (kp_pair_l (ZF.modelsKP Z)).total p (s k₀).val
      exact ⟨b, a, atA, Or.inr ⟨k, (s k₀).val, ak, bsk, next k₀⟩⟩
  case unique =>
    intro i _ b b' left right
    obtain_dep ⟨a, atA, ab⟩ := left
    obtain_dep ⟨a', atA', ab'⟩ := right
    obtain rfl := word.1.2 i a a' atA atA'
    exact bl_successor_letter_unique_l Z abc.distinct ab ab'
  case bound =>
    intro i b _ row
    obtain_dep ⟨a, atA, move⟩ := row
    have aA := word.output_mem_of_pairMember atA
    rcases move with ⟨same, _, _⟩ | ⟨k, j, ak, bj, step⟩
    · exact (Z.1.eq_of_same_members a b same) ▸ aA
    · rcases (abc.read a).mp aA with ⟨x, _, ax⟩ | ⟨k', kα, ak'⟩
      · exact (abc.distinct (kpair_injective_l M ax ak).1).elim
      · have eqIndex := (kpair_injective_l M ak' ak).2
        let k₀ : ({i : M.Domain // M.mem i α}) := ⟨k, eqIndex ▸ kα⟩
        have eq : (s k₀).val = j := Structure.SuccessorOf.eq Z.1 (next k₀) step
        exact (abc.read b).mpr (Or.inr ⟨j, eq ▸ (s k₀).property, bj⟩)
  refine ⟨v, (words v).mpr ⟨n, nω, vf⟩, ?_, ?_⟩
  · intro i a atA
    obtain_dep ⟨b, _, atB⟩ := vf.2.2 i (word.input_mem_of_pairMember atA)
    obtain_dep ⟨a', atA', move⟩ := ((read i b).mp atB).2
    exact ⟨b, atB, (word.1.2 i a' a atA' atA) ▸ move⟩
  · intro i b atB
    obtain_dep ⟨a, atA, move⟩ := ((read i b).mp atB).2
    exact ⟨a, atA, move⟩

private theoremₛ bl_successor_word_index_l {n w : M.Domain}
    (abc : Ep_alphabet_d α B₀ A o p) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w n A)
    {i a k : M.Domain} (atA : Rd_entry_d i a w) (tag : KPair_d M a p k) : M.mem k α := by
  rcases (abc.read a).mp (word.output_mem_of_pairMember atA) with ⟨x, _, ax⟩ | ⟨j, jα, aj⟩
  · exact (abc.distinct (kpair_injective_l M ax tag).1).elim
  · exact (kpair_injective_l M aj tag).2 ▸ jα

include Z in
private theoremₛ bl_successor_uses_l {w v : M.Domain} (ne : o ≠ p)
    (move : Bl_successor_word_d o p w v) {i j : M.Domain} (next : M.SuccessorOf j i)
    (used : Bl_uses_d p w i) : Bl_uses_d p v j := by
  obtain_dep ⟨k, a, atA, ai⟩ := used
  obtain_dep ⟨b, atB, shifted⟩ := move.1 k a atA
  rcases shifted with ⟨_, x, ax⟩ | ⟨i', j', ai', bj', step⟩
  · exact (ne (kpair_injective_l M ax ai).1).elim
  · have same := (kpair_injective_l M ai ai').2
    have step' : M.SuccessorOf j' i := same.symm ▸ step
    exact ⟨k, b, atB, (Structure.SuccessorOf.eq Z.1 step' next) ▸ bj'⟩

private theoremₛ bl_successor_assignment_pull_l {f Q H : M.Domain}
    (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q H) :
    ∃ D g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g D H ∧
      ∀ i x, Rd_entry_d i x g ↔ M.mem i α ∧
        ∃ j, M.SuccessorOf j i ∧ Rd_entry_d j x f := by
  obtainₛ D, dom := ⟪i ∈ α | ∃ j ∈ Q, Formula.satisfies_isSuccessor_iff(j, i)⟫
  obtainₛ g, gf, read := ⟪i ∈ D ↦ x ∈ H | ∃ j, Formula.satisfies_isSuccessor_iff(j, i) ∧
    Rd_entry_d(j, x, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨j, jQ, ji⟩ := ((dom i).mp hi).2
    obtain_dep ⟨x, _, jx⟩ := ff.2.2 j jQ
    exact ⟨x, j, ji, jx⟩
  case unique =>
    intro i _ x y hx hy
    obtain_dep ⟨j, ji, jx⟩ := hx
    obtain_dep ⟨k, ki, ky⟩ := hy
    have same := Structure.SuccessorOf.eq Z.1 ji ki
    exact ff.1.2 j x y jx (same.symm ▸ ky)
  case bound =>
    intro i x _ hx
    obtain_dep ⟨_, _, jx⟩ := hx
    exact ff.output_mem_of_pairMember jx
  refine ⟨D, g, gf, fun i x => (read i x).trans ?_⟩
  exact ⟨fun h => ⟨((dom i).mp h.1).1, h.2⟩,
    fun ⟨iα, j, ji, jx⟩ => ⟨(dom i).mpr ⟨iα, j, ff.input_mem_of_pairMember jx, ji⟩, j, ji, jx⟩⟩

include Z in
private theoremₛ bl_successor_letter_read_l (ne : o ≠ p)
    {a b f g x : M.Domain}
    (pull : ∀ i x, Rd_entry_d i x g ↔ M.mem i α ∧
      ∃ j, M.SuccessorOf j i ∧ Rd_entry_d j x f)
    (inside : ∀ i, KPair_d M a p i → M.mem i α)
    (move : Bl_successor_letter_d o p a b) :
    Ep_read_d o p g a x ↔ Ep_read_d o p f b x := by
  rcases move with ⟨same, u, au⟩ | ⟨i, j, ai, bj, step⟩
  · have eq : a = b := Z.1.eq_of_same_members a b same
    subst b
    constructor
    · rintro (same | ⟨_, ap, _⟩)
      · exact Or.inl same
      · exact (ne (kpair_injective_l M au ap).1).elim
    · rintro (same | ⟨_, ap, _⟩)
      · exact Or.inl same
      · exact (ne (kpair_injective_l M au ap).1).elim
  · constructor
    · rintro (ao | ⟨i', ai', i'x⟩)
      · exact (ne (kpair_injective_l M ao ai).1).elim
      · have same := (kpair_injective_l M ai ai').2
        obtain_dep ⟨_, j', step', j'x⟩ := (pull i x).mp (same.symm ▸ i'x)
        exact Or.inr ⟨j, bj, (Structure.SuccessorOf.eq Z.1 step' step) ▸ j'x⟩
    · rintro (bo | ⟨j', bj', j'x⟩)
      · exact (ne (kpair_injective_l M bo bj).1).elim
      · have same := (kpair_injective_l M bj bj').2
        exact Or.inr ⟨i, ai, (pull i x).mpr ⟨inside i ai, j, step, same.symm ▸ j'x⟩⟩

section Read
variable {ω c X B T K H l w v n : M.Domain}

/-- 对任意实际后继词，原词的解码项改名后读取同一标签的新行。 -/
theoremₛ Bl_row_read_d.successor_l
    (abc : Ep_alphabet_d α B₀ A o p) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w n A)
    (functional : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) K)
    (s : (({i : M.Domain // M.mem i α})) → (({i : M.Domain // M.mem i α}))) (next : ∀ i, M.SuccessorOf (s i).val i.val)
    (move : Bl_successor_word_d o p w v) {t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)}
    (row : Bl_row_read_d Z ω c X B α T K H o p l w t) :
    Bl_row_read_d Z ω c X B α T K H o p l v (bl_rename_m Z s t) := by
  have nameMem {i a k : M.Domain} (ia : Rd_entry_d i a w) (ak : KPair_d M a p k) : M.mem k α :=
    bl_successor_word_index_l Z abc word ia ak
  have useMove (i : ({i : M.Domain // M.mem i α})) (hit : Bl_uses_d p w i.val) : Bl_uses_d p v (s i).val :=
    bl_successor_uses_l Z abc.distinct move (next i) hit
  obtainₛ d, _rel, read := ⟪i, j ∈ α | (∀ x, x ∈ i ↔ x ∈ j) ∧ Bl_uses_d(p, w, i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have originalUses : Bl_covers_d p w d := by
    intro k hk
    obtain_dep ⟨i, a, atA, ak⟩ := hk
    have hα := nameMem atA ak
    exact ⟨k, (read k k).mpr ⟨hα, hα, fun _ => Iff.rfl, i, a, atA, ak⟩⟩
  have coversShift {f : M.Domain} (cover : Bl_covers_d p v f) :
      ∀ a, a ∈ (bl_rename_m Z s t).ord_support → ∃ y, Rd_entry_d a.val y f := by
    have readSupport (a : ({i : M.Domain // M.mem i α})) (ha : a ∈ t.ord_support) : Bl_uses_d p w a.val := by
      obtain ⟨y, dy⟩ := row.covers originalUses a ha
      exact ((read a.val y).mp dy).2.2.2
    have readImage (r : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) (used : ∀ i, i ∈ r.ord_support → Bl_uses_d p w i.val) :
        ∀ a, a ∈ (bl_rename_m Z s r).ord_support → ∃ y, Rd_entry_d a.val y f := by
      induction r with
      | gen g =>
        cases g with
        | inl b =>
          intro a ha
          change a ∈ [] at ha
          cases ha
        | inr i =>
          intro a ha
          change a ∈ [s i] at ha
          obtain rfl := List.mem_singleton.mp ha
          exact cover _ (useMove i (used i (List.mem_singleton.mpr rfl)))
      | app label len ts ih =>
        intro a ha
        change a ∈ (List.ofFn fun i => (bl_rename_m Z s (ts i)).ord_support).flatten at ha
        obtain ⟨_, lists, ha⟩ := List.mem_flatten.mp ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp lists
        refine ih i (fun b hb => used b ?_) a ha
        exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hb⟩
    exact readImage t readSupport
  refine ⟨coversShift, ?_⟩
  intro f Q ff cover e bc oc x run
  obtain_dep ⟨D, g, gf, pull⟩ := bl_successor_assignment_pull_l Z (α := α) ff
  have pullCover : Bl_covers_d p w g := by
    intro k hk
    obtain_dep ⟨i, a, atA, ak⟩ := hk
    let k₀ : ({i : M.Domain // M.mem i α}) := ⟨k, nameMem atA ak⟩
    obtain_dep ⟨y, fy⟩ := cover _ (useMove k₀ ⟨i, a, atA, ak⟩)
    exact ⟨y, (pull k y).mpr ⟨k₀.property, (s k₀).val, next k₀, fy⟩⟩
  obtain_dep ⟨u, a, rel, inst, labeled, choice⟩ := run
  have inst' : Ep_inst_d o p w g u := by
    intro i y
    refine (inst i y).trans ⟨?_, ?_⟩
    · rintro ⟨b, atB, by₀⟩
      obtain_dep ⟨a, atA, ab⟩ := move.2 i b atB
      exact ⟨a, atA, (bl_successor_letter_read_l Z abc.distinct pull (fun _ ak => nameMem atA ak) ab).mpr by₀⟩
    · rintro ⟨a, atA, ay⟩
      obtain_dep ⟨b, atB, ab⟩ := move.1 i a atA
      exact ⟨b, atB, (bl_successor_letter_read_l Z abc.distinct pull (fun _ ak => nameMem atA ak) ab).mp ay⟩
  apply (st_eval_rename_l (kp_pair_l (ZF.modelsKP Z)) Z.1 functional (Sum.map id s) e t x).mpr
  apply row.value gf pullCover (e ∘ Sum.map id s) bc _ ⟨u, a, rel, inst', labeled, choice⟩
  intro i y gy
  obtain_dep ⟨_, j, step, fy⟩ := (pull i.val y).mp gy
  exact oc (s i) y ((Structure.SuccessorOf.eq Z.1 step (next i)) ▸ fy)

end Read
end YesMetaZFC.SetTheory.Internal
