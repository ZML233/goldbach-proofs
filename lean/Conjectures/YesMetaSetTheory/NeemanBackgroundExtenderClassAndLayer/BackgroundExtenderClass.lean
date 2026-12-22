import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClass

/-! # Neeman §3 的背景扩张子类

未停止的构造以共尾的集合初段给出同一条 Jensen 索引的扩张子序列。
先从这些初段定义类谓词，再证明在任何较早高度恢复的正是原行。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Neeman
open Definitional.Project Internal Stacking
universe u
variable {M : Structure.{u}} {n : Nat}

/-- `F` 以背景构造的高度查询原被动扩张子序列。索引以下的整行
    按照原构造中的三元组保留。 -/
structure Neeman_extender_prefixes_d (F : BinarySchema n) (ρ : Env M n) : Prop where
  cofinal : ∀ a : M.Domain, M.IsOrdinal a →
    ∃ b E, M.IsOrdinal b ∧ M.mem a b ∧ F.denote ρ b E
  indexed : ∀ {b E : M.Domain}, M.IsOrdinal b → F.denote ρ b E → Je_seq_indexed_d E
  restriction : ∀ {a b A B : M.Domain}, M.IsOrdinal a → M.IsOrdinal b →
    F.denote ρ a A → F.denote ρ b B → M.MemberSubset a b → Je_seq_passive_cut_d B a A

private def neeman_extender_parameters_m (i : Fin n) : Term (n + 3) :=
  .bound ⟨i.val + 3, by omega⟩

/-- 类序列谓词说某个实际背景初段中出现这条编码行。 -/
noncomputable def neeman_extender_class_s (F : BinarySchema n) : UnarySchema n :=
  let e : Fin n → Term (n + 3) := neeman_extender_parameters_m
  let q : Formula 1 (n + 1) := .existsE (.existsE
    (.conj (KP.ord0_m (.bound 1))
      (.conj (binary_pred_m F e (.bound 1) .newest) (.mem (.bound 2) .newest))))
  let closed : q.FreeClosed :=
    ⟨KP.ord0_m_freeClosed _ rfl, binary_pred_closed_l F e _ _ (fun _ => rfl) rfl rfl,
      ⟨rfl, rfl⟩⟩
  ⟨closedₛ[closed] q⟩

theoremₛ neeman_extender_class_sat_l (k : M.Models KP) (F : BinarySchema n)
    (ρ : Env M n) (p : M.Domain) :
    (neeman_extender_class_s F).denote ρ p ↔
      ∃ b E, M.IsOrdinal b ∧ F.denote ρ b E ∧ M.mem p E := by
  simp only [neeman_extender_class_s, schema_read, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, KP.ord0_sat_l k,
    binary_pred_sat_l, neeman_extender_parameters_m] <;> rfl

namespace Neeman_extender_prefixes_d
variable {F : BinarySchema n} {ρ : Env M n}

/-- 无论一条类序列记录来自哪个见证层，只要其索引小于指定高度，
    这条记录就已在指定高度的原序列中。 -/
theoremₛ read_prefix_l (family : Neeman_extender_prefixes_d F ρ) (k : M.Models KP)
    {a A : M.Domain} (oa : M.IsOrdinal a) (hA : F.denote ρ a A) (p : M.Domain) :
    M.mem p A ↔ (neeman_extender_class_s F).denote ρ p ∧ Je_seq_index_below_d p a := by
  constructor
  · intro hp
    have same := family.restriction oa oa hA hA (fun _ hi => hi)
    exact ⟨(neeman_extender_class_sat_l k F ρ p).mpr ⟨a, A, oa, hA, hp⟩, ((same p).mp hp).2⟩
  · rintro ⟨inClass, below⟩
    obtain ⟨b, B, ob, hB, hp⟩ := (neeman_extender_class_sat_l k F ρ p).mp inClass
    have pull (ab : M.MemberSubset a b) : M.mem p A :=
      (family.restriction oa ob hA hB ab p).mpr ⟨hp, below⟩
    rcases KP.ordinal_trichotomy_l k oa ob with eq | ab | ba
    · exact pull (fun i hi => eq ▸ hi)
    · exact pull (ob.transitive a ab)
    · exact ((family.restriction ob oa hB hA (oa.transitive b ba) p).mp hp).1

/-- 在原见证层内部筛选出指定高度的被动截取。所得集合恰是类序列的
    截取，所以从任何较高原层出发都会得到同一集合。 -/
theoremₛ passive_cut_l (family : Neeman_extender_prefixes_d F ρ) (Z : M.Models ZF)
    {η b E : M.Domain} (ob : M.IsOrdinal b) (hE : F.denote ρ b E)
    (sub : M.MemberSubset η b) :
    ∃ P, Je_seq_passive_cut_d E η P ∧
      ∀ p, M.mem p P ↔ (neeman_extender_class_s F).denote ρ p ∧ Je_seq_index_below_d p η := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtainₛ P, cut := ⟪p ∈ E | Je_seq_index_below_d(p, η)⟫ using I
  refine ⟨P, cut, fun p => (cut p).trans (and_congr_left fun below => ?_)⟩
  have inB : Je_seq_index_below_d p b := by
    obtain_dep ⟨i, hi, x, y, h⟩ := below
    exact ⟨i, sub i hi, x, y, h⟩
  exact (family.read_prefix_l k ob hE p).trans (and_iff_left inB)

/-- 截到高度 η 的后继时保留 η 上的原行。原索引从代码的唯一解码
    确定，故可以直接用同一个三元组区分被动与含顶层的截取。 -/
theoremₛ successor_cut_l (family : Neeman_extender_prefixes_d F ρ) (Z : M.Models ZF)
    {η : M.Domain} (oη : M.IsOrdinal η) :
    ∃ s b E P, M.SuccessorOf s η ∧ M.IsOrdinal b ∧ M.mem s b ∧ F.denote ρ b E ∧
      Je_seq_passive_cut_d E s P ∧
      ∀ i x y p, Rd_triple_d p i x y →
        (M.mem p P ↔ (neeman_extender_class_s F).denote ρ p ∧ (M.mem i η ∨ i = η)) := by
  obtain ⟨s, os, hs⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oη
  obtain ⟨b, E, ob, sb, hE⟩ := family.cofinal s os
  obtain ⟨P, cut, read⟩ := family.passive_cut_l Z ob hE (ob.transitive s sb)
  refine ⟨s, b, E, P, hs, ob, sb, hE, cut, fun i x y p row =>
    (read p).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · rintro ⟨j, js, x', y', row'⟩
    have ji := (Rd_triple_d.unique_l row row').1
    have hi : M.mem i s := ji.symm ▸ js
    exact ((hs i).mp hi).elim Or.inl (fun h => Or.inr (Z.1.eq_of_same_members i η h))
  · intro hi
    have hi' : M.mem i s := (hs i).mpr (hi.elim Or.inl (fun h => Or.inr (h ▸ fun _ => Iff.rfl)))
    exact ⟨i, hi', x, y, row⟩

end Neeman_extender_prefixes_d
end YesMetaZFC.SetTheory.InnerModel.Neeman
