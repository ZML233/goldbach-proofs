import Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalFiniteFormula.ActiveRestrictedWitness

/-! # 原三元扩张子原子在有限界上的取值列

Mitchell–Steel 定义 2.0.3 中的有限界在背景模型自己的自然数上枚举。
原子的任一参数槽可取量词变量或固定源参数。前者读同一枚举图，后者
产生一个实际常值图。被动有界式核验图的全部边及每行的总性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

inductive MomegaAtomSlot where
  | point
  | parameter

def MomegaAtomSlot.value (s : MomegaAtomSlot) {T : Type u} (x p : T) : T :=
  match s with
  | .point => x
  | .parameter => p

variable (ext : Extensional M) in
private set_predicate Momega_constant_column_d / momega_constant_column_m (n p g) in M using ext :=
  ⟪(∀ q ∈ g, ∃ i ∈ n, kpair0_sat_l(q, i, p)) ∧
    ∀ i ∈ n, rd_entry0_sat_l(i, p, g)⟫

def MomegaAtomSlot.column (s : MomegaAtomSlot) (n e p g : M.Domain) : Prop :=
  match s with
  | .point => g = e
  | .parameter => Momega_constant_column_d n p g

noncomputable def MomegaAtomSlot.columnFormula {d} (s : MomegaAtomSlot)
    (n e p g : Term d) : Formula 1 d :=
  match s with
  | .point => Formula.extensionalEq g e
  | .parameter => momega_constant_column_m n p g

theoremₛ MomegaAtomSlot.column_delta_l {d} (s : MomegaAtomSlot) (n e p g : Term d) :
    (s.columnFormula n e p g).IsDelta0 := by
  cases s with
  | point => exact .atom ..
  | parameter =>
    exact .conj (.forallMem _ (.existsMem _ (kpair0_delta_l ..)))
      (.forallMem _ (rd_entry0_delta_l ..))

theoremₛ MomegaAtomSlot.column_closed_l {d} (s : MomegaAtomSlot) (n e p g : Term d)
    (hn : n.freeSupport = []) (he : e.freeSupport = []) (hp : p.freeSupport = [])
    (hg : g.freeSupport = []) : (s.columnFormula n e p g).FreeClosed := by
  cases s with
  | point => exact (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨hg, he⟩
  | parameter => exact momega_constant_column_m_freeClosed _ _ _ hn hp hg

theoremₛ MomegaAtomSlot.column_sat_l {d} (s : MomegaAtomSlot) (ext : Extensional M)
    (ρ : Env M d) (n e p g : Term d) :
    Formula.satisfies ρ (s.columnFormula n e p g) ↔
      s.column (n.eval ρ) (e.eval ρ) (p.eval ρ) (g.eval ρ) := by
  cases s with
  | point => exact Formula.satisfies_extensionalEq_iff_eq ext ρ g e
  | parameter => exact momega_constant_column_sat_l ext ρ n p g

/-- 被动列检查给出一个总函数和每个原枚举行上的准确语法槽。 -/
theoremₛ MomegaAtomSlot.column_rows_l (s : MomegaAtomSlot) {n G e p g X : M.Domain}
    (sub : M.MemberSubset G X) (pX : M.mem p X) (enumerates : Fn0_d n G e)
    (col : s.column n e p g) : Fn0_d n X g ∧
      ∀ i x, Rd_entry_d i x e → Rd_entry_d i (s.value x p) g := by
  cases s with
  | point =>
    change g = e at col
    subst g
    exact ⟨enumerates.mono_target_l sub, fun _ _ edge => edge⟩
  | parameter =>
    change Momega_constant_column_d n p g at col
    have value : ∀ i x, Rd_entry_d i x g → x = p := by
      rintro i x ⟨q, tag, hq⟩
      obtain ⟨j, _, original⟩ := col.1 q hq
      exact (kpair_injective_l M tag original).2
    refine ⟨⟨?_, fun i hi => ⟨p, pX, col.2 i hi⟩, ?_⟩,
      fun i _ edge => col.2 i (enumerates.bound_l edge).1⟩
    · intro q hq
      obtain ⟨i, hi, tag⟩ := col.1 q hq
      exact ⟨i, hi, p, pX, tag⟩
    · intro i _ x _ y _ ix iy
      exact (value i x ix).trans (value i y iy).symm

/-- 从内部有限界的原枚举生成该槽的实际图，并把图放回同一个层。 -/
theoremₛ MomegaAtomSlot.column_exists_l (s : MomegaAtomSlot) (Z : M.Models ZF)
    {ω X n e p : M.Domain} (hw : M.IsOmega ω) (cl : Rd_closed_d X)
    (hn : M.mem n ω) (eX : M.mem e X) (pX : M.mem p X) :
    ∃ g, M.mem g X ∧ s.column n e p g := by
  cases s with
  | point => exact ⟨e, eX, rfl⟩
  | parameter =>
    let I := kp_pair_l (ZF.modelsKP Z)
    obtainₛ g, fn, graph := ⟪n ↦ p⟫ using I via pX
    refine ⟨g, rd_finite_seq_mem_l Z hw cl pX hn fn, ?_⟩
    change Momega_constant_column_d n p g
    refine ⟨?_, fun i hi => (graph i p).mpr ⟨hi, rfl⟩⟩
    intro q hq
    obtain ⟨i, x, tag⟩ := fn.1.1 q hq
    have edge : Rd_entry_d i x g := ⟨q, tag, hq⟩
    obtain ⟨hi, rfl⟩ := (graph i x).mp edge
    exact ⟨i, hi, tag⟩

end YesMetaZFC.SetTheory.InnerModel
