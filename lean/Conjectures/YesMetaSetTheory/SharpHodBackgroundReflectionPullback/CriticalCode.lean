import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.Existence
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.NatPacketRoundtrip
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.AxiomEncode

/-! # HOD 临界序列的公式真值码

用原公式的自然数数据包记录公式与临界序列的有限坐标。每次同时平移坐标，
同一个自然数子集继续读取该赋值的真值。这里的自然数在宿主一侧解释。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 深度由实际坐标表的长度给出。 -/
structure HodCriticalQuery where
  indices : List Nat
  formula : Formula 1 indices.length
  closed : formula.FreeClosed

namespace HodCriticalQuery

noncomputable def encode (q : HodCriticalQuery) : Nat :=
  NatPacket.encode (.node 0 [ProjectEncode.formula q.formula,
    .node 0 (q.indices.map NatPacket.leaf)])

private noncomputable def readTree : NatPacket.Tree → Option HodCriticalQuery
  | .node 0 [body, .node 0 coordinates] => do
      let indices ← coordinates.mapM NatPacket.scalar
      let φ ← ProjectDecode.formula indices.length body
      if h : φ.FreeClosed then some ⟨indices, φ, h⟩ else none
  | _ => none

noncomputable def decode (code : Nat) : Option HodCriticalQuery :=
  (NatPacket.decode code).bind readTree

private theorem read_indices_l (xs : List Nat) :
    (xs.map NatPacket.leaf).mapM NatPacket.scalar = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, NatPacket.scalar, NatPacket.leaf, ih]

theorem decode_encode_l (q : HodCriticalQuery) : decode q.encode = some q := by
  cases q with
  | mk indices φ closed =>
    simp only [decode, encode, NatPacket.decode_encode, Option.bind_some, readTree]
    rw [read_indices_l]
    change (ProjectDecode.formula indices.length (ProjectEncode.formula φ)).bind
      (fun p => if hp : p.FreeClosed then some (HodCriticalQuery.mk indices p hp) else none) =
        some (HodCriticalQuery.mk indices φ closed)
    rw [ProjectEncode.formula_roundtrip φ closed]
    change (if hp : φ.FreeClosed then some (HodCriticalQuery.mk indices φ hp) else none) = _
    simp [closed]

def truth (q : HodCriticalQuery) {H : Structure.{u}} (s : Nat → H.Domain) (offset : Nat) : Prop :=
  Formula.satisfies ⟨fun i => s (q.indices.get i + offset), fun _ => s 0⟩ q.formula

end HodCriticalQuery

/-- 由同一个背景嵌入和 HOD 识别构造实际自嵌入及其临界序列的宿主自然数子集。
    同一个子集读回任意同步平移后的有限公式真值。 -/
theorem sharp4HOD_critical_real_l (Z : M.Models ZF) (W : N.Models ZF)
    (wf : WellFounded M.mem)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (identify : N.Domain → M.Domain)
    (classImage : ∀ x : M.Domain, Hod_d (M := M) x ↔
      ∃ y : N.Domain, Hod_d (M := N) y ∧ identify y = x)
    (membership : ∀ x y : N.Domain, Hod_d (M := N) x → Hod_d (M := N) y →
      (N.mem x y ↔ M.mem (identify x) (identify y)))
    {κ : M.Domain} (ordinal : M.IsOrdinal κ) (moved : identify (f κ) ≠ κ) :
    ∃ j : (hod_model_l Z).Domain → (hod_model_l Z).Domain,
      Pe_d j ∧ Function.Injective j ∧ (∀ x, (j x).val = identify (f x.val)) ∧
      ∃ s : Nat → (hod_model_l Z).Domain,
      (∀ b : (hod_model_l Z).Domain, M.mem b.val (s 0).val → j b = b) ∧
      (∀ n, M.IsOrdinal (s n).val) ∧ (∀ n, s (n + 1) = j (s n)) ∧
      (∀ m n, m < n → M.mem (s m).val (s n).val) ∧
      ∃ r : Nat → Prop,
        (∀ q : HodCriticalQuery, ∀ k, r q.encode ↔ q.truth s k) ∧
        ∀ n, r n ↔ ∃ q : HodCriticalQuery, HodCriticalQuery.decode n = some q ∧ q.truth s 0 := by
  obtain ⟨j, jElem, inj, image, a, ha, _, move⟩ :=
    sharp4HOD_self_embedding_l Z W f elem identify classImage membership ordinal moved
  obtain ⟨s, fixed, ordinalSeq, next, increasing, shift⟩ :=
    sharp4HOD_critical_sequence_l Z wf jElem ⟨a, ha.symm ▸ ordinal, move⟩
  let r (n : Nat) := ∃ q : HodCriticalQuery, HodCriticalQuery.decode n = some q ∧ q.truth s 0
  refine ⟨j, jElem, inj, image, s, fixed, ordinalSeq, next, increasing, r, ?_, fun _ => Iff.rfl⟩
  intro q k
  have first : r q.encode ↔ q.truth s 0 := by
    constructor
    · rintro ⟨p, hp, truth⟩
      rw [q.decode_encode_l] at hp
      exact (Option.some.inj hp).symm ▸ truth
    · exact fun h => ⟨q, q.decode_encode_l, h⟩
  apply first.trans
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    exact ih.trans (shift q.formula q.closed (fun i => q.indices.get i + k))

end YesMetaZFC.SetTheory.InnerModel
