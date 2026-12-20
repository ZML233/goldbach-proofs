import YesMetaZFC.SetTheory.Ideal.ClubLimits

/-! # 规范方片贯穿的同侧闭无界索引

Schimmerling 引理 4.6 沿一条贯穿的极限点对坍塌层取直极限。
这里构造同时为原索引与贯穿积点的闭无界集，证明它落在同一侧，
并给出相关规范行的逐点初段等式。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 从规范偏方片的贯穿取闭无界索引，统一其全部规范行所属的侧。 -/
theorem stacking_thread_index_club_l (Z : M.Models ZF) {ω κ ν S S₀ S₁ F D : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (cf : M.IsCofinality I κ ν)
    (index : Oc_club_d ν S) (thread : Oc_club_d ν D)
    (graph : M.IsSetFunction I F)
    (traces : ∀ β, M.mem β ν → M.mem β S → Oc_acc_d D β →
      ∃ C, M.PairMember I β C F ∧ ∀ x, M.mem x C ↔ M.mem x D ∧ M.mem x β)
    (side : ∀ β C, M.mem β S → M.PairMember I β C F →
      (M.mem β S₀ ∧ M.MemberSubset C S₀) ∨ (M.mem β S₁ ∧ M.MemberSubset C S₁))
    (disjoint : ∀ β, M.mem β S₀ → ¬ M.mem β S₁) :
    ∃ B, Oc_club_d ν B ∧
      (∀ β, M.mem β B ↔ M.mem β ν ∧ Oc_acc_d S β ∧ Oc_acc_d D β) ∧
      (M.MemberSubset B S₀ ∨ M.MemberSubset B S₁) ∧
      (∀ β, M.mem β B → ∃ C, M.PairMember I β C F ∧
        ∀ x, M.mem x C ↔ M.mem x D ∧ M.mem x β) ∧
      ∀ α β A C, M.mem α B → M.mem β B → M.mem α β →
        M.PairMember I α A F → M.PairMember I β C F →
          M.mem α C ∧ ∀ x, M.mem x A ↔ M.mem x C ∧ M.mem x α := by
  obtain ⟨_, cofinal⟩ := cf.hasCofinalSequence
  let heightOrdinal := cofinal.isLimitOrdinal.1
  obtainₛ B, read := ⟪β ∈ ν | Oc_acc_d(S, β) ∧ Oc_acc_d(D, β)⟫
  have bound : M.MemberSubset B ν := fun β hβ => ((read β).mp hβ).1
  have inIndex : M.MemberSubset B S := fun β hβ =>
    index.1.2 β (bound β hβ) ((read β).mp hβ).2.1
  have inThread : M.MemberSubset B D := fun β hβ =>
    thread.1.2 β (bound β hβ) ((read β).mp hβ).2.2
  have liftAcc {X β} (sub : M.MemberSubset B X) (acc : Oc_acc_d B β) : Oc_acc_d X β :=
    ⟨acc.1.imp fun x h => ⟨h.1, sub x h.2⟩,
      fun x hx => (acc.2 x hx).imp fun y h => ⟨h.1, h.2.1, sub y h.2.2⟩⟩
  have club : Oc_club_d ν B := by
    refine ⟨⟨bound, fun β hβ acc => (read β).mpr ⟨hβ, liftAcc inIndex acc, liftAcc inThread acc⟩⟩, ?_⟩
    intro x hx
    obtain ⟨β, hβ, xβ, sAcc, dAcc⟩ := oc_common_acc_l I Z hw wκ cf
      index.1.1 thread.1.1 index.2 thread.2 hx
    exact ⟨β, (read β).mpr ⟨hβ, sAcc, dAcc⟩, xβ⟩
  have row β (hβ : M.mem β B) : ∃ C, M.PairMember I β C F ∧
      ∀ x, M.mem x C ↔ M.mem x D ∧ M.mem x β :=
    traces β (bound β hβ) (inIndex β hβ) ((read β).mp hβ).2.2
  have cut {β C} (hβ : M.mem β B) (edge : M.PairMember I β C F) (x : M.Domain) :
      M.mem x C ↔ M.mem x D ∧ M.mem x β := by
    obtain ⟨A, aEdge, aCut⟩ := row β hβ
    rw [graph.2 β C A edge aEdge]
    exact aCut x
  have inRow {α β C} (hα : M.mem α B) (hβ : M.mem β B) (αβ : M.mem α β)
      (edge : M.PairMember I β C F) : M.mem α C :=
    (cut hβ edge α).mpr ⟨inThread α hα, αβ⟩
  have labels β (hβ : M.mem β B) : M.mem β S₀ ∨ M.mem β S₁ := by
    obtain ⟨C, edge, _⟩ := row β hβ
    exact (side β C (inIndex β hβ) edge).imp And.left And.left
  have agree {α β} (hα : M.mem α B) (hβ : M.mem β B) (αβ : M.mem α β) :
      M.mem α S₀ ↔ M.mem β S₀ := by
    obtain ⟨C, edge, _⟩ := row β hβ
    have αC := inRow hα hβ αβ edge
    rcases side β C (inIndex β hβ) edge with ⟨βLeft, left⟩ | ⟨βRight, right⟩
    · exact ⟨fun _ => βLeft, fun _ => left α αC⟩
    · exact ⟨fun αLeft => (disjoint α αLeft (right α αC)).elim,
        fun βLeft => (disjoint β βLeft βRight).elim⟩
  have oneSide : M.MemberSubset B S₀ ∨ M.MemberSubset B S₁ := by
    obtain ⟨x, hx⟩ := cofinal.isLimitOrdinal.2.1
    obtain ⟨b, hb, _⟩ := club.2 x hx
    have same α (hα : M.mem α B) : M.mem α S₀ ↔ M.mem b S₀ := by
      rcases heightOrdinal.compare_eq_l Z.1 (bound α hα) (bound b hb) with eq | αb | bα
      · rw [eq]
      · exact agree hα hb αb
      · exact (agree hb hα bα).symm
    rcases labels b hb with left | right
    · exact Or.inl (fun α hα => (same α hα).mpr left)
    · exact Or.inr (fun α hα => (labels α hα).resolve_left
        (fun αLeft => disjoint b ((same α hα).mp αLeft) right))
  refine ⟨B, club, read, oneSide, row, ?_⟩
  intro α β A C hα hβ αβ αEdge βEdge
  refine ⟨inRow hα hβ αβ βEdge, fun x => (cut hα αEdge x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨xD, xα⟩
    exact ⟨(cut hβ βEdge x).mpr
      ⟨xD, (heightOrdinal.mem (bound β hβ)).transitive α αβ x xα⟩, xα⟩
  · rintro ⟨xC, xα⟩
    exact ⟨((cut hβ βEdge x).mp xC).1, xα⟩

end YesMetaZFC.SetTheory.Ideal
