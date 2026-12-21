import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.ActivePredicate

/-! # 标签与被动谓词迹

有界公式核验序列标签，并把主动谓词的局部截面读成被动谓词迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

def Ra_momega_trace_d (e T L Q D : M.Domain) : Prop :=
  M.MemberSubset D T ∧
    ∀ y, M.mem y T → ∃ p, M.mem p L ∧ KPair_d M p e y ∧ (M.mem y D ↔ M.mem p Q)

noncomputable def ra_momega_trace_m {d} (e T L Q D : Term d) : Formula 1 d :=
  let y : Term (d + 2) := (Term.newest : Term (d + 1)).weaken
  .conj (Formula.forallMem D (.mem .newest T.weaken))
    (Formula.forallMem T (Formula.existsMem L.weaken (.conj (kpair0_m .newest e.weaken.weaken y)
      (.iff (.mem y D.weaken.weaken) (.mem .newest Q.weaken.weaken)))))

theoremₛ ra_momega_trace_m_freeClosed {d} (e T L Q D : Term d)
    (he : e.freeSupport = []) (hT : T.freeSupport = []) (hL : L.freeSupport = [])
    (hQ : Q.freeSupport = []) (hD : D.freeSupport = []) :
    (ra_momega_trace_m e T L Q D).FreeClosed := by
  have lift {n} (t : Term n) (h : t.freeSupport = []) : t.weaken.freeSupport = [] := by
    simpa only [Definitional.Term.weaken, Definitional.Term.freeSupport_rename] using h
  unfold ra_momega_trace_m
  refine ⟨(Formula.forallMem_freeClosed _ _).mpr ⟨hD, ⟨rfl, lift T hT⟩⟩,
    (Formula.forallMem_freeClosed _ _).mpr ⟨hT, ?_⟩⟩
  exact (Formula.existsMem_freeClosed _ _).mpr ⟨lift L hL,
    ⟨kpair0_m_freeClosed _ _ _ rfl (lift e.weaken (lift e he)) rfl,
      ⟨⟨rfl, lift D.weaken (lift D hD)⟩, ⟨rfl, lift Q.weaken (lift Q hQ)⟩⟩⟩⟩

theoremₛ ra_momega_trace_sat_l (ext : Extensional M) {d} (ρ : Env M d)
    (e T L Q D : Term d) :
    Formula.satisfies ρ (ra_momega_trace_m e T L Q D) ↔
      Ra_momega_trace_d (e.eval ρ) (T.eval ρ) (L.eval ρ) (Q.eval ρ) (D.eval ρ) := by
  simp only [ra_momega_trace_m, Ra_momega_trace_d, Structure.MemberSubset,
    Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
    Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, kpair0_sat_l ext,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]

theoremₛ ra_momega_trace_delta_l {d} (e T L Q D : Term d) :
    (ra_momega_trace_m e T L Q D).IsDelta0 :=
  .conj (.forallMem _ (.mem ..)) (.forallMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.iff (.mem ..) (.mem ..)))))

theoremₛ ra_momega_trace_sound_l {X E F zero one A T L Q D}
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (tr : M.TransitiveSet X) (tX : M.mem T X) (lX : M.mem L X)
    (cut : Ra_cut_d A L Q) (h : Ra_momega_trace_d zero T L Q D) : Ra_cut_d E T D := by
  apply ra_cut_iff_l.mpr
  intro y
  have read (yt : M.mem y T) : M.mem y D ↔ M.mem y E := by
    obtain ⟨p, pL, tag, hp⟩ := h.2 y yt
    exact hp.trans ((((ra_cut_iff_l.mp cut) p).trans (and_iff_right pL)).trans
      (active.sequence_l ne (tr L lX p pL) (tr T tX y yt) tag))
  exact ⟨fun hy => ⟨h.1 y hy, (read (h.1 y hy)).mp hy⟩, fun ⟨yt, ye⟩ => (read yt).mpr ye⟩

end YesMetaZFC.SetTheory.InnerModel
