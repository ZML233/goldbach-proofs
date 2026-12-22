import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.Model.SetTheory.EM.FiniteTerm
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 原三元扩张子查询的统一编号

把有限语法中出现的原子编号为同一自然数段。三列实际函数图的每一行分别读取
原三元原子的三个槽。被动有界式检查自然数段的精确长度、全定义性及各行的原值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

structure MomegaExtenderSlots (d : Nat) where
  piece : Fin d
  test : Fin d
  bound : Fin d

noncomputable def momega_numbered_probe_m {d} (j : Nat) (n : Term d) (p : Formula 1 (d+1)) : Formula 1 d :=
  Formula.existsMem n (.conj (num0_m j .newest) p)

theoremₛ momega_numbered_probe_delta_l {d} (j : Nat) (n : Term d)
    {p : Formula 1 (d+1)} (hp : p.IsDelta0) : (momega_numbered_probe_m j n p).IsDelta0 :=
  .existsMem _ (.conj (num0_delta_l ..) hp)

theoremₛ momega_numbered_probe_closed_l {d} (j : Nat) (n : Term d)
    {p : Formula 1 (d+1)} (hn : n.freeSupport = []) (hp : p.FreeClosed) :
    (momega_numbered_probe_m j n p).FreeClosed :=
  ⟨⟨rfl, by simpa using hn⟩, num0_closed_l j .newest rfl, hp⟩

theoremₛ momega_numbered_probe_sat_l (ext : Extensional M) {d} (ρ : Env M d)
    (j : Nat) (n : Term d) (p : Formula 1 (d+1)) :
    Formula.satisfies ρ (momega_numbered_probe_m j n p) ↔
      ∃ i, M.mem i (n.eval ρ) ∧ Num_d j i ∧ Formula.satisfies (ρ.push i) p := by
  simp only [momega_numbered_probe_m, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    num0_sat_l ext, Definitional.Term.eval_newest]

structure MomegaNumberedRows_d {m : Nat} (a g b : Fin m → M.Domain)
    (n U A G B : M.Domain) : Prop where
  length : Num_d m n
  pieces : Fn0_d n U A
  tests : Fn0_d n U G
  bounds : Fn0_d n U B
  row : ∀ j, ∃ i, M.mem i n ∧ Num_d j.val i ∧
    Rd_entry_d i (a j) A ∧ Rd_entry_d i (g j) G ∧ Rd_entry_d i (b j) B

private noncomputable def momega_numbered_row_m {d}
    (j : Nat) (n A G B a g b : Term d) : Formula 1 d :=
  momega_numbered_probe_m j n
    (.conj (rd_entry0_m .newest a.weaken A.weaken)
      (.conj (rd_entry0_m .newest g.weaken G.weaken)
        (rd_entry0_m .newest b.weaken B.weaken)))

noncomputable def momega_numbered_rows_m {d m} (slots : Fin m → MomegaExtenderSlots d)
    (n U A G B : Term d) : Formula 1 d :=
  .conj (num0_m m n) (.conj (fn0_m n U A) (.conj (fn0_m n U G) (.conj (fn0_m n U B)
    (rb_conj_m fun i => momega_numbered_row_m i.val n A G B
      (.bound (slots i).piece) (.bound (slots i).test) (.bound (slots i).bound)))))

theoremₛ momega_numbered_rows_delta_l {d m} (slots : Fin m → MomegaExtenderSlots d)
    (n U A G B : Term d) : (momega_numbered_rows_m slots n U A G B).IsDelta0 := by
  have delta {k} (ψ : Fin k → Formula 1 d) (h : ∀ i, (ψ i).IsDelta0) :
      (rb_conj_m ψ).IsDelta0 := by
    induction k with
    | zero => exact .truth
    | succ k ih => exact .conj (h 0) (ih (fun i => ψ i.succ) (fun i => h i.succ))
  exact .conj (num0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.conj (fn0_delta_l ..) (delta _ (fun i => momega_numbered_probe_delta_l i.val _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))

theoremₛ momega_numbered_rows_closed_l {d m} (slots : Fin m → MomegaExtenderSlots d)
    (n U A G B : Fin d) :
    (momega_numbered_rows_m slots (.bound n) (.bound U) (.bound A) (.bound G) (.bound B)).FreeClosed := by
  refine ⟨num0_closed_l m (.bound n) rfl, fn0_m_freeClosed _ _ _ rfl rfl rfl,
    fn0_m_freeClosed _ _ _ rfl rfl rfl, fn0_m_freeClosed _ _ _ rfl rfl rfl,
    (rb_conj_closed_l _).mpr (fun i => ?_)⟩
  exact momega_numbered_probe_closed_l i.val _ rfl
    ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩

theoremₛ momega_numbered_rows_sat_l (ext : Extensional M) {d m} (ρ : Env M d)
    (slots : Fin m → MomegaExtenderSlots d) (n U A G B : Term d) :
    Formula.satisfies ρ (momega_numbered_rows_m slots n U A G B) ↔
      MomegaNumberedRows_d (fun i => ρ.bound (slots i).piece) (fun i => ρ.bound (slots i).test)
        (fun i => ρ.bound (slots i).bound) (n.eval ρ) (U.eval ρ) (A.eval ρ) (G.eval ρ) (B.eval ρ) := by
  simp only [momega_numbered_rows_m, Formula.satisfies_conj_iff, num0_sat_l ext, fn0_sat_l ext,
    rb_conj_sat_l, momega_numbered_row_m, momega_numbered_probe_sat_l ext, rd_entry0_sat_l ext,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Term.eval_bound]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun h => ⟨h.length, h.pieces, h.tests, h.bounds, h.row⟩⟩

/-- 构造实际的三张函数图，连同同一源层中的陪域和自然数段。 -/
theoremₛ momega_numbered_rows_exists_l (Z : M.Models ZF) {E α X ω one : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ωX : M.mem ω X) (oneX : M.mem one X) {m} (a g b : Fin m → {x // M.mem x X}) :
    ∃ n U A G B, M.mem n X ∧ M.mem U X ∧ M.mem A X ∧ M.mem G X ∧ M.mem B X ∧
      MomegaNumberedRows_d (fun i => (a i).val) (fun i => (g i).val) (fun i => (b i).val) n U A G B := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let Kpi := ZF.models_kpi_l Z
  have tr := ja_value_trans_l Kpi source
  have cl := (ja_value_closed_l Kpi oa source).1
  obtain_dep ⟨n, hn⟩ := num_exists_l K m
  have nw := num_mem_l K.1 hw hn
  obtain_dep ⟨A, wa⟩ := wt_seq_exists_l I K (fun i => (a i).val)
  obtain_dep ⟨G, wg⟩ := wt_seq_exists_l I K (fun i => (g i).val)
  obtain_dep ⟨B, wb⟩ := wt_seq_exists_l I K (fun i => (b i).val)
  have fa := wa.function_l I K hn (fun i => (a i).property)
  have fg := wg.function_l I K hn (fun i => (g i).property)
  have fb := wb.function_l I K hn (fun i => (b i).property)
  have aX := rd_finite_seq_mem_l Z hw cl oneX nw fa
  have gX := rd_finite_seq_mem_l Z hw cl oneX nw fg
  have bX := rd_finite_seq_mem_l Z hw cl oneX nw fb
  obtain_dep ⟨V, vX, tv, aV⟩ := ja_transitive_enclosure_l Z source aX
  obtain_dep ⟨U, uX, tu, vU, others⟩ := rd_finite_enclosed_l K cl vX tv [G, B]
    (by
      intro C h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ja_transitive_enclosure_l Z source gX
      · exact ja_transitive_enclosure_l Z source bX)
  have aU := vU A aV
  have gU := others G (by simp)
  have bU := others B (by simp)
  refine ⟨n, U, A, G, B, tr ω ωX n nw, uX, aX, gX, bX, ?_⟩
  refine ⟨hn, (fn0_of_function_l K fa).retarget_l (fun _ _ h => (rd_entry_transitive_l tu aU h).2),
    (fn0_of_function_l K fg).retarget_l (fun _ _ h => (rd_entry_transitive_l tu gU h).2),
    (fn0_of_function_l K fb).retarget_l (fun _ _ h => (rd_entry_transitive_l tu bU h).2), ?_⟩
  intro j
  obtain_dep ⟨i, hi⟩ := num_exists_l K j.val
  exact ⟨i, num_lt_l K.1 hi hn j.isLt, hi, (wa.entries i _).mpr ⟨j, hi, rfl⟩,
    (wg.entries i _).mpr ⟨j, hi, rfl⟩, (wb.entries i _).mpr ⟨j, hi, rfl⟩⟩

/-- 解读正索引时，精确编号把原图上的任一符号送回同一顶扩张子的原子。 -/
theoremₛ MomegaNumberedRows_d.sign_l (ext : Extensional M) {m} {a g b : Fin m → M.Domain}
    {n U A G B Pos : M.Domain} (rows : MomegaNumberedRows_d a g b n U A G B)
    {trace : M.Domain → M.Domain → M.Domain → Prop}
    (correct : ∀ i x y z, Rd_entry_d i x A → Rd_entry_d i y G → Rd_entry_d i z B →
      (trace x y z ↔ M.mem i Pos)) (j : Fin m) :
    trace (a j) (g j) (b j) ↔ ∃ i, M.mem i n ∧ Num_d j.val i ∧ M.mem i Pos := by
  obtain_dep ⟨i, hi, ni, ha, hg, hb⟩ := rows.row j
  refine (correct i _ _ _ ha hg hb).trans ⟨fun h => ⟨i, hi, ni, h⟩, ?_⟩
  rintro ⟨i', _, ni', h⟩
  exact num_unique_l ext ni' ni ▸ h

end YesMetaZFC.SetTheory.InnerModel
