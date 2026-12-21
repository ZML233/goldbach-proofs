import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunNumbers
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution
import YesMetaZFC.Model.SetTheory.Types.CanonicalCode
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneRootsBounded
import YesMetaZFC.SetTheory.Card.FiniteChoice

/-! # 原主动壳调用的规范公式号

有界核验逐行读取原生指令，核对相同的两次配对，并复用原自然数列折叠。
两个根集同时核验该程序的原根确实给出合法的 Σ₁ 查询。
内部有限列的见证收进原 Jensen 层中的一个共同传递界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ momega_run_collect_l {ω E α X x n : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (xX : M.mem x X) (nw : M.mem n ω) {d} (φ : BinarySchema d) (ρ : Env M d)
    (total : ∀ l, M.mem l n → ∃ T, M.mem T X ∧ φ.denote ρ l T) :
    ∃ U, M.mem U X ∧ M.TransitiveSet U ∧
      ∀ l, M.mem l n → ∃ T, M.mem T U ∧ φ.denote ρ l T := by
  obtain_dep ⟨L, fn, read⟩ := ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP Z)) Z hw nw φ ρ (Y := X) total
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  have lX := rd_finite_seq_mem_l Z hw cl xX nw fn
  obtain_dep ⟨U, uX, tr, lU⟩ := ja_transitive_enclosure_l Z source lX
  refine ⟨U, uX, tr, fun l ln => ?_⟩
  obtain_dep ⟨T, _, lt⟩ := fn.2.2 l ln
  exact ⟨T, (rd_entry_transitive_l tr lU lt).2, read l T lt⟩

variable (k : M.Models KP) in
private set_predicate Momega_run_formula_node0_d / momega_run_formula_node0_m (U F G l) in M using k, k.1 :=
  ⟪∃ v ∈ U, ∃ z ∈ U, ∃ tag ∈ U, ∃ p ∈ U, ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U,
    rd_entry0_sat_l(l, v, F) ∧ rd_entry0_sat_l(l, z, G) ∧ kpair0_sat_l(v, tag, p) ∧ kpair0_sat_l(p, a, b) ∧
    Momega_run_pair0_d(U, a, b, c) ∧ Momega_run_pair0_d(U, tag, c, z) ∧
    (num0_sat_l[0] (tag) ∨ num0_sat_l[1] (tag) ∨
      (num0_sat_l[2] (tag) ∧ a ∈ l ∧ b ∈ l) ∨ (num0_sat_l[3] (tag) ∧ b ∈ l))⟫

private theoremₛ momega_run_formula_node0_delta_l {d} (U F G l : Term d) :
    (momega_run_formula_node0_m U F G l).IsDelta0 := by
  unfold momega_run_formula_node0_m
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .conj (kpair0_delta_l ..) <| .conj (kpair0_delta_l ..) <| .conj (momega_run_pair0_delta_l ..) <|
    .conj (momega_run_pair0_delta_l ..) <| .disj (num0_delta_l ..) <| .disj (num0_delta_l ..) <|
    .disj (.conj (num0_delta_l ..) (.conj (.mem ..) (.mem ..))) (.conj (num0_delta_l ..) (.mem ..))

private theoremₛ Momega_run_formula_node0_d.mono_l {U W F G l : M.Domain}
    (h : Momega_run_formula_node0_d U F G l) (sub : M.MemberSubset U W) :
    Momega_run_formula_node0_d W F G l := by
  obtain_dep ⟨v, vU, z, zU, tag, tU, p, pU, a, aU, b, bU, c, cU, lv, lz, outer, inner, low, top, spec⟩ := h
  exact ⟨v, sub _ vU, z, sub _ zU, tag, sub _ tU, p, sub _ pU, a, sub _ aU, b, sub _ bU,
    c, sub _ cU, lv, lz, outer, inner, low.mono_l sub, top.mono_l sub, spec⟩

include Z in
private theoremₛ Momega_run_formula_node0_d.sound_l {ω U F G l : M.Domain} (hw : M.IsOmega ω)
    (h : Momega_run_formula_node0_d U F G l) :
    ∃ v z, Rd_entry_d l v F ∧ Rd_entry_d l z G ∧ Sfm_node_d (kp_pair_l (ZF.modelsKP Z)) ω l v ∧ Sc_node_d (kp_pair_l (ZF.modelsKP Z)) v z := by
  obtain_dep ⟨v, _, z, _, tag, _, p, _, a, _, b, _, c, _, lv, lz, outer, inner, low, top, spec⟩ := h
  obtain ⟨aw, bw, _, hlow⟩ := low.sound_l Z hw
  obtain ⟨_, _, _, htop⟩ := top.sound_l Z hw
  have op (i : Nat) (ht : Num_d i tag) : Sop_d (kp_pair_l (ZF.modelsKP Z)) i v a b := ⟨p, tag, ht, inner, outer⟩
  refine ⟨v, z, lv, lz, ?_, tag, p, a, b, c, outer, inner, hlow, htop⟩
  rcases spec with h | h | ⟨h, al, bl⟩ | ⟨h, bl⟩
  · exact .inl ⟨a, b, op 0 h, aw, bw⟩
  · exact .inr (.inl ⟨a, b, op 1 h, aw, bw⟩)
  · exact .inr (.inr (.inl ⟨a, b, op 2 h, al, bl⟩))
  · exact .inr (.inr (.inr ⟨a, b, op 3 h, aw, bl⟩))

include Z in
private theoremₛ momega_run_formula_refs_l {ω l v tag p a b : M.Domain} (hw : M.IsOmega ω)
    (lw : M.mem l ω) (node : Sfm_node_d (kp_pair_l (ZF.modelsKP Z)) ω l v) (outer : KPair_d M v tag p) (inner : KPair_d M p a b) :
    M.mem tag ω ∧ M.mem a ω ∧ M.mem b ω ∧
      (Num_d 0 tag ∨ Num_d 1 tag ∨ (Num_d 2 tag ∧ M.mem a l ∧ M.mem b l) ∨
        (Num_d 3 tag ∧ M.mem b l)) := by
  have op {m : Nat} {u w : M.Domain} (h : Sop_d (kp_pair_l (ZF.modelsKP Z)) m v u w) : Num_d m tag ∧ u = a ∧ w = b := by
    obtain_dep ⟨q, t, ht, hq, hv⟩ := h
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv outer
    exact ⟨ht, kpair_injective_l M hq inner⟩
  rcases node with ⟨u, w, h, uw, ww⟩ | ⟨u, w, h, uw, ww⟩ | ⟨u, w, h, ul, wl⟩ | ⟨u, w, h, uw, wl⟩
  · obtain ⟨ht, rfl, rfl⟩ := op h
    exact ⟨num_mem_l Z.1 hw ht, uw, ww, .inl ht⟩
  · obtain ⟨ht, rfl, rfl⟩ := op h
    exact ⟨num_mem_l Z.1 hw ht, uw, ww, .inr (.inl ht)⟩
  · obtain ⟨ht, sameA, sameB⟩ := op h
    subst u w
    exact ⟨num_mem_l Z.1 hw ht, hw.transitive (ZF.modelsKP Z) l lw a ul, hw.transitive (ZF.modelsKP Z) l lw b wl,
      .inr (.inr (.inl ⟨ht, ul, wl⟩))⟩
  · obtain ⟨ht, sameA, sameB⟩ := op h
    subst u w
    exact ⟨num_mem_l Z.1 hw ht, uw, hw.transitive (ZF.modelsKP Z) l lw b wl, .inr (.inr (.inr ⟨ht, wl⟩))⟩

include Z in
private theoremₛ momega_run_formula_node0_exists_l {ω E α X n F G l : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (natX : M.MemberSubset ω X) (fX : M.mem F X) (hf : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F)
    (rows : Sc_rows_d (kp_pair_l (ZF.modelsKP Z)) ω n F G) (ln : M.mem l n) :
    ∃ U, M.mem U X ∧ Momega_run_formula_node0_d U F G l := by
  obtain_dep ⟨z, zw, lz⟩ := rows.1.2.2 l ln
  obtain_dep ⟨_, v, lv, tag, p, a, b, c, outer, inner, low, top⟩ := (rows.2 l z).mp lz
  obtain ⟨tw, aw, bw, spec⟩ := momega_run_formula_refs_l Z hw (hw.transitive (ZF.modelsKP Z) n hf.1 l ln)
    (hf.2.2 l v lv) outer inner
  have cw := oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw aw bw low
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) source
  have vX := (rd_entry_transitive_l tr fX lv).2
  have pX := (outer.mem_l M tr vX).2
  obtain_dep ⟨U₁, u₁X, h₁⟩ := momega_run_pair0_exists_l Z hw oa source natX aw bw low
  obtain_dep ⟨U₂, u₂X, h₂⟩ := momega_run_pair0_exists_l Z hw oa source natX tw cw top
  obtain_dep ⟨U, uX, tu, mem⟩ := momega_run_enclose_l Z oa source vX
    [v, z, tag, p, a, b, c, U₁, U₂]
    (by simpa using ⟨vX, natX z zw, natX tag tw, pX, natX a aw, natX b bw, natX c cw, u₁X, u₂X⟩)
  exact ⟨U, uX, v, mem v (by simp), z, mem z (by simp), tag, mem tag (by simp), p, mem p (by simp),
    a, mem a (by simp), b, mem b (by simp), c, mem c (by simp), lv, lz, outer, inner,
    h₁.mono_l (tu _ (mem U₁ (by simp))), h₂.mono_l (tu _ (mem U₂ (by simp))), spec⟩

variable (k : M.Models KP) in
set_predicate Momega_run_formula0_d / momega_run_formula0_m (U a z) in M using k, k.1 :=
  ⟪∃ n ∈ U, ∃ F ∈ U, ∃ r ∈ n, ∃ G ∈ U, ∃ c ∈ U, ∃ T ∈ U, ∃ W ∈ U,
    KP.n0_sat_l(n) ∧ kpair0_sat_l(a, F, r) ∧ Fn0_d(n, U, F) ∧ Fn0_d(n, U, G) ∧
    (∀ l ∈ n, Momega_run_formula_node0_d(U, F, G, l)) ∧
    Momega_run_seq0_d(U, G, c) ∧ Momega_run_pair0_d(U, c, r, z) ∧
    Ss1_roots0_d(U, F, n, T, W) ∧ r ∈ W⟫

theoremₛ momega_run_formula0_delta_l {d} (U a z : Term d) :
    (momega_run_formula0_m U a z).IsDelta0 := by
  unfold momega_run_formula0_m
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (KP.n0_delta_l _) <| .conj (kpair0_delta_l ..) <| .conj (fn0_delta_l ..) <|
    .conj (fn0_delta_l ..) <| .conj (.forallMem _ (momega_run_formula_node0_delta_l ..)) <|
    .conj (momega_run_seq0_delta_l ..) <| .conj (momega_run_pair0_delta_l ..) <|
    .conj (ss1_roots0_delta_l ..) (.mem ..)

include Z in
theoremₛ Momega_run_formula0_d.sound_l {ω U a z : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet U) (h : Momega_run_formula0_d (ZF.modelsKP Z) U a z) :
    Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z ∧ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r := by
  obtain_dep ⟨n, _, F, fU, r, rn, G, _, c, _, T, _, W, _, nn, tag, hf, hg, test, seq, pair, roots, rW⟩ := h
  have nw := (momega_run_nat_l Z hw n).mp nn
  have ff := fn0_function_l (ZF.modelsKP Z) hf
  have fg := fn0_function_l (ZF.modelsKP Z) hg
  have nodes l (ln : M.mem l n) := (test l ln).sound_l Z hw
  have program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F := ⟨nw, ⟨(hw.isOrdinal (ZF.modelsKP Z)).mem nw, ff.1, ff.2.1⟩, fun l v lv => by
    obtain_dep ⟨w, _, lw, _, valid, _⟩ := nodes l (ff.input_mem_of_pairMember lv)
    exact ff.1.2 l w v lw lv ▸ valid⟩
  obtain_dep ⟨hseq, _, m, _, gn⟩ := seq.sound_l Z hw
  have eq := gn.2.1.eq Z.1 fg.2.1
  have rows : Sc_rows_d (kp_pair_l (ZF.modelsKP Z)) ω n F G := by
    refine ⟨eq ▸ gn, fun l b => ?_⟩
    constructor
    · intro lb
      have ln := fg.input_mem_of_pairMember lb
      obtain_dep ⟨v, b', lv, lb', _, code⟩ := nodes l ln
      exact ⟨ln, v, lv, fg.1.2 l b' b lb' lb ▸ code⟩
    · rintro ⟨ln, v, lv, code⟩
      obtain_dep ⟨v', b', lv', lb', _, code'⟩ := nodes l ln
      have same := ff.1.2 l v' v lv' lv
      have eqb := sc_node_unique_l (kp_pair_l (ZF.modelsKP Z)) Z (same ▸ code') code
      exact eqb ▸ lb'
  have form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r := ⟨tag, program, rn⟩
  exact ⟨⟨n, F, r, G, c, form, rows, hseq, (pair.sound_l Z hw).2.2.2⟩,
    n, F, r, form, T, W, (ss1_roots0_read_l (k := (ZF.modelsKP Z)) tr fU).mp roots, rW⟩

include Z in
theoremₛ momega_run_formula0_exists_l {ω E α X a z : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (natX : M.MemberSubset ω X) (code : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z)
    (legal : ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) :
    ∃ U, M.mem U X ∧ M.TransitiveSet U ∧ Momega_run_formula0_d (ZF.modelsKP Z) U a z := by
  obtain_dep ⟨n, F, r, G, c, form, rows, seq, pair⟩ := code
  obtain_dep ⟨m, F', r', legal⟩ := legal
  obtain ⟨sameN, sameF, sameR⟩ := sformula_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 legal.1 form
  subst m F' r'
  obtain_dep ⟨T, W, roots, rW⟩ := legal.2
  have K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K source
  have cl := (ja_value_closed_l K oa source).1
  have aX := rd_sformula_mem_l Z hw cl natX form
  have fX := (form.1.mem_l M tr aX).1
  have nw := form.2.1.1
  have finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω n := ⟨n, nw, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h)⟩
  have rootMem {D : M.Domain} (sub : M.MemberSubset D n) : M.mem D X :=
    rd_finite_mem_l Z hw cl aX (ZF.finite_subset_l (kp_pair_l (ZF.modelsKP Z)) Z finite sub)
      (fun l lD => natX l (hw.transitive (ZF.modelsKP Z) n nw l (sub l lD)))
  have gX := rd_finite_seq_mem_l Z hw cl aX nw (rows.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) natX)
  have cw := oc_seq_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw rows.1 seq
  have rw := hw.transitive (ZF.modelsKP Z) n nw r form.2.2
  obtain_dep ⟨U₁, u₁X, hs⟩ := momega_run_seq0_exists_l Z hw oa source (natX c cw) nw rows.1 seq
  obtain_dep ⟨U₂, u₂X, hp⟩ := momega_run_pair0_exists_l Z hw oa source natX cw rw pair
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => G), fun _ => a⟩
  let φ : BinarySchema 2 :=
    {code := closedₛ momega_run_formula_node0_m .newest (.bound 2) (.bound 3) (.bound 1)}
  have sat l T : φ.denote ρ l T ↔ Momega_run_formula_node0_d T F G l := by
    simp only [φ, schema_read, momega_run_formula_node0_sat_l (ZF.modelsKP Z)]
    rfl
  obtain_dep ⟨N, nX, _, nodes⟩ := momega_run_collect_l Z hw oa source aX nw φ ρ (by
    intro l ln
    obtain_dep ⟨T, tX, test⟩ := momega_run_formula_node0_exists_l Z hw oa source natX fX form.2.1 rows ln
    exact ⟨T, tX, (sat l T).mpr test⟩)
  obtain_dep ⟨U, uX, tu, mem⟩ := momega_run_enclose_l Z oa source aX [n, F, G, c, T, W, N, U₁, U₂]
    (by simpa using ⟨natX n nw, fX, gX, natX c cw, rootMem roots.1.1, rootMem roots.2.1, nX, u₁X, u₂X⟩)
  have fseq := form.2.1.2.1
  have fs : Fn0_d n U F := fn0_of_function_l (ZF.modelsKP Z) ⟨fseq.2.1, fseq.2.2, fun l ln => by
    obtain_dep ⟨v, lv⟩ := (fseq.2.2 l).mp ln
    exact ⟨v, (rd_entry_transitive_l tu (mem F (by simp)) lv).2, lv⟩⟩
  have gs : Fn0_d n U G := (fn0_of_function_l (ZF.modelsKP Z) rows.1).retarget_l
    (fun _ _ lz => (rd_entry_transitive_l tu (mem G (by simp)) lz).2)
  refine ⟨U, uX, tu, n, mem n (by simp), F, mem F (by simp), r, form.2.2, G, mem G (by simp), c, mem c (by simp),
    T, mem T (by simp), W, mem W (by simp), (momega_run_nat_l Z hw n).mpr nw, form.1, fs, gs, ?_,
    hs.mono_l (tu _ (mem U₁ (by simp))), hp.mono_l (tu _ (mem U₂ (by simp))),
    (ss1_roots0_read_l (k := (ZF.modelsKP Z)) tu (mem F (by simp))).mpr roots, rW⟩
  intro l ln
  obtain_dep ⟨T, tn, cert⟩ := nodes l ln
  exact ((sat l T).mp cert).mono_l (tu _ (tu _ (mem N (by simp)) T tn))

theoremₛ Momega_run_formula0_d.mono_l {k : M.Models KP} {U V a z : M.Domain}
    (h : Momega_run_formula0_d k U a z) (trU : M.TransitiveSet U) (trV : M.TransitiveSet V)
    (sub : M.MemberSubset U V) : Momega_run_formula0_d k V a z := by
  obtain_dep ⟨n, nU, F, fU, r, rn, G, gU, c, cU, T, tU, W, wU, nn, tag, hf, hg, nodes, seq, pair, roots, rW⟩ := h
  exact ⟨n, sub n nU, F, sub F fU, r, rn, G, sub G gU, c, sub c cU, T, sub T tU, W, sub W wU, nn, tag,
    hf.mono_target_l sub, hg.mono_target_l sub, fun l ln => (nodes l ln).mono_l sub,
    seq.mono_l sub, pair.mono_l sub, (ss1_roots0_read_l (k := k) trV (sub F fU)).mpr
      ((ss1_roots0_read_l (k := k) trU fU).mp roots), rW⟩

end YesMetaZFC.SetTheory.InnerModel
