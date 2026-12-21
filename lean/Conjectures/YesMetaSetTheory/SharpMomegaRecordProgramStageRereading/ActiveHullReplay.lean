import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.ActiveFirstProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemProgram

/-! # 主动壳的内部有限回放

从原主动选择图抽取有限指令表、阶段表和根。种子指令读取内部自然数，调用指令
保存原生公式的规范自然数码、更新位置和实参节点列。依赖总在严格较早的阶段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Momega_hull_call_d / momega_hull_call_m (ω H G n V R j y d) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ z e i c a w b s t p,
    Oc_pair_d(z, e, d) ∧ Oc_pair_d(i, c, e) ∧ Sc_num_d(ω, a, z) ∧ Oc_seq_d(ω, w, c) ∧
    Formula.satisfies_isFunctionFromTo_iff(w, b, n) ∧
    (∀ l q, rd_entry0_sat_l(l, q, w) →
      ∃ x, rd_entry0_sat_l(l, x, s) ∧ rd_entry0_sat_l(q, x, V) ∧ Ra_sp_lower_d(R, q, j)) ∧
    Formula.satisfies_isFunctionFromTo_iff(s, b, H) ∧
    kpair_sat_l(t, a, i) ∧ kpair_sat_l(p, t, s) ∧ rd_entry0_sat_l(p, y, G)⟫

variable (k : M.Models KP) in
set_predicate Momega_hull_row_d / momega_hull_row_m (ω H G n V R j y q) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ tag d, Oc_pair_d(tag, d, q) ∧
    ((num0_sat_l[0] (tag) ∧ d ∈ ω ∧ Formula.satisfies_extensionalEq_iff_eq(y, d)) ∨
      (num0_sat_l[1] (tag) ∧ Momega_hull_call_d(ω, H, G, n, V, R, j, y, d)))⟫

variable (Z : M.Models ZF)

include Z in
private theoremₛ momega_hull_row_unique_l {ω X H G dom n V U R j x y q : M.Domain}
    (hw : M.IsOmega ω) (fg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (hx : Momega_hull_row_d (ZF.modelsKP Z) ω H G n V R j x q)
    (hy : Momega_hull_row_d (ZF.modelsKP Z) ω H G n U R j y q)
    (earlier : ∀ l a b, Ra_sp_lower_d R l j → Rd_entry_d l a V → Rd_entry_d l b U → a = b) : x = y := by
  obtain_dep ⟨tag, d, tagCode, xrow⟩ := hx
  obtain_dep ⟨tag', d', tagCode', yrow⟩ := hy
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z tagCode tagCode'
  rcases xrow with ⟨zero, _, ex⟩ | ⟨one, gx⟩ <;> rcases yrow with ⟨zero', _, ey⟩ | ⟨one', gy⟩
  · exact ex.trans ey.symm
  · exact (Nat.zero_ne_one (num_injective_l (ZF.modelsKP Z) zero one')).elim
  · exact (Nat.zero_ne_one (num_injective_l (ZF.modelsKP Z) zero' one)).elim
  · obtain_dep ⟨z, e, i, c, a, w, b, s, t, p, outer, inner, form, args, fw, dep, fs, label, key, px⟩ := gx
    obtain_dep ⟨z', e', i', c', a', w', b', s', t', p', outer', inner', form', args', fw', dep', fs', label', key', py⟩ := gy
    obtain ⟨rfl, rfl⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z outer outer'
    obtain ⟨rfl, rfl⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z inner inner'
    have eqA := sc_num_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw form form'
    subst a'
    have eqW := oc_seq_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw args args'
    subst w'
    have eqB := fw.2.1.eq Z.1 fw'.2.1
    subst b'
    have same l (lb : M.mem l b) : ∃ v, Rd_entry_d l v s ∧ Rd_entry_d l v s' := by
      obtain_dep ⟨r, _, lr⟩ := fw.2.2 l lb
      obtain_dep ⟨u, lu, ru, low⟩ := dep l r lr
      obtain_dep ⟨v, lv, rv, _⟩ := dep' l r lr
      have eq := earlier r u v low ru rv
      exact ⟨u, lu, eq.symm ▸ lv⟩
    have eqS : s = s' := fs.1.1.eq_of_pairMember_iff Z.1 fs'.1.1 (fun l v => ⟨fun lv => by
      obtain_dep ⟨u, u₀, u₁⟩ := same l (fs.input_mem_of_pairMember lv)
      exact fs.1.2 l u v u₀ lv ▸ u₁, fun lv => by
      obtain_dep ⟨u, u₀, u₁⟩ := same l (fs'.input_mem_of_pairMember lv)
      exact fs'.1.2 l u v u₁ lv ▸ u₀⟩)
    subst s'
    have eqT := (kp_pair_l (ZF.modelsKP Z)).unique label label'
    subst t'
    have eqP := (kp_pair_l (ZF.modelsKP Z)).unique key key'
    subst p'
    exact fg.1.2 p x y px py

private set_predicate Momega_hull_agree_d / momega_hull_agree_m (n R V U i) in M :=
  ⟪∀ j ∈ n, ∀ l ∈ i, rd_entry0_sat_l(j, l, R) → ∀ x y,
    rd_entry0_sat_l(j, x, V) → rd_entry0_sat_l(j, y, U) → Formula.satisfies_extensionalEq_iff_eq(x, y)⟫

include Z in
theoremₛ momega_hull_program_unique_l {ω X H G dom n P R V U : M.Domain}
    (hw : M.IsOmega ω) (fg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (fp : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) P n ω) (fr : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) R n ω)
    (fv : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) V n H)
    (vr : ∀ j x q, Rd_entry_d j x V → Rd_entry_d j q P → Momega_hull_row_d (ZF.modelsKP Z) ω H G n V R j x q)
    (ur : ∀ j y q, Rd_entry_d j y U → Rd_entry_d j q P → Momega_hull_row_d (ZF.modelsKP Z) ω H G n U R j y q)
    {j x y : M.Domain} (jx : Rd_entry_d j x V) (jy : Rd_entry_d j y U) : x = y := by
  obtainₛ D, hd := ⟪i ∈ ω | ¬ Momega_hull_agree_d(n, R, V, U, i)⟫
  have all : Momega_hull_agree_d n R V U ω := by
    apply (hw.isOrdinal (ZF.modelsKP Z)).induction (Momega_hull_agree_d n R V U) ⟨D, hd⟩
    intro m _ ih l ln r rm lr a b la lb
    obtain_dep ⟨q, _, lq⟩ := fp.2.2 l ln
    apply momega_hull_row_unique_l Z hw fg (vr l a q la lq) (ur l b q lb lq)
    intro i x y low ix iy
    obtain_dep ⟨s, r', rs, rr, sr⟩ := low
    have eq := fr.1.2 l r' r rr lr
    exact ih r rm i (fv.input_mem_of_pairMember ix) s (eq ▸ sr) rs x y ix iy
  have jn := fv.input_mem_of_pairMember jx
  obtain_dep ⟨r, rw, jr⟩ := fr.2.2 j jn
  exact all j jn r rw jr x y jx jy

include Z in
theoremₛ momega_nat_seq_code_l {ω n S : M.Domain} (hw : M.IsOmega ω) (nw : M.mem n ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) S n ω) : ∃ c, M.mem c ω ∧ Oc_seq_d (kp_pair_l (ZF.modelsKP Z)) ω S c := by
  have ordinal : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP Z)) S n := ⟨⟨(hw.isOrdinal (ZF.modelsKP Z)).mem nw, fn.1, fn.2.1⟩,
    fun _ _ x hx => (hw.isOrdinal (ZF.modelsKP Z)).mem (fn.output_mem_of_pairMember hx)⟩
  obtain_dep ⟨c, code⟩ := oc_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) Z nw ordinal
  exact ⟨c, oc_seq_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw fn code, code⟩

include Z in
theoremₛ momega_nat_pair_code_l {ω a b : M.Domain} (hw : M.IsOmega ω)
    (aw : M.mem a ω) (bw : M.mem b ω) : ∃ c, M.mem c ω ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c := by
  obtain_dep ⟨c, code⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((hw.isOrdinal (ZF.modelsKP Z)).mem aw) ((hw.isOrdinal (ZF.modelsKP Z)).mem bw)
  exact ⟨c, oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw aw bw code, code⟩

/-- 最小主动壳中的每个元素都有同一选择图上的有限程序。
指令表和阶段表的值全为内部自然数，值表的值全在原壳中。 -/
theoremₛ momega_hull_program_of_keys_l {ω X C T dom G H x : M.Domain}
    (hw : M.IsOmega ω)
    (codes : ∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (keyRead : ∀ p y, Rd_entry_d p y G → ∃ t, M.mem t T ∧ ∃ s a i,
      KPair_d M p t s ∧ KPair_d M t a i)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (xH : M.mem x H) :
    ∃ n P R j V, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) P n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) R n ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) V n H ∧ Rd_entry_d j x V ∧
      ∀ l y q, Rd_entry_d l y V → Rd_entry_d l q P → Momega_hull_row_d (ZF.modelsKP Z) ω X G n V R l y q := by
  have sub : M.MemberSubset ω X := fun y hy => hull.2.1 y (hull.1 y hy)
  obtain_dep ⟨_, Q, H', _, fn, empty, step, union, hull'⟩ := ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hw graph sub (T := T)
  have eq := fc_hull_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hull' hull
  subst H'
  obtain_dep ⟨E, rank, finite, eH, xE, fRank, rows⟩ := ZF.fc_chain_proof_l (kp_pair_l (ZF.modelsKP Z)) Z hw fn empty step union x xH
  obtain_dep ⟨n, V, _, K, nw, bij, fk, keys⟩ := ZF.fc_rows_label_l (kp_pair_l (ZF.modelsKP Z)) Z hw finite graph rows
  let fv := bij.1.1
  obtainₛ J, inv, back := ⟪invₛ(V)⟫ via bij
  obtain_dep ⟨R, fr, ranks⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) fv fRank
  have liftRank {i y l} (iy : Rd_entry_d i y V) (yl : Rd_entry_d y l rank) : Rd_entry_d i l R :=
    (ranks i l).mpr ⟨fv.input_mem_of_pairMember iy, y, iy, yl⟩
  obtain_dep ⟨zero, hz⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain_dep ⟨one, ho⟩ := num_exists_l (ZF.modelsKP Z) 1
  have zw := num_mem_l Z.1 hw hz
  have ow := num_mem_l Z.1 hw ho
  have compile j y p (jy : Rd_entry_d j y V) (jp : Rd_entry_d j p K) :
      ∃ q, M.mem q ω ∧ Momega_hull_row_d (ZF.modelsKP Z) ω X G n V R j y q := by
    rcases keys j y p jy jp with yw | ⟨r, yr, row⟩
    · obtain_dep ⟨q, qw, hq⟩ := momega_nat_pair_code_l Z hw zw yw
      exact ⟨q, qw, zero, y, hq, Or.inl ⟨hz, yw, rfl⟩⟩
    · obtain_dep ⟨b, s, t, bw, fs, tT, key, py, earlier⟩ := row
      obtain_dep ⟨t', _, s', a, i, data, label⟩ := keyRead p y py
      obtain ⟨sameLabel, sameArgs⟩ := kpair_injective_l M key data
      subst t'
      subst s'
      obtain_dep ⟨a', aC, i', iw, label'⟩ := (labels t).mp tT
      obtain ⟨sameFormula, sameIndex⟩ := kpair_injective_l M label' label
      subst a'
      subst i'
      obtain_dep ⟨l, F, root, ha⟩ := (codes a).mp aC
      obtain_dep ⟨z, fcode⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw ha.1
      obtainₛ w, fw, wread := ⟪J ∘ s⟫ via fs, inv.1.1
      obtain_dep ⟨cw, cww, wcode⟩ := momega_nat_seq_code_l Z hw bw
        (fw.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (hw.transitive (ZF.modelsKP Z) n nw))
      obtain_dep ⟨e, ew, he⟩ := momega_nat_pair_code_l Z hw iw cww
      obtain_dep ⟨d, dw, hd⟩ := momega_nat_pair_code_l Z hw (sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw fcode) ew
      obtain_dep ⟨q, qw, hq⟩ := momega_nat_pair_code_l Z hw ow dw
      refine ⟨q, qw, one, d, hq, Or.inr ⟨ho, z, e, i, cw, a, w, b, s, t, p,
        hd, he, fcode, wcode, fw, ?_, fs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (fun v vE => hull.2.1 v (eH v vE)), label, key, py⟩⟩
      intro l q lq
      obtain_dep ⟨_, v, lv, vq⟩ := (wread l q).mp lq
      have qv := (back v q).mp vq
      obtain_dep ⟨r', lt, vr⟩ := earlier l v lv
      exact ⟨v, lv, qv, r', r, liftRank qv vr, liftRank jy yr, lt⟩
  let η : Env M 6 := ⟨fun i => [R, V, n, G, X, ω].get i, fun _ => X⟩
  let φ : BinarySchema 6 := {code := closedₛ (.existsE (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 4))
    (momega_hull_row_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) .newest (.bound 1))))}
  have sat i q : φ.denote η i q ↔ ∃ y, Rd_entry_d i y V ∧ Momega_hull_row_d (ZF.modelsKP Z) ω X G n V R i y q := by
    simp only [φ, schema_read, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, momega_hull_row_sat_l (ZF.modelsKP Z)]; rfl
  obtain_dep ⟨P, fp, instructions⟩ := ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP Z)) Z hw nw φ η (Y := ω) (by
    intro i iw
    obtain_dep ⟨y, _, iy⟩ := fv.2.2 i iw
    obtain_dep ⟨p, _, ip⟩ := fk.2.2 i iw
    obtain_dep ⟨q, qw, row⟩ := compile i y p iy ip
    exact ⟨q, qw, (sat i q).mpr ⟨y, iy, row⟩⟩)
  obtain_dep ⟨j, _, jx⟩ := bij.2 x xE
  refine ⟨n, P, R, j, V, nw, fp, fr, fv.mono_target_l (kp_pair_l (ZF.modelsKP Z)) eH, jx, ?_⟩
  intro i y q iy iq
  obtain_dep ⟨z, iz, row⟩ := (sat i q).mp (instructions i q iq)
  exact fv.1.2 i z y iz iy ▸ row

/-- 原 Σ₁ 最小返回图仍用同一有限程序编译。 -/
theoremₛ momega_hull_program_l {ω c X u W C T S dom G H x : M.Domain}
    (hw : M.IsOmega ω)
    (codes : ∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (read : ∀ p y, Rd_entry_d p y G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X u W T S p y)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (xH : M.mem x H) :
    ∃ n P R j V, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) P n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) R n ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) V n H ∧ Rd_entry_d j x V ∧
      ∀ l y q, Rd_entry_d l y V → Rd_entry_d l q P → Momega_hull_row_d (ZF.modelsKP Z) ω X G n V R l y q := by
  apply momega_hull_program_of_keys_l Z hw codes labels graph _ hull xH
  intro p y py
  obtain_dep ⟨_, t, tT, s, _, a, i, tag, label, _, _⟩ := (read p y).mp py
  exact ⟨t, tT, s, a, i, tag, label⟩

/-- 一行指令保留其种子标记或调用标记，以及执行时读取的原图边。 -/
theoremₛ Momega_hull_row_d.seed_or_call_l {k : M.Models KP} {ω X G n V R j y q : M.Domain}
    (row : Momega_hull_row_d k ω X G n V R j y q) :
    (∃ tag, Num_d 0 tag ∧ Oc_pair_d (kp_pair_l k) tag y q ∧ M.mem y ω) ∨
      ∃ tag d p, Num_d 1 tag ∧ Oc_pair_d (kp_pair_l k) tag d q ∧ Rd_entry_d p y G := by
  obtain_dep ⟨tag, d, pair, step⟩ := row
  rcases step with ⟨ht, dw, eq⟩ | ⟨ht, call⟩
  · subst d
    exact .inl ⟨tag, ht, pair, dw⟩
  · obtain_dep ⟨_, _, _, _, _, _, _, _, _, p, _, _, _, _, _, _, _, _, _, py⟩ := call
    exact .inr ⟨tag, d, p, ht, pair, py⟩

/-- 一行调用的早期值若已在壳中，就把同一原图上的输出送入壳。 -/
theoremₛ momega_hull_row_mem_l {ω X T G H n V R j y q : M.Domain}
    (keyRead : ∀ p x, Rd_entry_d p x G → ∃ t, M.mem t T ∧ ∃ s a i,
      KPair_d M p t s ∧ KPair_d M t a i)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H)
    (row : Momega_hull_row_d (ZF.modelsKP Z) ω X G n V R j y q)
    (earlier : ∀ l x, Rd_entry_d l x V → Ra_sp_lower_d R l j → M.mem x H) : M.mem y H := by
  obtain_dep ⟨tag, d, _, step⟩ := row
  rcases step with ⟨_, dw, eq⟩ | ⟨_callTag, call⟩
  · exact eq.symm ▸ hull.1 d dw
  · rcases call with ⟨_z, _e, _i, _c, _a, w, b, s, t, p, checks⟩
    rcases checks with ⟨_outer, _inner, _formula, args, fw, dep, fs, _label, key, py⟩
    have bw : M.mem b ω := by
      rcases args with ⟨m, _foldValue, mw, seq, _fold, _code⟩
      have lengthEq : b = m := fw.2.1.eq Z.1 seq.1.2.2
      rw [lengthEq]
      exact mw
    have tT : M.mem t T := by
      rcases keyRead p y py with ⟨t', t'T, _s', _a', _i', key', _label'⟩
      have labelEq : t' = t := (kpair_injective_l M key' key).1
      rw [← labelEq]
      exact t'T
    have fsh : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b H := ⟨fs.1, fs.2.1, fun l lb => by
      obtain_dep ⟨q', _, lq⟩ := fw.2.2 l lb
      obtain_dep ⟨x, lx, qx, low⟩ := dep l q' lq
      exact ⟨x, earlier q' x qx low, lx⟩⟩
    exact hull.2.2.1 y ⟨b, s, t, p, bw, fsh, tT, key, py⟩

/-- 单槽自然数列保存指令表码、阶段表码和根索引。逐行核验沿原主动选择图。 -/
def Momega_hull_run_d (k : M.Models KP) (ω X G F x : M.Domain) : Prop :=
  let J := kp_pair_l k
  ∃ e o z p r d n P R j V,
    Num_d 0 e ∧ Num_d 1 o ∧ M.IsSetFunctionFromTo J F o ω ∧ Rd_entry_d e z F ∧
    Oc_pair_d J p d z ∧ Oc_pair_d J r j d ∧ Oc_seq_d J ω P p ∧ Oc_seq_d J ω R r ∧
    M.mem n ω ∧ M.IsSetFunctionFromTo J P n ω ∧ M.IsSetFunctionFromTo J R n ω ∧
    M.IsSetFunctionFromTo J V n X ∧ Rd_entry_d j x V ∧
    ∀ l y q, Rd_entry_d l y V → Rd_entry_d l q P → Momega_hull_row_d k ω X G n V R l y q

/-- 原主动壳的每个元素都由原层内的一条内部自然数列求得。 -/
theoremₛ momega_hull_run_exists_l {ω c X u W C T S dom G H x : M.Domain}
    (hw : M.IsOmega ω) (cl : Rd_closed_d X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (table : ∀ p y, Rd_entry_d p y G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X u W T S p y)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (xH : M.mem x H) :
    ∃ F, M.mem F X ∧ (∃ o, M.mem o ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F o ω) ∧
      Momega_hull_run_d (ZF.modelsKP Z) ω X G F x := by
  obtain_dep ⟨n, P, R, j, V, nw, fp, fr, fv, jx, rows⟩ :=
    momega_hull_program_l Z hw codes labels graph table hull xH
  obtain_dep ⟨p, pw, hp⟩ := momega_nat_seq_code_l Z hw nw fp
  obtain_dep ⟨r, rw, hr⟩ := momega_nat_seq_code_l Z hw nw fr
  have jw := hw.transitive (ZF.modelsKP Z) n nw j (fv.input_mem_of_pairMember jx)
  obtain_dep ⟨d, dw, hd⟩ := momega_nat_pair_code_l Z hw rw jw
  obtain_dep ⟨z, zw, hz⟩ := momega_nat_pair_code_l Z hw pw dw
  obtain_dep ⟨e, he⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtainₛ o, ho := ⟪succₛ(e)⟫
  have ew := num_mem_l Z.1 hw he
  have no : Num_d 1 o := ⟨e, he, ho⟩
  have ow := num_mem_l Z.1 hw no
  have empty := Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP Z)) he
  have fe : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e e ω :=
    ⟨empty.2.1, empty.2.2, fun i ie => (he i ie).elim⟩
  obtain_dep ⟨F, fF, append⟩ := Combinatorics.tr_append_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) ((hw.isOrdinal (ZF.modelsKP Z)).mem ew) ho fe zw
  have ez : Rd_entry_d e z F := (append e z).mpr (.inr ⟨rfl, rfl⟩)
  have natX : M.MemberSubset ω X := fun a aw => hull.2.1 a (hull.1 a aw)
  have fX := rd_finite_seq_mem_l Z hw cl (natX e ew) ow (fF.mono_target_l (kp_pair_l (ZF.modelsKP Z)) natX)
  exact ⟨F, fX, ⟨o, ow, fF⟩, e, o, z, p, r, d, n, P, R, j, V, he, no, fF, ez,
    hz, hd, hp, hr, nw, fp, fr, fv.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull.2.1, jx, rows⟩

/-- 同一条输入列确定同一张指令表和阶段表，故指定根的值唯一。 -/
theoremₛ momega_hull_run_unique_l {ω X G dom F x y : M.Domain}
    (hw : M.IsOmega ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (hx : Momega_hull_run_d (ZF.modelsKP Z) ω X G F x) (hy : Momega_hull_run_d (ZF.modelsKP Z) ω X G F y) : x = y := by
  obtain_dep ⟨e, _, z, p, r, d, n, P, R, j, V, he, _, fF, ez, hz, hd, hp, hr, _, fp, fr, fv, jx, rows⟩ := hx
  obtain_dep ⟨e', _, z', p', r', d', n', P', R', j', _, he', _, _, ez', hz', hd', hp', hr', _, fp', _, _, jy, rows'⟩ := hy
  have sameZero := num_unique_l Z.1 he he'
  subst e'
  have sameCode := fF.1.2 e z z' ez ez'
  subst z'
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hz hz'
  obtain ⟨rfl, rfl⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hd hd'
  have sameProgram := oc_seq_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw hp hp'
  subst P'
  have sameStages := oc_seq_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw hr hr'
  subst R'
  have sameDomain := fp.2.1.eq Z.1 fp'.2.1
  subst n'
  exact momega_hull_program_unique_l Z hw graph fp fr fv rows rows' jx jy

/-- 一个原层 Σ₁ 式读出运行关系时，既有第一投影定理的回放输入由覆盖和单值性给出。 -/
theoremₛ sharp4MOmega_active_hull_projectum_of_run_l
    {ω E α X A c R zero W C T S dom G H B D j : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (table : ∀ p y, Rd_entry_d p y G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p y)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H)
    (tb : M.TransitiveSet B) (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H)
    (fixed : ∀ n, M.mem n ω → M.PairMember (kp_pair_l (ZF.modelsKP Z)) n n j)
    {d} {p : Formula 1 (d + 2)} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (inside : ∀ i, M.mem (η.bound i).val H)
    (read : ∀ F x : {v // M.mem v X}, M.mem x.val H →
      (Formula.satisfies ((η.push F).push x) p ↔ Momega_hull_run_d (ZF.modelsKP Z) ω X G F.val x.val)) :
    ∃ c' R' Q, Spred_d (kp_pair_l (ZF.modelsKP Z)) c' B D R' ∧ ¬ M.mem Q B ∧
      Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c' B ω Q ∧ Ra_pr1_d (ZF.modelsKP Z) ω c' B ω := by
  apply sharp4MOmega_active_hull_projectum_of_program_l Z hw oa source hs tb emb bij fixed hp cp η inside
  intro x xH
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  obtain_dep ⟨F, fX, fin, run⟩ := momega_hull_run_exists_l Z hw cl codes labels graph table hull xH
  let F' : {v // M.mem v X} := ⟨F, fX⟩
  refine ⟨F', fin, (read F' x xH).mpr run, fun y yH yes => ?_⟩
  exact Subtype.ext (momega_hull_run_unique_l Z hw graph ((read F' y yH).mp yes) run)

end YesMetaZFC.SetTheory.InnerModel
