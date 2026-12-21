import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActivePremouse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # Steel §3.2 主动壳中的有界短应用序列

键是完成行与严格支撑界的有序对，值是同一低层中的短测度图。
完成行保存 Jensen 索引。支撑界随键变化，低层给出共同的值域界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_hull_exists_l {B D X A c R d S j : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d X A S)
    (e : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j src.1 dst.1)
    (tb : M.TransitiveSet B) (tx : M.TransitiveSet X)
    {n} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (rep : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (ρ.bound i) (η.bound i) j) :
    (∃ v, M.mem v B ∧ φ.toUnarySchema.denote ρ v) ↔
      ∃ v, M.mem v X ∧ φ.toUnarySchema.denote η v := by
  obtain ⟨b, hb⟩ := src.1.2.1
  obtain ⟨x, hx⟩ := dst.1.2.1
  let ρ' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) n :=
    ⟨fun i => ⟨ρ.bound i, e.inject.1.input_mem_of_pairMember (rep i)⟩, fun _ => ⟨b, hb⟩⟩
  let η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) dst.1.2.1) n :=
    ⟨fun i => ⟨η.bound i, e.inject.1.output_mem_of_pairMember (rep i)⟩, fun _ => ⟨x, hx⟩⟩
  have read {r r' : Env M n} (eq : r.bound = r'.bound) (v : M.Domain) :
      φ.toUnarySchema.denote r v ↔ φ.toUnarySchema.denote r' v := by
    rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
    exact Formula.closed_env_l _ φ.code.closed
      (funext (Fin.cases rfl (fun i => congrFun eq i)))
  have left := (pr_exists_base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src tb ρ' φ).trans
    (exists_congr fun v => and_congr_right fun _ =>
      read (r := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := src) ρ') (r' := ρ) rfl v)
  have right := (pr_exists_base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) dst tx η' φ).trans
    (exists_congr fun v => and_congr_right fun _ =>
      read (r := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := dst) η') (r' := η) rfl v)
  have tr := e.source (.existsE (pr_base_m φ.code.erase))
    (pr_base_closed_l _ φ.code.closed) (.existsE (.bounded (.pure φ.delta0))) ρ' η' rep
  exact left.symm.trans (tr.trans right)

private theoremₛ momega_hull_bounds_l {E α X B D A j : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X) (tb : M.TransitiveSet B)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j) :
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B X ∧ Rd_closed_d B ∧
      ∀ a, M.mem a B → ∃ U, M.mem U B ∧ M.TransitiveSet U ∧ M.mem a U := by
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K lev
  have cl := (ja_value_closed_l K oa lev).1
  obtain_dep ⟨c, R, d, S, src, dst, e⟩ := emb
  refine ⟨e.inject, ?_, ?_⟩
  · intro rule a b c ha hb hc y hy
    obtain_dep ⟨a', ha', aa⟩ := e.inject.1.2.2 a ha
    obtain_dep ⟨b', hb', bb⟩ := e.inject.1.2.2 b hb
    obtain_dep ⟨c', hc', cc⟩ := e.inject.1.2.2 c hc
    let env (a b c : M.Domain) : Env M 3 :=
      ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
    let φ := jc_rud_s rule
    have read a b c y : φ.toUnarySchema.denote (env a b c) y ↔ Rd_fun_d rule a b c y := by
      simp only [schema_read, φ, jc_rud_s, rd_graph_sat_l (ZF.modelsKP Z)] <;> rfl
    obtain_dep ⟨v, hv, hval⟩ := cl.exists_l (ZF.modelsKP Z) rule ha' hb' hc'
    have tr := momega_hull_exists_l Z src dst e tb tx φ (env a b c) (env a' b' c')
      (Fin.cases aa (Fin.cases bb (fun _ => cc)))
    obtain_dep ⟨w, hw, hval'⟩ := tr.mpr ⟨v, hv, (read a' b' c' v).mpr hval⟩
    exact rd_fun_unique_l Z.1 ((read a b c w).mp hval') hy ▸ hw
  · intro a ha
    obtain_dep ⟨b, hb, ab⟩ := e.inject.1.2.2 a ha
    let env (v : M.Domain) : Env M 1 := ⟨fun _ => v, fun _ => v⟩
    let φ : Delta0UnarySchema 1 :=
      { code := closedₛ[⟨Formula.isTransitive_freeClosed _ rfl, rfl, rfl⟩]
          (.conj (Formula.isTransitive (.newest : Term 2)) (.mem (.bound 1) .newest) : Formula 1 2)
        delta0 := deltaₛ .conj (Formula.isTransitive_delta0 _) (.mem ..) }
    have read a U : φ.toUnarySchema.denote (env a) U ↔ M.TransitiveSet U ∧ M.mem a U := by
      simp only [φ, schema_read, Formula.satisfies_conj_iff, Formula.satisfies_isTransitive_iff,
        Formula.satisfies_mem_iff] <;> rfl
    obtain_dep ⟨V, vX, tv, bV⟩ := ja_transitive_enclosure_l Z lev hb
    have pull := momega_hull_exists_l Z src dst e tb tx φ (env a) (env b) (fun _ => ab)
    obtain_dep ⟨U, uB, hU⟩ := pull.mpr ⟨V, vX, (read b V).mpr ⟨tv, bV⟩⟩
    exact ⟨U, uB, (read a U).mp hU⟩

include Z in
private theoremₛ momega_hull_separation_l {B X : M.Domain} (tb : M.TransitiveSet B)
    (cl : Rd_closed_d B)
    (cover : ∀ a, M.mem a B → ∃ U, M.mem U B ∧ M.TransitiveSet U ∧ M.mem a U)
    (xB : M.mem X B) {n} (φ : Delta0UnarySchema n) (ρ : Env M n)
    (params : ∀ i, M.mem (ρ.bound i) B) :
    ∃ Y, M.mem Y B ∧ ∀ x, M.mem x Y ↔ M.mem x X ∧ φ.toUnarySchema.denote ρ x := by
  obtain_dep ⟨U, uB, tu, xU⟩ := cover X xB
  obtain_dep ⟨T, tB, tt, ut, bound⟩ := rd_finite_enclosed_l (ZF.modelsKP Z) cl uB tu (List.ofFn ρ.bound) (by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact cover _ (params i))
  exact rd_separation_l (ZF.modelsKP Z) cl tb tB tt φ ρ
    (fun i => bound _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) (ut X xU)

/-- 局部短图保留其完成行的临界点，并按实际有限支撑截取。 -/
def Momega_short_row_d (pairing : kpair_convention_l.Interpretation M) (ω C V s ξ G : M.Domain) : Prop :=
  ∃ l k H, Rd_triple_d s l k H ∧ M.IsOrdinal l ∧ M.mem ξ l ∧
    Momega_support_cut_d ω ξ H G ∧ It_local_d pairing ω C V k ξ G

variable (h : M.Models KP) in
private set_predicate Momega_short_key0_d / momega_short_key0_m (T ω C p G) in M using h, h.1 :=
  ⟪∃ s ∈ T, ∃ ξ ∈ T, ∃ l ∈ T, ∃ k ∈ T, ∃ H ∈ T,
    kpair0_sat_l(p, s, ξ) ∧ rd_triple0_sat_l(s, l, k, H) ∧ KP.ord0_sat_l(l) ∧ ξ ∈ l ∧
    Momega_support_cut_d(ω, ξ, H, G) ∧ Ex_local_fields_d(ω, k, ξ, C, G)⟫

private theoremₛ momega_support_cut_delta0_l {d} (ω ξ H G : Term d) :
    (momega_support_cut_m ω ξ H G).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.existsMem _ (fn0_delta_l ..)))))))))

private theoremₛ momega_short_key0_delta_l {n} (T ω C p G : Term n) :
    (momega_short_key0_m T ω C p G).IsDelta0 := by
  unfold momega_short_key0_m
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..) (.conj (KP.ord0_delta_l _)
    (.conj (.mem ..) (.conj (momega_support_cut_delta0_l ..) (ex_local_delta_l ..)))))

private theoremₛ momega_short_key0_read_l {T ω C V p G : M.Domain}
    (tt : M.TransitiveSet T) (pT : M.mem p T) (tc : M.TransitiveSet C)
    (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V) :
    Momega_short_key0_d T ω C p G ↔
      ∃ s ξ, KPair_d M p s ξ ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G := by
  have loc (k ξ : M.Domain) : Ex_local_fields_d ω k ξ C G ↔ It_local_d (kp_pair_l (ZF.modelsKP Z)) ω C V k ξ G := by
    let η : Env M 5 := ⟨Fin.cases ω (Fin.cases k (Fin.cases ξ (Fin.cases C (fun _ => G)))), fun _ => ω⟩
    exact (ex_local_fields_read_l η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      (ex_local_sat_l (kp_pair_l (ZF.modelsKP Z)) η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) tc code)
  constructor
  · rintro ⟨s, _, ξ, _, l, _, k, _, H, _, pair, row, ol, short, cut, hloc⟩
    exact ⟨s, ξ, pair, l, k, H, row, ol, short, cut, (loc k ξ).mp hloc⟩
  · rintro ⟨s, ξ, pair, l, k, H, row, ol, short, cut, hloc⟩
    have parts := pair.mem_l M tt pT
    obtain_dep ⟨q, inner, outer⟩ := row
    have fields := outer.mem_l M tt parts.1
    have fields' := inner.mem_l M tt fields.2
    exact ⟨s, parts.1, ξ, parts.2, l, fields.1, k, fields'.1, H, fields'.2,
      pair, ⟨q, inner, outer⟩, ol, short, cut, (loc k ξ).mpr hloc⟩

theoremₛ Momega_support_cut_d.unique_l (ext : Extensional M) {ω ξ H G G' : M.Domain}
    (g : Momega_support_cut_d ω ξ H G) (g' : Momega_support_cut_d ω ξ H G') : G = G' :=
  ext.eq_of_same_members G G' fun p => ⟨
    fun hp => (g'.2 p (g.1 p hp)).mpr ((g.2 p (g.1 p hp)).mp hp),
    fun hp => (g.2 p (g'.1 p hp)).mpr ((g'.2 p (g'.1 p hp)).mp hp)⟩

private theoremₛ momega_short_key_unique_l {ω C V p G G' : M.Domain}
    (h : ∃ s ξ, KPair_d M p s ξ ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G)
    (h' : ∃ s ξ, KPair_d M p s ξ ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G') : G = G' := by
  obtain_dep ⟨s, ξ, pair, l, k, H, row, _, _, cut, _⟩ := h
  obtain_dep ⟨s', ξ', pair', l', k', H', row', _, _, cut', _⟩ := h'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
  have same := (row.unique_l row').2.2
  subst H'
  exact cut.unique_l Z.1 cut'

/-- 从壳内指定键集分离有局部短图的键，并用低层作为值域界在同一壳内组装实际函数。 -/
theoremₛ momega_bounded_sequence_l {E α X B D A j ω C V J : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X) (tb : M.TransitiveSet B)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j) (wB : M.mem ω B)
    (cB : M.mem C B) (jB : M.mem J B) (tc : M.TransitiveSet C)
    (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V) :
    ∃ U S, M.mem U B ∧ M.mem S B ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) S U C ∧
      (∀ p, M.mem p U ↔ M.mem p J ∧
        ∃ s ξ G, KPair_d M p s ξ ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G) ∧
      ∀ p G, Rd_entry_d p G S ↔ M.mem p J ∧
        ∃ s ξ, KPair_d M p s ξ ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G := by
  obtain_dep ⟨_, cl, cover⟩ := momega_hull_bounds_l Z oa lev tb emb
  obtain_dep ⟨T, tB, tt, jT⟩ := cover J jB
  let ρ : Env M 3 := ⟨Fin.cases T (Fin.cases ω (fun _ => C)), fun _ => ω⟩
  let φ : Delta0UnarySchema 3 :=
    { code := closedₛ Formula.existsMem (.bound 3)
        (momega_short_key0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)
      delta0 := deltaₛ .existsMem _ (momega_short_key0_delta_l ..) }
  have domainRead p (hp : M.mem p J) :
      φ.toUnarySchema.denote ρ p ↔
        ∃ s ξ G, KPair_d M p s ξ ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, momega_short_key0_sat_l (ZF.modelsKP Z)]
    change (∃ G, M.mem G C ∧ Momega_short_key0_d T ω C p G) ↔ _
    have read {G} := momega_short_key0_read_l Z (ω := ω) tt (tt J jT p hp) tc (G := G) code
    constructor
    · rintro ⟨G, _, g⟩
      obtain_dep ⟨s, ξ, pair, row⟩ := read.mp g
      exact ⟨s, ξ, G, pair, row⟩
    · rintro ⟨s, ξ, G, pair, row⟩
      obtain_dep ⟨l, k, H, code', ol, short, cut, loc⟩ := row
      obtain_dep ⟨hw, hk, hξ, hG, valid⟩ := loc
      exact ⟨G, hG, read.mpr ⟨s, ξ, pair, l, k, H, code', ol, short, cut, hw, hk, hξ, hG, valid⟩⟩
  obtain_dep ⟨U, uB, domain⟩ := momega_hull_separation_l Z tb cl cover jB φ ρ
    (Fin.cases tB (Fin.cases wB (fun _ => cB)))
  have dom p := (domain p).trans (and_congr_right (domainRead p))
  obtain_dep ⟨P, pB, product⟩ := cl.exists_l (ZF.modelsKP Z) .prod uB cB uB
  let η := ρ.push U
  let ψ : Delta0UnarySchema 4 :=
    { code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 5)
        (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
          (momega_short_key0_m (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)))
      delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (momega_short_key0_delta_l ..))) }
  have graphRead q : ψ.toUnarySchema.denote η q ↔
      ∃ p, M.mem p U ∧ ∃ G, M.mem G C ∧ KPair_d M q p G ∧ Momega_short_key0_d T ω C p G := by
    simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1, momega_short_key0_sat_l (ZF.modelsKP Z)] <;> rfl
  obtain_dep ⟨S, sB, graph⟩ := momega_hull_separation_l Z tb cl cover pB ψ η
    (Fin.cases uB (Fin.cases tB (Fin.cases wB (fun _ => cB))))
  have entries p G : Rd_entry_d p G S ↔
      M.mem p U ∧ M.mem G C ∧ Momega_short_key0_d T ω C p G := by
    constructor
    · rintro ⟨q, pair, qS⟩
      obtain_dep ⟨p', p'U, G', g'C, pair', valid⟩ := (graphRead q).mp ((graph q).mp qS).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨p'U, g'C, valid⟩
    · rintro ⟨pU, gC, valid⟩
      obtain_dep ⟨q, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total p G
      exact ⟨q, pair, (graph q).mpr ⟨(product q).mpr ⟨p, G, pU, gC, pair⟩,
        (graphRead q).mpr ⟨p, pU, G, gC, pair, valid⟩⟩⟩
  have read p G : Rd_entry_d p G S ↔ M.mem p J ∧
      ∃ s ξ, KPair_d M p s ξ ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G := by
    rw [entries]
    constructor
    · rintro ⟨pU, _, valid⟩
      have pJ := ((dom p).mp pU).1
      exact ⟨pJ, (momega_short_key0_read_l Z tt (tt J jT p pJ) tc code).mp valid⟩
    · rintro ⟨pJ, ⟨s, ξ, pair, row⟩⟩
      have pU := (dom p).mpr ⟨pJ, s, ξ, G, pair, row⟩
      have valid := (momega_short_key0_read_l Z tt (tt J jT p pJ) tc code).mpr ⟨s, ξ, pair, row⟩
      obtain_dep ⟨_, _, _, _, _, _, _, loc⟩ := row
      obtain_dep ⟨_, _, _, gC, _⟩ := loc
      exact ⟨pU, gC, valid⟩
  have total p (pU : M.mem p U) : ∃ G, M.mem G C ∧ Rd_entry_d p G S := by
    obtain_dep ⟨pJ, s, ξ, G, pair, row⟩ := (dom p).mp pU
    have entry := (read p G).mpr ⟨pJ, s, ξ, pair, row⟩
    exact ⟨G, ((entries p G).mp entry).2.1, entry⟩
  refine ⟨U, S, uB, sB, ⟨⟨?_, ?_⟩, ?_, total⟩, dom, read⟩
  · intro q hq
    obtain_dep ⟨p, _, G, _, pair, _⟩ := (graphRead q).mp ((graph q).mp hq).2
    exact ⟨p, G, pair⟩
  · intro p G H g h
    exact momega_short_key_unique_l Z ((read p G).mp g).2 ((read p H).mp h).2
  · intro p
    exact ⟨fun pU => (total p pU).imp fun _ => And.right,
      fun ⟨G, pg⟩ => ((entries p G).mp pg).1⟩

/-- 一个短图的低层测试由主动谓词中的实际顶标签读取。 -/
def Momega_active_measure_d (ω C D one ξ G : M.Domain) : Prop :=
  ∀ n a T, M.mem n ω → Fn0_d n ξ a → M.mem T C →
    ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧
      (M.mem p D ↔ ∃ U, M.mem U C ∧ Rd_entry_d a U G ∧ M.mem T U)

/-- 同一完成行的内外短图在较小支撑上的整条测度行一致。 -/
theoremₛ Momega_short_row_d.nested_l {ω C V s ξ ξ' G G' a U : M.Domain}
    (h : Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G) (h' : Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ' G')
    (lt : M.mem ξ ξ') :
    Rd_entry_d a U G ↔ (∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧ Rd_entry_d a U G' := by
  obtain_dep ⟨l, k, H, row, _, _, cut, _⟩ := h
  obtain_dep ⟨l', k', H', row', ol', below', cut', _⟩ := h'
  have same := (row.unique_l row').2.2
  subst H'
  have sub : M.MemberSubset ξ ξ' := fun y hy => (ol'.mem below').transitive ξ lt y hy
  exact cut.entry_l.trans ⟨
    fun ⟨⟨n, hn, ha⟩, aU⟩ => ⟨⟨n, hn, ha⟩, cut'.entry_l.mpr ⟨⟨n, hn, ha.mono_target_l sub⟩, aU⟩⟩,
    fun ⟨ha, aU⟩ => ⟨ha, (cut'.entry_l.mp aU).2⟩⟩

/-- 两个完成行在共同低层和共同支撑上的测度测试由同一个标签决定。 -/
theoremₛ Momega_active_measure_d.agree_l (ext : Extensional M) {ω C C' D one ξ ξ' G G' n a T : M.Domain}
    (left : Momega_active_measure_d ω C D one ξ G)
    (right : Momega_active_measure_d ω C' D one ξ' G')
    (hn : M.mem n ω) (ha : Fn0_d n ξ a) (ha' : Fn0_d n ξ' a)
    (hT : M.mem T C) (hT' : M.mem T C') :
    (∃ U, M.mem U C ∧ Rd_entry_d a U G ∧ M.mem T U) ↔
      ∃ U, M.mem U C' ∧ Rd_entry_d a U G' ∧ M.mem T U := by
  obtain_dep ⟨p, q, tag, pair, read⟩ := left n a T hn ha hT
  obtain_dep ⟨p', q', tag', pair', read'⟩ := right n a T hn ha' hT'
  have qeq := kpair_unique_l M ext pair pair'
  subst q'
  have peq := kpair_unique_l M ext tag tag'
  subst p'
  exact read.symm.trans read'

/-- 共同低层容纳两个测度集合的全部成员时，测试等价给出测度集合相等。 -/
theoremₛ Momega_active_measure_d.value_eq_l (ext : Extensional M) {ω C D one ξ ξ' G G' n a U U' : M.Domain}
    (left : Momega_active_measure_d ω C D one ξ G)
    (right : Momega_active_measure_d ω C D one ξ' G')
    (tc : M.TransitiveSet C) (gC : M.mem G C) (g'C : M.mem G' C)
    (function : ∀ a U V, Rd_entry_d a U G → Rd_entry_d a V G → U = V)
    (function' : ∀ a U V, Rd_entry_d a U G' → Rd_entry_d a V G' → U = V)
    (hn : M.mem n ω) (ha : Fn0_d n ξ a) (ha' : Fn0_d n ξ' a)
    (aU : Rd_entry_d a U G) (aU' : Rd_entry_d a U' G') : U = U' := by
  have uC := (rd_entry_transitive_l tc gC aU).2
  have u'C := (rd_entry_transitive_l tc g'C aU').2
  apply ext.eq_of_same_members
  intro T
  have read (hT : M.mem T C) : M.mem T U ↔ M.mem T U' :=
    (show M.mem T U ↔ ∃ Q, M.mem Q C ∧ Rd_entry_d a Q G ∧ M.mem T Q from
      ⟨fun hit => ⟨U, uC, aU, hit⟩, fun ⟨Q, _, aq, hit⟩ => function a Q U aq aU ▸ hit⟩).trans
      ((left.agree_l ext right hn ha ha' hT hT).trans
        ⟨fun ⟨Q, _, aq, hit⟩ => function' a Q U' aq aU' ▸ hit, fun hit => ⟨U', u'C, aU', hit⟩⟩)
  exact ⟨fun h => (read (tc U uC T h)).mp h, fun h => (read (tc U' u'C T h)).mpr h⟩

/-- 不同完成行在共同低层上给小支撑的每一行同一个测度集合。 -/
theoremₛ Momega_short_row_d.subset_l {ω C V D one s s' ξ ξ' G G' : M.Domain}
    (left : Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G) (right : Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s' ξ' G')
    (trace : Momega_active_measure_d ω C D one ξ G)
    (trace' : Momega_active_measure_d ω C D one ξ' G')
    (tc : M.TransitiveSet C) (sub : M.MemberSubset ξ ξ')
    (function : ∀ a U V, Rd_entry_d a U G → Rd_entry_d a V G → U = V)
    (function' : ∀ a U V, Rd_entry_d a U G' → Rd_entry_d a V G' → U = V)
    (total' : ∀ n a, M.mem n ω → Fn0_d n ξ' a → ∃ U, Rd_entry_d a U G') :
    M.MemberSubset G G' := by
  obtain_dep ⟨_, _, _, _, _, _, cut, loc⟩ := left
  obtain_dep ⟨_, _, _, _, _, _, _, loc'⟩ := right
  obtain_dep ⟨_, _, _, gC, _⟩ := loc
  obtain_dep ⟨_, _, _, g'C, _⟩ := loc'
  intro p pG
  obtain_dep ⟨_, _, a, _, _, _, U, _, pair, n, hn, ha⟩ :=
    (cut.2 p (cut.1 p pG)).mp pG
  have aU : Rd_entry_d a U G := ⟨p, pair, pG⟩
  have ha' := ha.mono_target_l sub
  obtain_dep ⟨U', aU'⟩ := total' n a hn ha'
  have eq := trace.value_eq_l Z.1 trace' tc gC g'C function function' hn ha ha' aU aU'
  obtain_dep ⟨q, pair', qG'⟩ := aU'
  have sameValue : KPair_d M q a U := eq.symm ▸ pair'
  exact kpair_unique_l M Z.1 sameValue pair ▸ qG'

/-- 共同支撑界上的两个局部图按测度逐行相等。 -/
theoremₛ Momega_short_row_d.shared_cut_l {ω C V D one s s' ξ G G' : M.Domain}
    (left : Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G) (right : Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s' ξ G')
    (trace : Momega_active_measure_d ω C D one ξ G)
    (trace' : Momega_active_measure_d ω C D one ξ G')
    (tc : M.TransitiveSet C)
    (function : ∀ a U V, Rd_entry_d a U G → Rd_entry_d a V G → U = V)
    (function' : ∀ a U V, Rd_entry_d a U G' → Rd_entry_d a V G' → U = V)
    (total : ∀ n a, M.mem n ω → Fn0_d n ξ a → ∃ U, Rd_entry_d a U G)
    (total' : ∀ n a, M.mem n ω → Fn0_d n ξ a → ∃ U, Rd_entry_d a U G') : G = G' :=
  Z.1.eq_of_same_members G G' fun x => ⟨
    left.subset_l Z right trace trace' tc (fun _ h => h) function function' total' x,
    right.subset_l Z left trace' trace tc (fun _ h => h) function' function total x⟩

/-- 原完成行及其低层短图在同一个逆坍塌下可见。 -/
def Momega_source_short_row_d (pairing : kpair_convention_l.Interpretation M)
    (ω E κ L F C V j s ξ₀ : M.Domain) : Prop :=
  ∃ r l ξ H G, M.PairMember pairing s r j ∧ M.PairMember pairing ξ₀ ξ j ∧
    M.mem r E ∧ Rd_triple_d r l κ H ∧ M.IsOrdinal l ∧ M.mem ξ l ∧ M.MemberSubset ξ L ∧
    It_local_d pairing ω C V κ ξ G ∧ Momega_support_cut_d ω ξ H G ∧
    ∀ n a T U, M.mem n ω → Fn0_d n ξ a → M.mem T C → Rd_entry_d a U F →
      (M.mem T U ↔ ∃ Q, Rd_entry_d a Q H ∧ M.mem T Q)

private theoremₛ momega_support_cut_preimage_l {B D X A c R d S j ω ξ ξ' H H' G G' : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d X A S)
    (e : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j src.1 dst.1) (tb : M.TransitiveSet B) (tx : M.TransitiveSet X)
    (ww : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ω ω j) (ss : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ξ ξ' j)
    (hh : M.PairMember (kp_pair_l (ZF.modelsKP Z)) H H' j) (gg : M.PairMember (kp_pair_l (ZF.modelsKP Z)) G G' j)
    (cut : Momega_support_cut_d ω ξ' H' G') : Momega_support_cut_d ω ξ H G := by
  let env (ξ H G : M.Domain) : Env M 4 :=
    ⟨Fin.cases ω (Fin.cases ξ (Fin.cases H (fun _ => G))), fun _ => ω⟩
  let φ := momega_support_cut_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have read ξ H G : Formula.satisfies (env ξ H G) φ ↔ Momega_support_cut_d ω ξ H G :=
    momega_support_cut_sat_l Z.1 ..
  have pull := e.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx (p := φ)
    (momega_support_cut_delta0_l ..) (momega_support_cut_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (env ξ H G) (env ξ' H' G') (Fin.cases ww (Fin.cases ss (Fin.cases hh (fun _ => gg))))
  exact (read ξ H G).mp (pull.mpr ((read ξ' H' G').mpr cut))

/-- 每个已认证的请求都进入同一主动壳中的实际函数，并带回局部所有权与顶测度读法。 -/
theoremₛ sharp4MOmega_active_sequence_l
    {ω E α X κ L F zero one A B D j C₀ C V J : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d E α X) (tb : M.TransitiveSet B)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (family : Em_source_d ω κ L X F) (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j)
    (fixed : ∀ n, M.mem n ω → M.PairMember (kp_pair_l (ZF.modelsKP Z)) n n j) (hz : M.mem zero ω) (ho : M.mem one ω)
    (ww : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ω ω j) (cc : M.PairMember (kp_pair_l (ZF.modelsKP Z)) C₀ C j)
    (tc : M.TransitiveSet C) (wC : M.mem ω C) (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V)
    (jB : M.mem J B)
    (requests : ∀ p, M.mem p J → ∃ s ξ, KPair_d M p s ξ ∧
      Momega_source_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω E κ L F C V j s ξ) :
    ∃ V₀ S, M.mem S B ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) S J C₀ ∧ M.TransitiveSet C₀ ∧
      (∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C₀ V₀) ∧
      (∀ p G, Rd_entry_d p G S ↔ M.mem p J ∧
        ∃ s ξ, KPair_d M p s ξ ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C₀ V₀ s ξ G) ∧
      ∀ p G, Rd_entry_d p G S → ∃ s ξ l k H v t,
        KPair_d M p s ξ ∧ Rd_triple_d s l k H ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) k κ j ∧
        Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C₀ V₀ s ξ G ∧
        M.mem v B ∧ It_payload_d v k ξ G ∧ KPair_d M t zero s ∧ M.mem t D ∧
        Momega_active_measure_d ω C₀ D one ξ G := by
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have original := emb
  obtain_dep ⟨c, R, d, S, src, dst, e⟩ := original
  have tc₀ := (e.s0_l.transitive_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx cc).mpr tc
  have wC₀ := (e.s0_l.mem_l (ZF.modelsKP Z) src dst ww cc).mpr wC
  obtain_dep ⟨b₀, V₀, memCode⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨ω, wC₀⟩
  have witnesses p (pJ : M.mem p J) : ∃ G s ξ l k H v t,
      KPair_d M p s ξ ∧ Rd_triple_d s l k H ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) k κ j ∧
      Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C₀ V₀ s ξ G ∧
      M.mem v B ∧ It_payload_d v k ξ G ∧ KPair_d M t zero s ∧ M.mem t D ∧
      Momega_active_measure_d ω C₀ D one ξ G := by
    obtain_dep ⟨s, ξ₀, pair, source⟩ := requests p pJ
    obtain_dep ⟨r, lam, ξ, H, G, sr, ss, rE, full, ol, short, bound, loc, cut, agree⟩ := source
    obtain_dep ⟨l, k, H₀, G₀, W, v, t, _, kk, hh, gg, row, ol₀, below, _, readable, loc₀,
      vB, payload, tag, tD, _, _, trace⟩ :=
      sharp4MOmega_active_premouse_row_l Z hw oa lev tb active ne family emb fixed hz ho ww cc
        ss sr rE full ol short bound tc code loc cut agree
    obtain_dep ⟨b, model⟩ := readable
    have eq := (smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 model memCode).2
    have cut₀ := momega_support_cut_preimage_l Z src dst e.s0_l tb tx ww ss hh gg cut
    refine ⟨G₀, s, ξ₀, l, k, H₀, v, t, pair, row, kk, ⟨l, k, H₀, row, ol₀, below, cut₀, eq ▸ loc₀⟩,
      vB, payload, tag, tD, ?_⟩
    intro n a T hn ha hT
    obtain_dep ⟨p', q, _, _, _, _, tag', pair', _, _, _, read, _⟩ := trace n a T hn ha hT
    exact ⟨p', q, tag', pair', read⟩
  obtain_dep ⟨U, G, _, gB, fn, dom, read⟩ := momega_bounded_sequence_l Z oa lev tb emb
    (e.inject.1.input_mem_of_pairMember ww) (e.inject.1.input_mem_of_pairMember cc) jB tc₀ ⟨b₀, memCode⟩
  have eq : U = J := Z.1.eq_of_same_members U J fun p => ⟨fun hp => ((dom p).mp hp).1, fun hp => by
    obtain_dep ⟨g, s, ξ, _, _, _, _, _, hpair, _, _, short, _⟩ := witnesses p hp
    exact (dom p).mpr ⟨hp, s, ξ, g, hpair, short⟩⟩
  refine ⟨V₀, G, gB, eq ▸ fn, tc₀, ⟨b₀, memCode⟩, read, ?_⟩
  intro p g pg
  have pJ := ((read p g).mp pg).1
  obtain_dep ⟨g', s, ξ, l, k, H, v, t, hpair, row, kk, short, rest⟩ := witnesses p pJ
  have pg' := (read p g').mpr ⟨pJ, s, ξ, hpair, short⟩
  have same := fn.1.2 p g' g pg' pg
  exact ⟨s, ξ, l, k, H, v, t, hpair, row, kk, same ▸ short, same ▸ rest⟩

/-- 已收集的短载荷在原树的选行给定时产生完成 Jensen 索引。 -/
theoremₛ Momega_short_row_d.indexed_application_l {ω C V s ξ G l k H v i b A Q P S E : M.Domain}
    (shortRow : Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ G) (row : Rd_triple_d s l k H)
    (payload : It_payload_d v k ξ G) (owner : Rd_entry_d i b Q) (rows : Rd_entry_d i A S)
    (selected : Rd_entry_d i s P) (member : M.mem s A) (move : Rd_entry_d i v E) :
    Steel_indexed_application_d ω Q E S P i l := by
  obtain_dep ⟨l', k', H', row', ol, lt, cut, _⟩ := shortRow
  obtain ⟨rfl, rfl, rfl⟩ := row.unique_l row'
  exact ⟨b, A, s, v, k, ξ, G, H, owner, rows, selected, member, row, move, payload, ol,
    Or.inr ⟨lt, fun _ _ => cut.entry_l⟩⟩

/-- 从实际序列图为迭代树的活动步提供所选完成索引。 -/
theoremₛ momega_bounded_sequence_indexed_moves_l {ω C V J G Q E S P : M.Domain}
    (entries : ∀ p g, Rd_entry_d p g G ↔ M.mem p J ∧
      ∃ s ξ, KPair_d M p s ξ ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V s ξ g)
    (selection : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P)
    (steps : ∀ i v k ξ g, Rd_entry_d i v E → It_payload_d v k ξ g →
      ∃ b A s p l H, Rd_entry_d i b Q ∧ Rd_entry_d i A S ∧ Rd_entry_d i s P ∧
        M.mem s A ∧ KPair_d M p s ξ ∧ Rd_entry_d p g G ∧ Rd_triple_d s l k H) :
    Steel_indexed_moves_d Z ω Q E S P := by
  refine ⟨selection, ?_⟩
  intro i v k ξ g move payload
  obtain_dep ⟨b, A, s, p, l, H, owner, rows, selected, member, pair, pg, row⟩ := steps i v k ξ g move payload
  obtain_dep ⟨_, s', ξ', pair', short⟩ := (entries p g).mp pg
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
  exact ⟨l, short.indexed_application_l Z row payload owner rows selected member move⟩

/-! ## 从原被动序列分离有界请求 -/

private theoremₛ momega_hull_predicate_cut_l {B D X A c R d S j T₀ T P : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d X A S)
    (e : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j src.1 dst.1) (tb : M.TransitiveSet B)
    (tx : M.TransitiveSet X) (tt : M.PairMember (kp_pair_l (ZF.modelsKP Z)) T₀ T j)
    (pX : M.mem P X) (cut : Ra_cut_d A T P) :
    ∃ P₀, M.mem P₀ B ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) P₀ P j := by
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) 1 :=
    ⟨fun _ => ⟨T₀, e.inject.1.input_mem_of_pairMember tt⟩,
      fun _ => ⟨T₀, e.inject.1.input_mem_of_pairMember tt⟩⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) dst.1.2.1) 1 :=
    ⟨fun _ => ⟨T, e.inject.1.output_mem_of_pairMember tt⟩,
      fun _ => ⟨T, e.inject.1.output_mem_of_pairMember tt⟩⟩
  let φ : Formula 1 1 := .existsE (pr_cut_m (.bound 1) .newest)
  have move := e.source φ (pr_cut_closed_l (.bound 1 : Term 2) .newest rfl rfl)
    (.existsE (.bounded (.cut _ _))) ρ η (fun _ => tt)
  obtain_dep ⟨P₀, pB, cut₀⟩ := (pr_exists_cut_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src tb ρ).mp
    (move.mpr ((pr_exists_cut_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) dst tx η).mpr ⟨P, pX, cut⟩))
  obtain_dep ⟨P', _, pp⟩ := e.inject.1.2.2 P₀ pB
  have cut' := (e.s0_l.cut_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx tt pp).mp cut₀
  exact ⟨P₀, pB, ra_cut_unique_l Z.1 cut' cut ▸ pp⟩

/-- 原被动谓词在可见行池上的截面由同一主动逆坍塌回拉。 -/
theoremₛ momega_active_passive_pool_l
    {E α X F zero one A B D j R₀ R : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X) (tb : M.TransitiveSet B)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j)
    (zz : M.PairMember (kp_pair_l (ZF.modelsKP Z)) zero zero j) (rr : M.PairMember (kp_pair_l (ZF.modelsKP Z)) R₀ R j) :
    ∃ P₀ P, M.PairMember (kp_pair_l (ZF.modelsKP Z)) P₀ P j ∧ Ra_cut_d E R P := by
  obtain_dep ⟨_, cl, _⟩ := momega_hull_bounds_l Z oa lev tb emb
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K lev
  have clX := ja_value_closed_l K oa lev
  obtain_dep ⟨c, W, d, S, src, dst, e⟩ := emb
  have zB := e.inject.1.input_mem_of_pairMember zz
  have rB := e.inject.1.input_mem_of_pairMember rr
  have rX := e.inject.1.output_mem_of_pairMember rr
  obtain_dep ⟨U₀, uB, sing₀⟩ := cl.exists_l (ZF.modelsKP Z) .pair zB zB zB
  obtain_dep ⟨U, uX, uu⟩ := e.inject.1.2.2 U₀ uB
  have sing := (e.s0_l.rud_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx .pair zz zz zz uu).mp sing₀
  have single x : M.mem x U ↔ x = zero := by
    have read := sing x
    change M.mem x U ↔ x = zero ∨ x = zero at read
    simpa only [or_self] using read
  have tags {V T : M.Domain} (h : Rd_fun_d .prod U V U T) (p : M.Domain) :
      M.mem p T ↔ ∃ r, M.mem r V ∧ KPair_d M p zero r := by
    constructor
    · intro hp
      obtain_dep ⟨z, r, hz, hr, pair⟩ := (h p).mp hp
      exact ⟨r, hr, (single z).mp hz ▸ pair⟩
    · rintro ⟨r, hr, pair⟩
      exact (h p).mpr ⟨zero, r, (single zero).mpr rfl, hr, pair⟩
  obtain_dep ⟨T₀, tB, tag₀⟩ := cl.exists_l (ZF.modelsKP Z) .prod uB rB uB
  obtain_dep ⟨T, tX, tt⟩ := e.inject.1.2.2 T₀ tB
  have tagged := (e.s0_l.rud_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx .prod uu rr uu tt).mp tag₀
  obtain_dep ⟨P, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) E R
  have pX := clX.2 R rX P cut
  have passive := ra_cut_iff_l.mp cut
  obtain_dep ⟨Q, qX, taggedCut⟩ := clX.1.exists_l (ZF.modelsKP Z) .prod uX pX uX
  have activeCut : Ra_cut_d A T Q := ra_cut_iff_l.mpr fun p => by
    constructor
    · intro hp
      obtain_dep ⟨r, hr, pair⟩ := (tags taggedCut p).mp hp
      obtain_dep ⟨hrR, hrE⟩ := (passive r).mp hr
      have pT := (tags tagged p).mpr ⟨r, hrR, pair⟩
      exact ⟨pT, (active.sequence_l ne (tx T tX p pT) (tx R rX r hrR) pair).mpr hrE⟩
    · rintro ⟨pT, pA⟩
      obtain_dep ⟨r, hr, pair⟩ := (tags tagged p).mp pT
      have rE := (active.sequence_l ne (tx T tX p pT) (tx R rX r hr) pair).mp pA
      exact (tags taggedCut p).mpr ⟨r, (passive r).mpr ⟨hr, rE⟩, pair⟩
  obtain_dep ⟨Q₀, qB, qq⟩ := momega_hull_predicate_cut_l Z src dst e tb tx tt qX activeCut
  obtain_dep ⟨P₀, pB, values₀⟩ := cl.exists_l (ZF.modelsKP Z) .range qB qB qB
  obtain_dep ⟨P', _, pp⟩ := e.inject.1.2.2 P₀ pB
  have values := (e.s0_l.rud_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx .range qq qq qq pp).mp values₀
  have eq : P' = P := Z.1.eq_of_same_members P' P fun r => by
    constructor
    · intro hr
      obtain_dep ⟨z, q, pair, hq⟩ := (values r).mp hr
      obtain_dep ⟨r', hr', pair'⟩ := (tags taggedCut q).mp hq
      exact (kpair_injective_l M pair' pair).2 ▸ hr'
    · intro hr
      obtain_dep ⟨q, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total zero r
      exact (values r).mpr ⟨zero, q, pair, (tags taggedCut q).mpr ⟨r, hr, pair⟩⟩
  exact ⟨P₀, P, eq ▸ pp, cut⟩

/-- 固定临界点与所属层时，完成行允许的严格支撑截取。 -/
def Momega_window_row_d (pairing : kpair_convention_l.Interpretation M)
    (ω C V κ r ξ : M.Domain) : Prop :=
  ∃ l H G, Rd_triple_d r l κ H ∧ M.IsOrdinal l ∧ M.mem ξ l ∧
    Momega_support_cut_d ω ξ H G ∧ It_local_d pairing ω C V κ ξ G

variable (h : M.Models KP) in
private set_predicate Momega_window_key0_d / momega_window_key0_m (T ω C κ P θ p) in M
    using h, h.1 :=
  ⟪∃ r ∈ P, ∃ ξ ∈ θ, ∃ l ∈ T, ∃ H ∈ T, ∃ G ∈ C,
    kpair0_sat_l(p, r, ξ) ∧ rd_triple0_sat_l(r, l, κ, H) ∧ KP.ord0_sat_l(l) ∧ ξ ∈ l ∧
    Momega_support_cut_d(ω, ξ, H, G) ∧ Ex_local_fields_d(ω, κ, ξ, C, G)⟫

private theoremₛ momega_window_key0_delta_l {n} (T ω C κ P θ p : Term n) :
    (momega_window_key0_m T ω C κ P θ p).IsDelta0 := by
  unfold momega_window_key0_m
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..) (.conj (KP.ord0_delta_l _)
    (.conj (.mem ..) (.conj (momega_support_cut_delta0_l ..) (ex_local_delta_l ..)))))

private theoremₛ momega_window_key0_read_l {T ω C V κ P θ Q p : M.Domain}
    (tt : M.TransitiveSet T) (qT : M.mem Q T) (prod : Rd_fun_d .prod P θ P Q)
    (tc : M.TransitiveSet C) (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V) :
    (M.mem p Q ∧ Momega_window_key0_d T ω C κ P θ p) ↔
      ∃ r ξ, KPair_d M p r ξ ∧ M.mem r P ∧ M.mem ξ θ ∧ Momega_window_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ r ξ := by
  have localRead (ξ G : M.Domain) : Ex_local_fields_d ω κ ξ C G ↔ It_local_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ ξ G := by
    let η : Env M 5 := ⟨Fin.cases ω (Fin.cases κ (Fin.cases ξ (Fin.cases C (fun _ => G)))), fun _ => ω⟩
    exact (ex_local_fields_read_l η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      (ex_local_sat_l (kp_pair_l (ZF.modelsKP Z)) η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) tc code)
  constructor
  · rintro ⟨_, r, hr, ξ, hξ, l, _, H, _, G, _, pair, row, ol, short, cut, localShort⟩
    exact ⟨r, ξ, pair, hr, hξ, l, H, G, row, ol, short, cut, (localRead ξ G).mp localShort⟩
  · rintro ⟨r, ξ, pair, hr, hξ, l, H, G, row, ol, short, cut, localShort⟩
    have pQ := (prod p).mpr ⟨r, ξ, hr, hξ, pair⟩
    have rT := (pair.mem_l M tt (tt Q qT p pQ)).1
    obtain_dep ⟨v, inner, outer⟩ := row
    have fields := outer.mem_l M tt rT
    have hT := (inner.mem_l M tt fields.2).2
    have gC : M.mem G C := by
      obtain_dep ⟨_, _, _, field, _⟩ := localShort
      exact field
    exact ⟨pQ, r, hr, ξ, hξ, l, fields.1, H, hT, G, gC, pair, ⟨v, inner, outer⟩,
      ol, short, cut, (localRead ξ G).mpr localShort⟩

/-- 在同一主动壳内分离请求集，并给出它在原层中的完整成员方程。 -/
theoremₛ momega_active_request_window_l
    {ω E α X κ₀ κ F zero one A B D j C₀ C V R₀ R θ₀ θ : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X) (tb : M.TransitiveSet B)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j)
    (zz : M.PairMember (kp_pair_l (ZF.modelsKP Z)) zero zero j) (ww : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ω ω j)
    (kk : M.PairMember (kp_pair_l (ZF.modelsKP Z)) κ₀ κ j) (cc : M.PairMember (kp_pair_l (ZF.modelsKP Z)) C₀ C j)
    (rr : M.PairMember (kp_pair_l (ZF.modelsKP Z)) R₀ R j) (ss : M.PairMember (kp_pair_l (ZF.modelsKP Z)) θ₀ θ j)
    (tc : M.TransitiveSet C) (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V) :
    ∃ J J', M.mem J B ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) J J' j ∧
      (∀ q, M.mem q J' ↔ ∃ r ξ, KPair_d M q r ξ ∧ M.mem r R ∧ M.mem r E ∧
        M.mem ξ θ ∧ Momega_window_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ r ξ) ∧
      ∀ p, M.mem p J ↔ ∃ s ξ₀ r ξ, KPair_d M p s ξ₀ ∧
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) s r j ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) ξ₀ ξ j ∧
        M.mem r R ∧ M.mem r E ∧ M.mem ξ θ ∧ Momega_window_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ r ξ := by
  obtain_dep ⟨P₀, P, pp, passive⟩ := momega_active_passive_pool_l Z oa lev tb active ne emb zz rr
  obtain_dep ⟨_, cl, cover⟩ := momega_hull_bounds_l Z oa lev tb emb
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) lev
  obtain_dep ⟨c, W, d, S, src, dst, e⟩ := emb
  have pB := e.inject.1.input_mem_of_pairMember pp
  have sB := e.inject.1.input_mem_of_pairMember ss
  obtain_dep ⟨Q₀, qB, prod₀⟩ := cl.exists_l (ZF.modelsKP Z) .prod pB sB pB
  obtain_dep ⟨Q, _, qq⟩ := e.inject.1.2.2 Q₀ qB
  have prod := (e.s0_l.rud_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx .prod pp ss pp qq).mp prod₀
  obtain_dep ⟨T₀, tB, trans₀, qT₀⟩ := cover Q₀ qB
  obtain_dep ⟨T, _, tt⟩ := e.inject.1.2.2 T₀ tB
  have trans := (e.s0_l.transitive_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx tt).mp trans₀
  have qT := (e.s0_l.mem_l (ZF.modelsKP Z) src dst qq tt).mp qT₀
  let env (T C κ P θ : M.Domain) : Env M 6 :=
    ⟨Fin.cases T (Fin.cases ω (Fin.cases C (Fin.cases κ (Fin.cases P (fun _ => θ))))), fun _ => ω⟩
  let φ : Delta0UnarySchema 6 :=
    { code := closedₛ momega_window_key0_m (.bound 1) (.bound 2) (.bound 3)
        (.bound 4) (.bound 5) (.bound 6) .newest
      delta0 := deltaₛ momega_window_key0_delta_l .. }
  let ρ := env T₀ C₀ κ₀ P₀ θ₀
  let η := env T C κ P θ
  obtain_dep ⟨J, jB, read₀⟩ := momega_hull_separation_l Z tb cl cover qB φ ρ
    (Fin.cases tB (Fin.cases (e.inject.1.input_mem_of_pairMember ww)
      (Fin.cases (e.inject.1.input_mem_of_pairMember cc)
        (Fin.cases (e.inject.1.input_mem_of_pairMember kk) (Fin.cases pB (fun _ => sB))))))
  obtain_dep ⟨J', _, jj⟩ := e.inject.1.2.2 J jB
  have image : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (ρ.bound i) (η.bound i) j :=
    Fin.cases tt (Fin.cases ww (Fin.cases cc (Fin.cases kk (Fin.cases pp (fun _ => ss)))))
  have read := (delta_separates_l (kp_pair_l (ZF.modelsKP Z)) (e.s0_l.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx) φ ρ η image jj qq).mp read₀
  have target q : M.mem q J' ↔ ∃ r ξ, KPair_d M q r ξ ∧ M.mem r R ∧ M.mem r E ∧
      M.mem ξ θ ∧ Momega_window_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ r ξ := by
    have window : φ.toUnarySchema.denote η q ↔ Momega_window_key0_d T ω C κ P θ q := by
      simp only [η, env, φ, schema_read, momega_window_key0_sat_l (ZF.modelsKP Z)] <;> rfl
    refine (read q).trans ((and_congr_right fun _ => window).trans
      ((momega_window_key0_read_l Z (ω := ω) trans qT prod tc code).trans ?_))
    exact exists_congr fun r => exists_congr fun ξ => and_congr_right fun _ =>
      (and_congr (ra_cut_iff_l.mp passive r) Iff.rfl).trans and_assoc
  refine ⟨J, J', jB, jj, target, ?_⟩
  intro p
  constructor
  · intro hp
    obtain_dep ⟨q, _, pq⟩ := e.inject.1.2.2 p (tb J jB p hp)
    obtain_dep ⟨r, ξ, pair, rR, rE, ξθ, row⟩ := (target q).mp ((e.s0_l.mem_l (ZF.modelsKP Z) src dst pq jj).mp hp)
    obtain_dep ⟨s, ξ₀, sr, ξξ, pair₀⟩ := e.s0_l.kpair_preimage_l (ZF.modelsKP Z) src dst tb tx pq pair
    exact ⟨s, ξ₀, r, ξ, pair₀, sr, ξξ, rR, rE, ξθ, row⟩
  · rintro ⟨s, ξ₀, r, ξ, pair, sr, ξξ, rR, rE, ξθ, row⟩
    have sB := e.inject.1.input_mem_of_pairMember sr
    have ξB := e.inject.1.input_mem_of_pairMember ξξ
    have pB := cl .opair s ξ₀ s sB ξB sB p (rd_opair_value_l Z.1 pair)
    obtain_dep ⟨q, _, pq⟩ := e.inject.1.2.2 p pB
    have imagePair := (e.s0_l.kpair_l (ZF.modelsKP Z) src dst tb tx sr ξξ pq).mp pair
    exact (e.s0_l.mem_l (ZF.modelsKP Z) src dst pq jj).mpr
      ((target q).mpr ⟨r, ξ, imagePair, rR, rE, ξθ, row⟩)

private theoremₛ momega_rank_support_cut_l {ω κ μ H ξ δ C V : M.Domain}
    (full : Ex_short_d (kp_pair_l (ZF.modelsKP Z)) ω κ μ H) (oξ : M.IsOrdinal ξ) (kξ : M.mem κ ξ)
    (ξμ : M.MemberSubset ξ μ) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ C) (limit : M.IsLimitOrdinal δ)
    (ξC : M.mem ξ C) (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V) :
    ∃ G, Momega_support_cut_d ω ξ H G ∧ It_local_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ ξ G := by
  obtain_dep ⟨G, short, entries⟩ := ex_restrict_l Z full oξ kξ ξμ
  have tc := v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank
  have wC := tc κ (tc ξ ξC κ kξ) ω full.uncountable
  obtain_dep ⟨W, wC', wW, ξW⟩ := v_joint_bound_l (kp_pair_l (ZF.modelsKP Z)) rank wC ξC
  obtain_dep ⟨A, aC, bound⟩ := v_relation_cover_l (kp_pair_l (ZF.modelsKP Z)) rank limit wC'
  have finite {n a} (hn : M.mem n ω) (ha : Fn0_d n ξ a) : M.mem a A := by
    apply bound a
    intro p hp
    obtain_dep ⟨i, hi, z, hz, pair⟩ := ha.1 p hp
    exact ⟨i, wW i ((full.omega.isOrdinal (ZF.modelsKP Z)).transitive n hn i hi), z, ξW z hz, pair⟩
  obtain_dep ⟨P, hp⟩ := v_power_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) rank aC
  have pC := v_power_mem_l (kp_pair_l (ZF.modelsKP Z)) rank limit aC hp
  obtain_dep ⟨Q, hq⟩ := v_power_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) rank pC
  have qC := v_power_mem_l (kp_pair_l (ZF.modelsKP Z)) rank limit pC hq
  obtain_dep ⟨Y, yC, aY, qY⟩ := v_joint_bound_l (kp_pair_l (ZF.modelsKP Z)) rank aC qC
  have gC : M.mem G C := v_relation_mem_l (kp_pair_l (ZF.modelsKP Z)) rank limit yC fun p pg => by
    obtain_dep ⟨a, U, pair⟩ := short.graph.1 p pg
    obtain_dep ⟨n, D, hn, ha, hD, measure⟩ := short.measures.measure a U ⟨p, pair, pg⟩
    have uQ : M.mem U Q := (hq U).mpr fun T hTU => (hp T).mpr fun s hs =>
      finite hn (((hD s).mp (measure.1.1 T hTU s hs)).mono_target_l (oξ.transitive κ kξ))
    exact ⟨a, aY a (finite hn ha), U, qY U uQ, pair⟩
  exact ⟨G, Momega_support_cut_d.of_entries_l Z.1 short.graph.1 entries,
    short.local_l Z rank limit ξC gC code⟩

/-- 对极限秩所属层，原完成扩张子在内部支撑界的截取自动通过局部短图检查。 -/
theoremₛ momega_active_request_rank_key_l
    {ω E C V κ R θ j J p s ξ₀ r ξ l H μ δ : M.Domain}
    (read : ∀ p, M.mem p J ↔ ∃ s ξ₀ r ξ, KPair_d M p s ξ₀ ∧
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) s r j ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) ξ₀ ξ j ∧
      M.mem r R ∧ M.mem r E ∧ M.mem ξ θ ∧ Momega_window_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ r ξ)
    (pair : KPair_d M p s ξ₀) (sr : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s r j) (ξξ : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ξ₀ ξ j)
    (rR : M.mem r R) (rE : M.mem r E) (ξθ : M.mem ξ θ)
    (row : Rd_triple_d r l κ H) (ol : M.IsOrdinal l) (lt : M.mem ξ l)
    (full : Ex_short_d (kp_pair_l (ZF.modelsKP Z)) ω κ μ H) (kξ : M.mem κ ξ) (ξμ : M.MemberSubset ξ μ)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ C) (limit : M.IsLimitOrdinal δ) (ξC : M.mem ξ C)
    (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V) : M.mem p J := by
  obtain_dep ⟨G, cut, localShort⟩ := momega_rank_support_cut_l Z full (ol.mem lt) kξ ξμ rank limit ξC code
  exact (read p).mpr ⟨s, ξ₀, r, ξ, pair, sr, ξξ, rR, rE, ξθ, l, H, G, row, ol, lt, cut, localShort⟩

/-- 被动行的派生图与顶移位在给定测试窗中的因子数据。 -/
def Momega_window_seed_d (pairing : kpair_convention_l.Interpretation M)
    (ω κ ξ C i H : M.Domain) : Prop :=
  ∃ μ P f g, Fseq_space_d pairing ω μ P ∧ Es_family_d pairing f κ μ P H ∧
    M.IsSetFunction pairing f ∧ M.MemberSubset ξ μ ∧
    (∀ x x' y y', M.PairMember pairing x x' g → M.PairMember pairing y y' g →
      (M.mem x y ↔ M.mem x' y')) ∧
    (∀ x y z, M.PairMember pairing x y f → M.PairMember pairing y z g → M.PairMember pairing x z i) ∧
    ∀ n a T, M.mem n ω → Fn0_d n ξ a → M.mem T C →
      (∀ s, M.mem s T → Fn0_d n κ s) →
      ∃ Y Y', M.PairMember pairing T Y f ∧ M.PairMember pairing Y Y' g ∧ M.PairMember pairing a a g

/-- 同一种子在因子下固定时，两张原派生图在该窗给出同一测度判定。 -/
theoremₛ Momega_window_seed_d.agreement_l {ω κ ξ C i H L S F : M.Domain}
    (seed : Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ C i H) (topFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) i)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) i κ L S F) (sub : M.MemberSubset ξ L) :
    ∀ n a T U, M.mem n ω → Fn0_d n ξ a → M.mem T C → Rd_entry_d a U F →
      (M.mem T U ↔ ∃ Q, Rd_entry_d a Q H ∧ M.mem T Q) := by
  obtain_dep ⟨μ, P, f, g, space, rowFamily, rowFn, ξμ, preserve, compose, visible⟩ := seed
  intro n a T U hn ha tC aU
  have haP := (space a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) (ha.mono_target_l ξμ)⟩
  obtain_dep ⟨Q, aQ⟩ := (rowFamily.2.1 a).mp haP
  obtain_dep ⟨_, m, D, topSupport, topSpace, topMeasure⟩ := (top.2.2 a U).mp aU
  obtain_dep ⟨_, k, B, rowSupport, rowSpace, rowMeasure⟩ := (rowFamily.2.2 a Q).mp aQ
  have eqTop := topSupport.domain_eq_l Z.1 (ha.mono_target_l sub)
  have eqRow := rowSupport.domain_eq_l Z.1 (ha.mono_target_l ξμ)
  subst m
  subst k
  have common (small : ∀ s, M.mem s T → Fn0_d n κ s) : M.mem T U ↔ M.mem T Q := by
    obtain_dep ⟨Y, Y', ty, yy, aa⟩ := visible n a T hn ha tC small
    have topRead := ed_filter_member_l (kp_pair_l (ZF.modelsKP Z)) topFn topMeasure
      (fun s hs => (topSpace s).mpr (small s hs)) (compose T Y Y' ty yy)
    have rowRead := ed_filter_member_l (kp_pair_l (ZF.modelsKP Z)) rowFn rowMeasure
      (fun s hs => (rowSpace s).mpr (small s hs)) ty
    exact topRead.trans ((preserve a a Y Y' aa yy).symm.trans rowRead.symm)
  have same : M.mem T U ↔ M.mem T Q :=
    ⟨fun hit => (common (fun s hs => (topSpace s).mp (((topMeasure T).mp hit).1 s hs))).mp hit,
      fun hit => (common (fun s hs => (rowSpace s).mp (((rowMeasure T).mp hit).1 s hs))).mpr hit⟩
  refine same.trans ⟨fun hit => ⟨Q, aQ, hit⟩, ?_⟩
  rintro ⟨Q', aQ', hit⟩
  exact (rowFamily.1.2 a Q' Q aQ' aQ) ▸ hit

/-- 用原行池、内部支撑界和原派生图构造同一个主动壳中的请求及短应用序列。 -/
theoremₛ sharp4MOmega_active_sequence_window_l
    {ω E α X κ₀ κ L F zero one A B D j C₀ C V R₀ R θ₀ θ i S : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d E α X) (tb : M.TransitiveSet B)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (family : Em_source_d ω κ L X F) (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j)
    (fixed : ∀ n, M.mem n ω → M.PairMember (kp_pair_l (ZF.modelsKP Z)) n n j) (hz : M.mem zero ω) (ho : M.mem one ω)
    (ww : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ω ω j) (kk : M.PairMember (kp_pair_l (ZF.modelsKP Z)) κ₀ κ j) (cc : M.PairMember (kp_pair_l (ZF.modelsKP Z)) C₀ C j)
    (rr : M.PairMember (kp_pair_l (ZF.modelsKP Z)) R₀ R j) (ss : M.PairMember (kp_pair_l (ZF.modelsKP Z)) θ₀ θ j)
    (tc : M.TransitiveSet C) (wC : M.mem ω C) (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V)
    (oθ : M.IsOrdinal θ) (θL : M.MemberSubset θ L)
    (topFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) i) (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) i κ L S F)
    (seeds : ∀ r ξ l H G, M.mem r R → M.mem r E → M.mem ξ θ →
      Rd_triple_d r l κ H → M.IsOrdinal l → M.mem ξ l →
      Momega_support_cut_d ω ξ H G → It_local_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ ξ G →
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ C i H) :
    ∃ J J' V₀ G, M.mem J B ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) J J' j ∧
      (∀ q, M.mem q J' ↔ ∃ r ξ, KPair_d M q r ξ ∧ M.mem r R ∧ M.mem r E ∧
        M.mem ξ θ ∧ Momega_window_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ r ξ) ∧
      (∀ p, M.mem p J ↔ ∃ s ξ₀ r ξ, KPair_d M p s ξ₀ ∧
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) s r j ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) ξ₀ ξ j ∧
        M.mem r R ∧ M.mem r E ∧ M.mem ξ θ ∧ Momega_window_row_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ r ξ) ∧
      (∀ p, M.mem p J → ∃ s ξ₀, KPair_d M p s ξ₀ ∧
        Momega_source_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω E κ L F C V j s ξ₀) ∧
      M.mem G B ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G J C₀ ∧ M.TransitiveSet C₀ ∧
      (∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C₀ V₀) ∧
      (∀ p K, Rd_entry_d p K G ↔ M.mem p J ∧
        ∃ s ξ₀, KPair_d M p s ξ₀ ∧ Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C₀ V₀ s ξ₀ K) ∧
      ∀ p K, Rd_entry_d p K G → ∃ s ξ₀ l k H v t,
        KPair_d M p s ξ₀ ∧ Rd_triple_d s l k H ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) k κ j ∧
        Momega_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω C₀ V₀ s ξ₀ K ∧
        M.mem v B ∧ It_payload_d v k ξ₀ K ∧ KPair_d M t zero s ∧ M.mem t D ∧
        Momega_active_measure_d ω C₀ D one ξ₀ K := by
  obtain_dep ⟨J, J', jB, jj, target, source⟩ := momega_active_request_window_l Z oa lev tb
    active ne emb (fixed zero hz) ww kk cc rr ss tc code
  have requests : ∀ p, M.mem p J → ∃ s ξ₀, KPair_d M p s ξ₀ ∧
      Momega_source_short_row_d (kp_pair_l (ZF.modelsKP Z)) ω E κ L F C V j s ξ₀ := by
    intro p hp
    obtain_dep ⟨s, ξ₀, r, ξ, pair₀, sr, ξξ, rR, rE, ξθ, l, H, K, row, ol, short, cut, localShort⟩ :=
      (source p).mp hp
    have ξL : M.MemberSubset ξ L := fun x hx => θL x (oθ.transitive ξ ξθ x hx)
    have seed := seeds r ξ l H K rR rE ξθ row ol short cut localShort
    exact ⟨s, ξ₀, pair₀, r, l, ξ, H, K, sr, ξξ, rE, row, ol, short, ξL, localShort, cut,
      seed.agreement_l Z topFn top ξL⟩
  obtain_dep ⟨V₀, G, gB, fn, tc₀, code₀, read, certificates⟩ :=
    sharp4MOmega_active_sequence_l Z hw oa lev tb active ne family emb fixed hz ho ww cc tc wC code jB requests
  exact ⟨J, J', V₀, G, jB, jj, target, source, requests, gB, fn, tc₀, code₀, read, certificates⟩

end YesMetaZFC.SetTheory.InnerModel
