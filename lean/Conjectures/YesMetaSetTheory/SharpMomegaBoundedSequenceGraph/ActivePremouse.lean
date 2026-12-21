import Conjectures.YesMetaSetTheory.SharpMomegaBoundedSequenceGraph.ActiveHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation
import Conjectures.YesMetaSetTheory.SharpMomegaBoundedSequenceGraph.IndexedTreeCut
import YesMetaZFC.SetTheory.LargeCardinal.Extender.LocalFormula

/-! # Steel §3.2 主动壳中的指定短扩张子

被动序列行保留完成图的 Jensen 索引。短应用图保留同一临界点，按实际有限
支撑限制完成图，其测度在主动标签上与原顶扩张子逐项比较。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

section Support
variable (ext : Extensional M)

private set_predicate Momega_support_row_d / momega_support_row_m (ω ξ p) in M using ext :=
  ⟪∃ b ∈ p, ∃ a ∈ b, ∃ c ∈ p, ∃ U ∈ c,
    kpair0_sat_l(p, a, U) ∧ (∃ n ∈ ω, fn0_sat_l(n, ξ, a))⟫

/-- Steel 应用图的限制保留整条测度行，截去超出支撑界的行。 -/
set_predicate Momega_support_cut_d / momega_support_cut_m (ω ξ H G) in M using ext :=
  ⟪G ⊆ H ∧ (∀ p ∈ H, p ∈ G ↔ Momega_support_row_d(ω, ξ, p))⟫

end Support

private theorem momega_support_row_delta_l {d} (ω ξ p : Term d) :
    (momega_support_row_m ω ξ p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.existsMem _ (fn0_delta_l ..))))))

private theorem momega_support_cut_delta_l {d} (ω ξ H G : Term d) :
    (momega_support_cut_m ω ξ H G).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (momega_support_row_delta_l ..)))

private theorem momega_support_row_at_l {ω ξ p a U : M.Domain} (pair : KPair_d M p a U) :
    Momega_support_row_d ω ξ p ↔ ∃ n, M.mem n ω ∧ Fn0_d n ξ a := by
  constructor
  · rintro ⟨b, _, x, _, c, _, V, _, h, n, hn, ha⟩
    exact ⟨n, hn, (kpair_injective_l M h pair).1 ▸ ha⟩
  · intro ha
    obtain ⟨b, hb, hab⟩ := (kpair_union_l M pair a).mpr (Or.inl rfl)
    obtain ⟨c, hc, hUc⟩ := (kpair_union_l M pair U).mpr (Or.inr rfl)
    exact ⟨b, hb, a, hab, c, hc, U, hUc, pair, ha⟩

/-- 截取图逐行给出 `Steel_indexed_application_d` 所需的严格支撑限制。 -/
theoremₛ Momega_support_cut_d.entry_l {ω ξ H G a U : M.Domain}
    (cut : Momega_support_cut_d ω ξ H G) :
    Rd_entry_d a U G ↔ (∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧ Rd_entry_d a U H := by
  constructor
  · rintro ⟨p, pair, pG⟩
    have pH := cut.1 p pG
    exact ⟨(momega_support_row_at_l pair).mp ((cut.2 p pH).mp pG), p, pair, pH⟩
  · rintro ⟨ha, p, pair, pH⟩
    exact ⟨p, pair, (cut.2 p pH).mpr ((momega_support_row_at_l pair).mpr ha)⟩

/-- `ex_restrict_l` 给出的实际行方程可直接作为壳回拉所用的有界截取证书。 -/
theoremₛ Momega_support_cut_d.of_entries_l (ext : Extensional M) {ω ξ H G : M.Domain}
    (rows : ∀ p, M.mem p G → ∃ a U, KPair_d M p a U)
    (read : ∀ a U, Rd_entry_d a U G ↔ (∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧ Rd_entry_d a U H) :
    Momega_support_cut_d ω ξ H G := by
  have forward p (hp : M.mem p G) : M.mem p H ∧ Momega_support_row_d ω ξ p := by
    obtain_dep ⟨a, U, pPair⟩ := rows p hp
    obtain_dep ⟨ha, q, qPair, qH⟩ := (read a U).mp ⟨p, pPair, hp⟩
    exact ⟨kpair_unique_l M ext qPair pPair ▸ qH, (momega_support_row_at_l pPair).mpr ha⟩
  refine ⟨fun p hp => (forward p hp).1, fun p hp => ⟨fun pG => (forward p pG).2, ?_⟩⟩
  rintro ⟨b, _, a, _, c, _, U, _, pPair, ha⟩
  obtain_dep ⟨q, qPair, qG⟩ := (read a U).mpr ⟨ha, p, pPair, hp⟩
  exact kpair_unique_l M ext qPair pPair ▸ qG

private theorem momega_support_cut_unique_l (ext : Extensional M) {ω ξ H G G' : M.Domain}
    (h : Momega_support_cut_d ω ξ H G) (g : Momega_support_cut_d ω ξ H G') : G = G' :=
  ext.eq_of_same_members G G' (fun p => ⟨fun hp => (g.2 p (h.1 p hp)).mpr ((h.2 p (h.1 p hp)).mp hp),
    fun hp => (h.2 p (g.1 p hp)).mpr ((g.2 p (g.1 p hp)).mp hp)⟩)

variable (Z : M.Models ZF)

private theoremₛ momega_hull_rud_l {B D X A c R d S j : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d X A S)
    (e : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j src.1 dst.1) (tb : M.TransitiveSet B)
    (tx : M.TransitiveSet X) (cl : Rd_closed_d X) : Rd_closed_d B := by
  intro rule x y z hx hy hz w hw
  obtain_dep ⟨x', hx', xx⟩ := e.inject.1.2.2 x hx
  obtain_dep ⟨y', hy', yy⟩ := e.inject.1.2.2 y hy
  obtain_dep ⟨z', hz', zz⟩ := e.inject.1.2.2 z hz
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) 3 :=
    ⟨Fin.cases ⟨x, hx⟩ (Fin.cases ⟨y, hy⟩ (fun _ => ⟨z, hz⟩)), fun _ => ⟨x, hx⟩⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) dst.1.2.1) 3 :=
    ⟨Fin.cases ⟨x', hx'⟩ (Fin.cases ⟨y', hy'⟩ (fun _ => ⟨z', hz'⟩)), fun _ => ⟨x', hx'⟩⟩
  let φ := jc_rud_s rule
  have read (r : Env M 3) v : φ.toUnarySchema.denote r v ↔ Rd_fun_d rule (r.bound 0) (r.bound 1) (r.bound 2) v := by
    simp only [schema_read, φ, jc_rud_s, rd_graph_sat_l (ZF.modelsKP Z)] <;> rfl
  obtain_dep ⟨v, hv, hval⟩ := cl.exists_l (ZF.modelsKP Z) rule hx' hy' hz'
  have tr := e.source (.existsE (pr_base_m φ.code.erase)) (pr_base_closed_l _ φ.code.closed)
    (.existsE (.bounded (.pure φ.delta0))) ρ η (Fin.cases xx (Fin.cases yy (fun _ => zz)))
  obtain_dep ⟨w', hw', hwval⟩ := (pr_exists_base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src tb ρ φ).mp (tr.mpr
    ((pr_exists_base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) dst tx η φ).mpr ⟨v, hv, (read (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := dst) η) v).mpr hval⟩))
  exact rd_fun_unique_l Z.1 ((read (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := src) ρ) w').mp hwval) hw ▸ hw'

private theoremₛ momega_pair_image_l {B D X A c R d S j x y x' y' : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d X A S)
    (e : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j src.1 dst.1) (tb : M.TransitiveSet B)
    (tx : M.TransitiveSet X) (cl : Rd_closed_d B)
    (xx : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x x' j) (yy : M.PairMember (kp_pair_l (ZF.modelsKP Z)) y y' j) :
    ∃ p p', M.PairMember (kp_pair_l (ZF.modelsKP Z)) p p' j ∧ KPair_d M p x y ∧ KPair_d M p' x' y' := by
  obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total x y
  have hx := e.inject.1.input_mem_of_pairMember xx
  have hy := e.inject.1.input_mem_of_pairMember yy
  have pB := cl .opair x y x hx hy hx p (rd_opair_value_l Z.1 pair)
  obtain_dep ⟨p', _, pp⟩ := e.inject.1.2.2 p pB
  exact ⟨p, p', pp, pair, (e.s0_l.kpair_l (ZF.modelsKP Z) src dst tb tx xx yy pp).mp pair⟩

private theoremₛ momega_row_reflect_l {B D X A c R d S j r r' lam κ H : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d X A S)
    (e : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j src.1 dst.1) (tb : M.TransitiveSet B) (tx : M.TransitiveSet X)
    (rr : M.PairMember (kp_pair_l (ZF.modelsKP Z)) r r' j) (row : Rd_triple_d r' lam κ H) :
    ∃ l k F, M.PairMember (kp_pair_l (ZF.modelsKP Z)) l lam j ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) k κ j ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) F H j ∧
      Rd_triple_d r l k F := by
  obtain_dep ⟨s, hs, hr⟩ := row
  obtain_dep ⟨l, t, ll, tt, rl⟩ := e.s0_l.kpair_preimage_l (ZF.modelsKP Z) src dst tb tx rr hr
  obtain_dep ⟨k, F, kk, FF, kt⟩ := e.s0_l.kpair_preimage_l (ZF.modelsKP Z) src dst tb tx tt hs
  exact ⟨l, k, F, ll, kk, FF, t, kt, rl⟩

private theoremₛ momega_local_cut_reflect_l {B D X A c R d S j C₀ C ω κ₀ κ ξ₀ ξ H₀ H G V : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d X A S)
    (e : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j src.1 dst.1) (tb : M.TransitiveSet B) (tx : M.TransitiveSet X)
    (cc : M.PairMember (kp_pair_l (ZF.modelsKP Z)) C₀ C j) (ww : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ω ω j) (kk : M.PairMember (kp_pair_l (ZF.modelsKP Z)) κ₀ κ j)
    (ss : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ξ₀ ξ j) (hh : M.PairMember (kp_pair_l (ZF.modelsKP Z)) H₀ H j) (tc : M.TransitiveSet C)
    (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V) (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ ξ G)
    (cut : Momega_support_cut_d ω ξ H G) :
    ∃ V₀ G₀, M.PairMember (kp_pair_l (ZF.modelsKP Z)) G₀ G j ∧ M.TransitiveSet C₀ ∧
      It_local_d (kp_pair_l (ZF.modelsKP Z)) ω C₀ V₀ κ₀ ξ₀ G₀ ∧ (∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C₀ V₀) ∧
      Momega_support_cut_d ω ξ₀ H₀ G₀ := by
  have tc₀ := (e.s0_l.transitive_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx cc).mpr tc
  have fields := loc
  obtain_dep ⟨wC, _, _, gC, _⟩ := fields
  have wC₀ := (e.s0_l.mem_l (ZF.modelsKP Z) src dst ww cc).mpr wC
  obtain_dep ⟨b₀, V₀, sm⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨ω, wC₀⟩
  let φ : Formula 1 6 := .conj (momega_support_cut_m (.bound 3) (.bound 2) (.bound 1) .newest)
    (ex_local_m (.bound 3) (.bound 4) (.bound 2) (.bound 5) .newest)
  have dφ : φ.IsDelta0 := .conj (momega_support_cut_delta_l ..) (ex_local_delta_l ..)
  have cφ : φ.FreeClosed := ⟨momega_support_cut_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    ex_local_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl⟩
  let env (H ξ κ C : M.Domain) : Env M 5 :=
    ⟨Fin.cases H (Fin.cases ξ (Fin.cases ω (Fin.cases κ (fun _ => C)))), fun _ => ω⟩
  have read (ρ : Env M 5) (g : M.Domain) {Q : M.Domain} (t : M.TransitiveSet (ρ.bound 4))
      (model : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b (ρ.bound 4) Q) : Formula.satisfies (ρ.push g) φ ↔
      Momega_support_cut_d (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) g ∧
        It_local_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 2) (ρ.bound 4) Q (ρ.bound 3) (ρ.bound 1) g := by
    change Formula.satisfies (ρ.push g) (.conj
      (momega_support_cut_m (.bound 3) (.bound 2) (.bound 1) .newest)
      (ex_local_m (.bound 3) (.bound 4) (.bound 2) (.bound 5) .newest)) ↔ _
    rw [Formula.satisfies_conj_iff]
    exact and_congr (momega_support_cut_sat_l Z.1 (ρ.push g) (.bound 3) (.bound 2) (.bound 1) .newest)
      (ex_local_sat_l (kp_pair_l (ZF.modelsKP Z)) (ρ.push g) (.bound 3) (.bound 4) (.bound 2) (.bound 5) .newest t model)
  let ρ := env H₀ ξ₀ κ₀ C₀
  let η := env H ξ κ C
  have rep : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (ρ.bound i) (η.bound i) j :=
    Fin.cases hh (Fin.cases ss (Fin.cases ww (Fin.cases kk (fun _ => cc))))
  let ψ := Formula.existsMem (.bound 4 : Term 5) φ
  have dψ : ψ.IsDelta0 := .existsMem _ dφ
  have cψ : ψ.FreeClosed := (Formula.existsMem_freeClosed ..).mpr ⟨rfl, cφ⟩
  have target : Formula.satisfies η ψ := (Formula.satisfies_existsMem_iff ..).mpr
    ⟨G, gC, (read η G tc code).mpr ⟨cut, loc⟩⟩
  have pull := e.s0_l.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx dψ cψ ρ η rep
  obtain_dep ⟨G₀, gC₀, hG₀⟩ := (Formula.satisfies_existsMem_iff ..).mp (pull.mpr target)
  have localSpec := (read ρ G₀ tc₀ ⟨b₀, sm⟩).mp hG₀
  obtain_dep ⟨G', _, gg⟩ := e.inject.1.2.2 G₀ (tb C₀ (e.inject.1.input_mem_of_pairMember cc) G₀ gC₀)
  have move := e.s0_l.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx dφ cφ (ρ.push G₀) (η.push G') (Fin.cases gg rep)
  have cut' := ((read η G' tc code).mp (move.mp hG₀)).1
  exact ⟨V₀, G₀, momega_support_cut_unique_l Z.1 cut' cut ▸ gg, tc₀, localSpec.2, ⟨b₀, sm⟩, localSpec.1⟩

private theoremₛ momega_support_fn_image_l {B D X A c R d S j n ξ ξ' a a' : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d X A S)
    (e : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j src.1 dst.1) (tb : M.TransitiveSet B) (tx : M.TransitiveSet X)
    (nn : M.PairMember (kp_pair_l (ZF.modelsKP Z)) n n j) (ss : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ξ ξ' j) (aa : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a a' j)
    (ha : Fn0_d n ξ a) : Fn0_d n ξ' a' := by
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  let env (ξ a : M.Domain) : Env M 3 := ⟨Fin.cases n (Fin.cases ξ (fun _ => a)), fun _ => n⟩
  have tr := e.s0_l.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx (p := φ) (fn0_delta_l ..)
    (fn0_m_freeClosed _ _ _ rfl rfl rfl) (env ξ a) (env ξ' a') (Fin.cases nn (Fin.cases ss (fun _ => aa)))
  exact (fn0_sat_l Z.1 ..).mp (tr.mp ((fn0_sat_l Z.1 ..).mpr ha))

private theoremₛ momega_short_hit_image_l {B D X A c R d S j C C' a a' T T' G G' : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d X A S)
    (e : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j src.1 dst.1) (tb : M.TransitiveSet B) (tx : M.TransitiveSet X)
    (cc : M.PairMember (kp_pair_l (ZF.modelsKP Z)) C C' j) (aa : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a a' j)
    (tt : M.PairMember (kp_pair_l (ZF.modelsKP Z)) T T' j) (gg : M.PairMember (kp_pair_l (ZF.modelsKP Z)) G G' j) :
    (∃ U, M.mem U C ∧ Rd_entry_d a U G ∧ M.mem T U) ↔
      ∃ U, M.mem U C' ∧ Rd_entry_d a' U G' ∧ M.mem T' U := by
  let φ : Formula 1 4 := Formula.existsMem (.bound 3)
    (.conj (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest))
  let env (a T G C : M.Domain) : Env M 4 :=
    ⟨Fin.cases a (Fin.cases T (Fin.cases G (fun _ => C))), fun _ => a⟩
  have read a T G C : Formula.satisfies (env a T G C) φ ↔
      ∃ U, M.mem U C ∧ Rd_entry_d a U G ∧ M.mem T U := by
    simp only [φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_mem_iff] <;> rfl
  have tr := e.s0_l.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) src dst tb tx (p := φ)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (env a T G C) (env a' T' G' C') (Fin.cases aa (Fin.cases tt (Fin.cases gg (fun _ => cc))))
  exact (read a T G C).symm.trans (tr.trans (read a' T' G' C'))

/-- 同一主动壳回拉一个指定的被动序列行及其短应用。完成图保留 Jensen 索引，
短图保留 Steel 支撑界，并且每个低层测度测试都由壳的实际主动标记读回。 -/
theoremₛ sharp4MOmega_active_premouse_row_l
    {ω E α X κ L F zero one A B D j C₀ C V s r lam ξ₀ ξ H G : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d E α X) (tb : M.TransitiveSet B)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (family : Em_source_d ω κ L X F) (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j)
    (fixed : ∀ n, M.mem n ω → M.PairMember (kp_pair_l (ZF.modelsKP Z)) n n j) (hz : M.mem zero ω) (ho : M.mem one ω)
    (ww : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ω ω j) (cc : M.PairMember (kp_pair_l (ZF.modelsKP Z)) C₀ C j)
    (ss : M.PairMember (kp_pair_l (ZF.modelsKP Z)) ξ₀ ξ j) (sr : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s r j)
    (rE : M.mem r E) (full : Rd_triple_d r lam κ H) (ol : M.IsOrdinal lam)
    (short : M.mem ξ lam) (bound : M.MemberSubset ξ L)
    (tc : M.TransitiveSet C) (code : ∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C V)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω C V κ ξ G) (cut : Momega_support_cut_d ω ξ H G)
    (agree : ∀ n a T U, M.mem n ω → Fn0_d n ξ a → M.mem T C → Rd_entry_d a U F →
      (M.mem T U ↔ ∃ Q, Rd_entry_d a Q H ∧ M.mem T Q)) :
    ∃ l k H₀ G₀ V₀ v t,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) l lam j ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) k κ j ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) H₀ H j ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) G₀ G j ∧
      Rd_triple_d s l k H₀ ∧ M.IsOrdinal l ∧ M.mem ξ₀ l ∧ M.TransitiveSet C₀ ∧
      (∃ b, Smem_d (kp_pair_l (ZF.modelsKP Z)) b C₀ V₀) ∧ It_local_d (kp_pair_l (ZF.modelsKP Z)) ω C₀ V₀ k ξ₀ G₀ ∧
      M.mem v B ∧ It_payload_d v k ξ₀ G₀ ∧ KPair_d M t zero s ∧ M.mem t D ∧
      (∀ a U, Rd_entry_d a U G₀ ↔ (∃ n, M.mem n ω ∧ Fn0_d n ξ₀ a) ∧ Rd_entry_d a U H₀) ∧
      (∀ i b A₀ Q P S₀ E₀, Rd_entry_d i b Q → Rd_entry_d i A₀ S₀ → Rd_entry_d i s P →
        M.mem s A₀ → Rd_entry_d i v E₀ → Steel_indexed_application_d ω Q E₀ S₀ P i l) ∧
      ∀ n a T, M.mem n ω → Fn0_d n ξ₀ a → M.mem T C₀ →
        ∃ p q a' T' U, M.mem p B ∧ KPair_d M p one q ∧ KPair_d M q a T ∧
          M.PairMember (kp_pair_l (ZF.modelsKP Z)) a a' j ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) T T' j ∧ Rd_entry_d a' U F ∧
          (M.mem p D ↔ ∃ Q, M.mem Q C₀ ∧ Rd_entry_d a Q G₀ ∧ M.mem T Q) ∧
          (M.mem p D ↔ M.mem T' U) := by
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K lev
  have cl := (ja_value_closed_l K oa lev).1
  obtain_dep ⟨c, R, d, S, src, dst, e⟩ := emb
  have clB := momega_hull_rud_l Z src dst e tb tx cl
  obtain_dep ⟨l, k, H₀, ll, kk, hh, row⟩ := momega_row_reflect_l Z src dst e tb tx sr full
  obtain_dep ⟨V₀, G₀, gg, tc₀, loc₀, code₀, cut₀⟩ :=
    momega_local_cut_reflect_l Z src dst e tb tx cc ww kk ss hh tc code loc cut
  obtain_dep ⟨t, t', tt, tag, tag'⟩ := momega_pair_image_l Z src dst e tb tx clB (fixed zero hz) sr
  have markedImage := (active.sequence_l ne (e.inject.1.output_mem_of_pairMember tt)
    (e.inject.1.output_mem_of_pairMember sr) tag').mpr rE
  have tD := (e.s0_l.pred_l (ZF.modelsKP Z) src dst tt).mpr markedImage
  obtain_dep ⟨u, _, uu, pair, _⟩ := momega_pair_image_l Z src dst e tb tx clB ss gg
  obtain_dep ⟨v, _, vv, pay, _⟩ := momega_pair_image_l Z src dst e tb tx clB kk uu
  have ordinal := (e.s0_l.ordinal_l (ZF.modelsKP Z) src dst tb tx ll).mpr ol
  have below := (e.s0_l.mem_l (ZF.modelsKP Z) src dst ss ll).mpr short
  have payload : It_payload_d v k ξ₀ G₀ := ⟨u, pay, pair⟩
  refine ⟨l, k, H₀, G₀, V₀, v, t, ll, kk, hh, gg, row, ordinal, below, tc₀, code₀, loc₀,
    e.inject.1.input_mem_of_pairMember vv, payload, tag, tD, fun _ _ => cut₀.entry_l, ?_, ?_⟩
  · intro i b A₀ Q P S₀ E₀ model rowSet select member move
    exact ⟨b, A₀, s, v, k, ξ₀, G₀, H₀, model, rowSet, select, member, row, move, payload, ordinal,
      Or.inr ⟨below, fun _ _ => cut₀.entry_l⟩⟩
  · intro n a T hn ha TC
    have cB := e.inject.1.input_mem_of_pairMember cc
    have ξB := e.inject.1.input_mem_of_pairMember ss
    have aB := rd_finite_seq_mem_l Z hw clB ξB hn
      (fn0_function_l (ZF.modelsKP Z) (ha.mono_target_l (tb ξ₀ ξB)))
    obtain_dep ⟨a', a'X, aa⟩ := e.inject.1.2.2 a aB
    obtain_dep ⟨T', T'X, TT⟩ := e.inject.1.2.2 T (tb C₀ cB T TC)
    have ha' := momega_support_fn_image_l Z src dst e tb tx (fixed n hn) ss aa ha
    obtain_dep ⟨U, aU⟩ := family.total n a' hn (ha'.mono_target_l bound)
    obtain_dep ⟨q, q', qq, pair, pair'⟩ := momega_pair_image_l Z src dst e tb tx clB aa TT
    obtain_dep ⟨p, p', pp, tag, tag'⟩ := momega_pair_image_l Z src dst e tb tx clB (fixed one ho) qq
    have measure := (e.s0_l.pred_l (ZF.modelsKP Z) src dst pp).trans (active.measure_l ne family aU
      (e.inject.1.output_mem_of_pairMember pp) a'X T'X tag' pair')
    have T'C := (e.s0_l.mem_l (ZF.modelsKP Z) src dst TT cc).mp TC
    obtain_dep ⟨_, _, _, gC, _⟩ := loc
    have topToShort : M.mem T' U ↔ ∃ Q, M.mem Q C ∧ Rd_entry_d a' Q G ∧ M.mem T' Q :=
      (agree n a' T' U hn ha' T'C aU).trans ⟨fun ⟨Q, aq, hit⟩ => by
        have aq' := cut.entry_l.mpr ⟨⟨n, hn, ha'⟩, aq⟩
        exact ⟨Q, (rd_entry_transitive_l tc gC aq').2, aq', hit⟩,
        fun ⟨Q, _, aq, hit⟩ => ⟨Q, (cut.entry_l.mp aq).2, hit⟩⟩
    have trace := measure.trans (topToShort.trans (momega_short_hit_image_l Z src dst e tb tx cc aa TT gg).symm)
    exact ⟨p, q, a', T', U, e.inject.1.input_mem_of_pairMember pp, tag, pair, aa, TT, aU, trace, measure⟩

end YesMetaZFC.SetTheory.InnerModel
