import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ActiveHullWeakTrace
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullWitnessRecord

/-! # 弱迹覆盖局部顶查询时构造原见证记录 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ momega_active_local_cut_mem_l {α X E F zero one A U D V J : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (zeroX : M.mem zero X) (uX : M.mem U X) (tu : M.TransitiveSet U)
    (cut : Ra_cut_d A U D) (jX : M.mem J X) (weak : Ra_cut_d A V J)
    (cover : ∀ p a T q B, M.mem p U → KPair_d M p one q → KPair_d M q a T →
      Rd_entry_d a B F → M.mem T B → M.mem p V) : M.mem D X := by
  let K := ZF.models_kpi_l Z
  have closed := ja_value_closed_l K oa source
  have tx := ja_value_trans_l K source
  obtain_dep ⟨D₀, passive⟩ := ra_cut_exists_l (ZF.modelsKP Z) E U
  have d₀X := closed.2 U uX D₀ passive
  obtain_dep ⟨O, oX, sing⟩ := closed.1.exists_l (ZF.modelsKP Z) .pair zeroX zeroX zeroX
  obtain_dep ⟨B, bX, prod⟩ := ja_prod_l (ZF.modelsKP Z) closed.1 oX d₀X
  let φ : Delta0UnarySchema 2 := {
    code := .disj (.mem 0 1) (.mem 0 2)
    delta0 := .disj (.mem _ _) (.mem _ _) }
  let ρ : Env M 2 := ⟨Fin.cases B (fun _ => J), fun _ => J⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ M.mem p B ∨ M.mem p J := by
    change Formula.satisfies (ρ.push p) (.disj (.mem .newest (.bound 1)) (.mem .newest (.bound 2))) ↔ _
    exact (Formula.satisfies_disj_iff (ρ.push p) _ _).trans
      (or_congr (Formula.satisfies_mem_iff (ρ.push p) .newest (.bound 1))
        (Formula.satisfies_mem_iff (ρ.push p) .newest (.bound 2)))
  have params : ∀ l, M.mem (ρ.bound l) X :=
    Fin.cases bX (Fin.cases jX (fun l => l.elim0))
  obtain_dep ⟨W, wX, read⟩ := ja_separation_l Z oa source uX φ ρ params
  have hits p (pu : M.mem p U) : (M.mem p B ∨ M.mem p J) ↔ M.mem p A := by
    have px := tx U uX p pu
    constructor
    · rintro (pb | pj)
      · obtain_dep ⟨z, hz, x, xd, tag⟩ := (prod p).mp pb
        have eq : z = zero := ((sing z).mp hz).elim id id
        subst z
        obtain ⟨xu, xe⟩ := ((ra_cut_iff_l.mp passive) x).mp xd
        exact (active.sequence_l ne px (tx U uX x xu) tag).mpr xe
      · exact (((ra_cut_iff_l.mp weak) p).mp pj).2
    · intro pa
      rcases ((active p).mp pa).2 with ⟨x, _, xe, tag⟩ |
        ⟨a, T, q, H, _, _, tag, pair, row, ht⟩
      · have xu := (tag.mem_l M tu pu).2
        have xd := ((ra_cut_iff_l.mp passive) x).mpr ⟨xu, xe⟩
        exact Or.inl ((prod p).mpr ⟨zero, (sing zero).mpr (.inl rfl), x, xd, tag⟩)
      · exact Or.inr (((ra_cut_iff_l.mp weak) p).mpr ⟨cover p a T q H pu tag pair row ht, pa⟩)
  have eq : W = D := Z.1.eq_of_same_members W D (fun p =>
    (read p).trans ((and_congr_right fun pu => (sat p).trans (hits p pu)).trans
      ((ra_cut_iff_l.mp cut) p).symm))
  exact eq ▸ wX

/-- 真实局部反射的顶查询可由同层长 κ 测试列覆盖时，原五字段记录在层内形成。
输出保留原局部载体与原谓词迹，可以直接送原记录的读回证明。 -/
theoremₛ sharp4MOmega_weak_trace_local_record_l
    {ω E P B α β μ X Y j κ k K R ξ L S₀ F zero one A g C
      U D e S u a i s x : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y) (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (zeroX : M.mem zero X) (oneX : M.mem one X) (ξX : M.mem ξ X) (support : M.MemberSubset ξ L)
    (gX : M.mem g X) (cX : M.mem C X) (gfn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g κ C)
    (onto : ∀ T, M.mem T C → ∃ i, M.mem i κ ∧ Rd_entry_d i T g)
    (uX : M.mem U X) (tu : M.TransitiveSet U) (cut : Ra_cut_d A U D)
    (localShape : Spred_d (kp_pair_l (ZF.modelsKP Z)) e U D S) (aX : M.mem a X) (uu : M.mem u U)
    (iw : M.mem i ω) (xu : M.mem x U) (localTrue : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω e U u a i s x)
    (queries : ∀ p b T q H, M.mem p U → KPair_d M p one q → KPair_d M q b T →
      Rd_entry_d b H F → M.mem T H → (∃ n, M.mem n ω ∧ Fn0_d n ξ b) ∧ M.mem T C) :
    ∃ w v, M.mem w X ∧ v 0 = x ∧ v 1 = U ∧ v 2 = D ∧
      Momega_witness_record_d (ZF.modelsKP Z) A u a i s w v := by
  obtain_dep ⟨V, J, _, jX, weak, mark⟩ := sharp4MOmega_weak_top_trace_l Z lim ob ab source target sourceCode
    acceptable height μY large emb crit derived family active ne oneX ξX support gX cX gfn onto
  have cover p b T q H (pu : M.mem p U) (tag : KPair_d M p one q) (pair : KPair_d M q b T)
      (row : Rd_entry_d b H F) (hit : M.mem T H) : M.mem p V := by
    obtain ⟨finite, tests⟩ := queries p b T q H pu tag pair row hit
    exact (mark p).mpr ⟨b, T, q, finite, tests, tag, pair⟩
  have dX := momega_active_local_cut_mem_l Z lim.1 source active ne zeroX uX tu cut jX weak cover
  have sX := ja_rel_mem_l Z lim.1 source uX dX localShape
  obtain_dep ⟨W, wX, witness⟩ := ja_fw_local_l Z sourceCode.omega lim.1 source uX sX aX
    localShape.1 uu iw xu localTrue
  let v : Fin 5 → M.Domain := fun l => [x, U, D, S, W].get l
  have fields : ∀ l, M.mem (v l) X :=
    Fin.cases (sourceCode.transitive U uX x xu)
      (Fin.cases uX (Fin.cases dX (Fin.cases sX (Fin.cases wX (fun l => l.elim0)))))
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) lim.1 source).1
  obtain_dep ⟨p, tuple⟩ := rt_tuple_exists_l (ZF.modelsKP Z) v
  have pX := rd_tuple_mem_l (ZF.modelsKP Z) cl tuple fields
  obtain_dep ⟨T, tX, tt, pt⟩ := ja_transitive_enclosure_l Z source pX
  obtain_dep ⟨w, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total T p
  have wX := cl .opair T p T tX pX tX w (rd_opair_value_l Z.1 tag)
  exact ⟨w, v, wX, rfl, rfl, rfl, T, p, tag, Rt_tuple_d.members_l (v := v) tuple tt pt, tuple, cut,
    tu, uu, xu, ra_rel_of_spred_l Z localShape, witness⟩

end YesMetaZFC.SetTheory.InnerModel
