import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefLaws
import YesMetaZFC.Model.SetTheory.LevyReflection.Closure

/-! # 相对 Def 层在背景中的共尾秩切片 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}}

def Jrdef_member_d {C : OrderedPairConvention} (I : C.Interpretation M)
    (ω S x : M.Domain) : Prop :=
  ∃ a D, M.IsOrdinal a ∧ Jrdef_value_d I ω S a D ∧ M.mem x D

private def jrdef_parameters_l (ω S : M.Domain) : Env M 2 :=
  ⟨Fin.cases ω (fun _ => S), fun _ => S⟩

private noncomputable def jrdef_occurs_body_l : Formula 1 4 :=
  .conj (KP.ord0_m .newest) (.existsE (.conj
    (jrdef_value_m (C := kpair_convention_l) (.bound 3) (.bound 4) (.bound 1) .newest)
    (.mem (.bound 2) .newest)))

private theorem jrdef_occurs_closed_l : jrdef_occurs_body_l.FreeClosed :=
  ⟨KP.ord0_m_freeClosed _ rfl,
    jrdef_value_m_freeClosed _ _ _ _ rfl rfl rfl rfl, ⟨rfl, rfl⟩⟩

private noncomputable def jrdef_occurs_s : UnarySchema 3 :=
  ⟨closedₛ[jrdef_occurs_closed_l] jrdef_occurs_body_l⟩

variable (Z : M.Models ZF)

private theorem jrdef_occurs_read_l (ω S x b : M.Domain) :
    jrdef_occurs_s.denote ((jrdef_parameters_l ω S).push x) b ↔
      M.IsOrdinal b ∧ ∃ U, Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S b U ∧ M.mem x U := by
  simp only [jrdef_occurs_s, schema_read, jrdef_occurs_body_l, Formula.satisfies_conj_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_mem_iff, KP.ord0_sat_l (ZF.modelsKP Z),
    jrdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1] <;> rfl

private noncomputable def jrdef_bound_body_l : Formula 1 4 :=
  .existsE (.conj
    (jrdef_value_m (C := kpair_convention_l) (.bound 3) (.bound 4) (.bound 2) .newest)
    (jdef_step_m (𝒞 := kpair_convention_l) (.bound 3) .newest (.bound 1)))

private theorem jrdef_bound_closed_l : jrdef_bound_body_l.FreeClosed :=
  ⟨jrdef_value_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    jdef_step_m_freeClosed _ _ _ rfl rfl rfl⟩

private noncomputable def jrdef_bound_s : UnarySchema 3 :=
  ⟨closedₛ[jrdef_bound_closed_l] jrdef_bound_body_l⟩

private theorem jrdef_bound_read_l (ω S b D : M.Domain) :
    jrdef_bound_s.denote ((jrdef_parameters_l ω S).push b) D ↔
      ∃ U, Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S b U ∧ Jdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U D := by
  let η := (((jrdef_parameters_l ω S).push b).push D)
  refine (UnarySchema.read_open jrdef_bound_body_l jrdef_bound_closed_l _ D).trans ?_
  simp only [jrdef_bound_body_l, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff]
  refine exists_congr fun U => and_congr ?_ ?_
  · exact jrdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1 (η.push U) (.bound 3) (.bound 4) (.bound 2) .newest
  · first
    | exact jdef_step_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1 (η.push U) (.bound 3) .newest (.bound 1)
    | exact jdef_step_sat_l ((kp_pair_l (ZF.modelsKP Z))) (η.push U) (.bound 3) .newest (.bound 1)

/-- 在任意高处同时反射给定有限见证族，并取到实际 Def 层与背景秩层的精确交。
    反射为较早层的实际 Def 后继提供同秩见证，也为秩层内的并类成员提供较早层号。 -/
theoremₛ jrdef_rank_cut_l {ω S : M.Domain}
    (hw : M.IsOmega ω) (Φ : Lr_family) (A : M.Domain) {m}
    (parameters : Fin m → M.Domain) :
    ∃ r V D, V_d ((kp_pair_l (ZF.modelsKP Z))) r V ∧ M.IsLimitOrdinal r ∧ M.mem A V ∧
      (∀ i, M.mem (parameters i) V) ∧ Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S r D ∧
      (∀ x, M.mem x D ↔ M.mem x V ∧ Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S x) ∧ Lr_step_d Φ V V := by
  let items := A :: ω :: S :: List.ofFn parameters
  let p : Σ j, UnarySchema j := ⟨3, jrdef_occurs_s⟩
  let q : Σ j, UnarySchema j := ⟨3, jrdef_bound_s⟩
  obtain_dep ⟨C, cover⟩ := kp_finite_cover_l (ZF.modelsKP Z) items
  obtain_dep ⟨r, V, rank, lim, cv, close⟩ := ZF.lr_closed_layer_l ((kp_pair_l (ZF.modelsKP Z))) Z hw (p :: q :: Φ) C
  have tr := v_transitive_l ((kp_pair_l (ZF.modelsKP Z))) rank
  have inside (x : M.Domain) (hx : x ∈ items) : M.mem x V :=
    tr C cv x (cover x hx).2
  have av := inside A (List.mem_cons_self ..)
  have wv := inside ω (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have sv := inside S (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have pv (i : Fin m) : M.mem (parameters i) V :=
    inside _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  obtain ⟨D, hD⟩ := jrdef_value_exists_l Z ω S lim.1
  refine ⟨r, V, D, rank, lim, av, pv, hD, fun x => ?_,
    fun f hf => close f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))⟩
  constructor
  · intro hx
    refine ⟨?_, r, D, lim.1, hD, hx⟩
    rcases (jrdef_value_equation_l Z hD x).mp hx with xs | ⟨b, U, E, br, hU, hE, xe⟩
    · exact tr S sv x xs
    · have bv := ZF.v_ordinal_mem_l ((kp_pair_l (ZF.modelsKP Z))) Z rank br
      let η := (jrdef_parameters_l ω S).push b
      have inV : ∀ i, M.mem (η.bound i) V := Fin.cases bv (Fin.cases wv (fun _ => sv))
      have query : q.2.denote η E := (jrdef_bound_read_l Z ω S b E).mpr ⟨U, hU, hE⟩
      obtain ⟨T, tv, hit⟩ := close q (List.mem_cons_of_mem _ (List.mem_cons_self ..)) η inV ⟨E, query⟩
      obtain ⟨W, hW, hT⟩ := (jrdef_bound_read_l Z ω S b T).mp hit
      have eqU := jrdef_value_unique_l Z hW hU
      subst W
      have eqE := jdef_unique_l Z hE hT
      exact tr T tv x (eqE ▸ xe)
  · rintro ⟨xv, b, U, ob, hU, xu⟩
    let η := (jrdef_parameters_l ω S).push x
    have inV : ∀ i, M.mem (η.bound i) V := Fin.cases xv (Fin.cases wv (fun _ => sv))
    have query : p.2.denote η b := (jrdef_occurs_read_l Z ω S x b).mpr ⟨ob, U, hU, xu⟩
    obtain ⟨c, cv', hit⟩ := close p (List.mem_cons_self ..) η inV ⟨b, query⟩
    obtain ⟨oc, W, hW, xw⟩ := (jrdef_occurs_read_l Z ω S x c).mp hit
    have cr := ZF.v_ordinal_height_l Z rank oc cv'
    exact jrdef_value_mono_l Z (lim.1.transitive c cr) hW hD x xw

end YesMetaZFC.SetTheory.InnerModel.Relative
