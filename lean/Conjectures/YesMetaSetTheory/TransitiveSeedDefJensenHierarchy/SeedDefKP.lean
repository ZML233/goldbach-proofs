import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefCollection
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.FamilyBound

/-! # 传递种子的 Def 并类满足 KP 和成员归纳 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω S : M.Domain} (hw : M.IsOmega ω) (hS : M.TransitiveSet S)

private theoremₛ jrdef_rud_low_result_l {g : Rd_sym} (a b c : ((jrdef_model_l Z hw hS)).Domain) {Y : M.Domain}
    (val : Rd_fun_d g a.val b.val c.val Y)
    (low : ∀ x, M.mem x Y → Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S x) : Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S Y := by
  let ρ : Env ((jrdef_model_l Z hw hS)) 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  let θ := image_env_l (N := M) Subtype.val ρ
  let f : Formula 1 4 := rd_member_m g (.bound 1) (.bound 2) (.bound 3) .newest
  have cf := rd_member_closed_l g (.bound 1 : Term 4) (.bound 2) (.bound 3) .newest rfl rfl rfl rfl
  let φ : Delta0UnarySchema 3 :=
    { code := closedₛ[cf] f
      delta0 := by
        rw [Definitional.ClosedFormula.erase_of_open]
        exact rd_member_delta_l g (.bound 1) (.bound 2) (.bound 3) .newest }
  have test (x : M.Domain) : φ.toUnarySchema.denote θ x ↔ Rd_mem_d g a.val b.val c.val x :=
    (UnarySchema.read_open f cf θ x).trans
      (rd_member_sat_l (ZF.modelsKP Z) (θ.push x) g (.bound 1) (.bound 2) (.bound 3) .newest)
  exact jrdef_bounded_result_l Z hw hS φ ρ (fun x => (val x).trans (test x).symm) low

private theoremₛ jrdef_model_separation_l {d} (φ : Delta0UnarySchema d) (ρ : Env ((jrdef_model_l Z hw hS)) d)
    (X : ((jrdef_model_l Z hw hS)).Domain) :
    ∃ Y : ((jrdef_model_l Z hw hS)).Domain, ∀ x, ((jrdef_model_l Z hw hS)).mem x Y ↔ ((jrdef_model_l Z hw hS)).mem x X ∧ φ.toUnarySchema.denote ρ x := by
  let θ := image_env_l (N := M) Subtype.val ρ
  obtain ⟨Y, sep⟩ := ZF.separation_exists_d Z φ.toUnarySchema θ X.val
  let slots : Fin (d + 1) → Term (d + 2) := Fin.cases .newest (fun i => .bound i.succ.succ)
  let f : Formula 1 (d + 2) := .conj (.mem .newest (.bound 1)) (φ.code.erase.bind slots)
  have closed : f.FreeClosed := ⟨⟨rfl, rfl⟩,
    (Definitional.Formula.freeClosed_bind_iff_of_closed slots
      (Fin.cases rfl (fun _ => rfl)) _).mpr φ.code.closed⟩
  let ψ : Delta0UnarySchema (d + 1) :=
    { code := closedₛ[closed] f
      delta0 := by
        rw [Definitional.ClosedFormula.erase_of_open]
        exact .conj (.mem ..) (φ.delta0.bind_l slots) }
  let τ := image_env_l (N := M) Subtype.val (ρ.push X)
  have test (x : M.Domain) : ψ.toUnarySchema.denote τ x ↔
      M.mem x X.val ∧ φ.toUnarySchema.denote θ x := by
    refine (UnarySchema.read_open f closed τ x).trans ?_
    simp only [f, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_bind]
    refine and_congr Iff.rfl (?_ : _ ↔ φ.toUnarySchema.denote θ x)
    exact (Formula.closed_env_l _ φ.code.closed
      (funext (Fin.cases rfl (fun _ => rfl)))).trans (UnarySchema.denote_iff φ.toUnarySchema θ x).symm
  have inClass := jrdef_bounded_result_l Z hw hS ψ (ρ.push X) (fun x => (sep x).trans (test x).symm)
    (fun x hx => jrdef_member_trans_l Z hw hS X.property ((sep x).mp hx).1)
  refine ⟨⟨Y, inClass⟩, fun x => (sep x.val).trans (and_congr_right fun _ => ?_)⟩
  have absolute := delta0_image_l (M := (jrdef_model_l Z hw hS)) (N := M) Subtype.val
    (fun _ _ eq => Subtype.ext eq) (jrdef_model_full_l Z hw hS) φ.delta0 (ρ.push x)
  rw [image_env_push_l (N := M) Subtype.val ρ x] at absolute
  simpa only [UnarySchema.denote_iff] using absolute.symm

private theoremₛ jrdef_model_kp_l : ((jrdef_model_l Z hw hS)).Models KP := by
  let k := ZF.modelsKP Z
  let hE := jrdef_model_ext_l Z hw hS
  have same (x y : ((jrdef_model_l Z hw hS)).Domain) : ((jrdef_model_l Z hw hS)).SameMembers x y ↔ x.val = y.val :=
    ⟨fun h => congrArg Subtype.val (hE.eq_of_same_members x y h),
      fun eq => (show x = y from Subtype.ext eq) ▸ fun _ => Iff.rfl⟩
  refine ⟨hE, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  cases hs with
  | extensionality =>
    simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq hE]
    exact hE.eq_of_same_members
  | emptySet =>
    obtain ⟨o, ho⟩ := KP.exists_empty k
    have oc := jrdef_member_ordinal_l Z hw hS (Structure.IsOrdinal.of_no_members ho)
    exact (Axioms.satisfies_emptySet_iff f).mpr ⟨⟨o, oc⟩, fun t => ho t.val⟩
  | pairing =>
    apply (Axioms.satisfies_pairing_iff f).mpr
    intro x y
    obtain ⟨p, hp⟩ := KP.exists_pair k x.val y.val
    have low (t : M.Domain) (ht : M.mem t p) : Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S t := by
      rcases (hp t).mp ht with eq | eq
      · exact eq.symm ▸ x.property
      · exact eq.symm ▸ y.property
    have pc := jrdef_rud_low_result_l Z hw hS (g := .pair) x y x hp low
    exact ⟨⟨p, pc⟩, fun t => (hp t.val).trans (or_congr (same t x).symm (same t y).symm)⟩
  | union =>
    apply (Axioms.satisfies_union_iff f).mpr
    intro x
    obtainₛ u, hu := ⟪⋃x.val⟫
    have low (t : M.Domain) (ht : M.mem t u) : Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S t := by
      obtain ⟨a, ax, ta⟩ := (hu t).mp ht
      exact jrdef_member_trans_l Z hw hS (jrdef_member_trans_l Z hw hS x.property ax) ta
    have uc := jrdef_rud_low_result_l Z hw hS (g := .union) x x x hu low
    exact ⟨⟨u, uc⟩, fun t => (hu t.val).trans
      ⟨fun ⟨a, ax, ta⟩ => ⟨⟨a, jrdef_member_trans_l Z hw hS x.property ax⟩, ax, ta⟩,
        fun ⟨a, ax, ta⟩ => ⟨a.val, ax, ta⟩⟩⟩
  | foundation =>
    apply (Axioms.foundation_sat_iff_d f).mpr
    rintro x ⟨y, yx⟩
    obtain_dep ⟨a, ax, min⟩ := KP.mem_minimal_exists_d k ⟨y.val, yx⟩
    exact ⟨⟨a, jrdef_member_trans_l Z hw hS x.property ax⟩, ax, fun t ht => min t.val ht⟩
  | infinity =>
    apply (Axioms.satisfies_infinity_iff f).mpr
    have wc := jrdef_member_ordinal_l Z hw hS (hw.isOrdinal k)
    refine ⟨⟨ω, wc⟩, ?_, fun x hx => ?_⟩
    · obtain_dep ⟨o, empty, ow⟩ := hw.1.1
      exact ⟨⟨o, jrdef_member_trans_l Z hw hS wc ow⟩, fun t => empty t.val, ow⟩
    · obtain_dep ⟨b, succ, bw⟩ := hw.1.2 x.val hx
      refine ⟨⟨b, jrdef_member_trans_l Z hw hS wc bw⟩, fun y => (succ y.val).trans (or_congr_right ?_), bw⟩
      exact ⟨fun e v => e v.val, fun e => (same y x).mp e ▸ fun _ => Iff.rfl⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ.toUnarySchema)).mpr
    intro parameters
    balance [Iff.mpr, Axioms.Schema.separation_sat_iff_d, jrdef_model_separation_l]
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr
    intro parameters
    balance [Iff.mpr, Axioms.Schema.collection_sat_iff_d, jrdef_model_collection_l]

theorem jrdef_model_kpi_l : ((jrdef_model_l Z hw hS)).Models KPi :=
  KPi.models_iff_l.mpr ⟨jrdef_model_kp_l Z hw hS, jrdef_model_mem_ind_l Z hw hS⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
