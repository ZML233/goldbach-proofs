import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveRestrictedTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation

/-! # 主动双谓词矩阵的实际查询

存在前缀只需给出传递赋值界和配对标签界。有界矩阵在这两个界上解释原式。
同一查询在原层和原逆坍塌上使用相同的编译结果。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theoremₛ momega_read_bounds_exists_l (Z : M.Models ZF) {E α X zero one : M.Domain}
    (oa : M.IsOrdinal α) (hX : Ja_value_d E α X) (zeroX : M.mem zero X) (oneX : M.mem one X)
    {d} (values : Fin d → M.Domain) (inside : ∀ i, M.mem (values i) X) :
    ∃ U P, M.mem U X ∧ M.mem P X ∧ Momega_read_bounds_d U P zero one ∧
      ∀ i, M.mem (values i) U := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K oa hX).1
  obtain_dep ⟨V, vX, tv, zeroV⟩ := ja_transitive_enclosure_l Z hX zeroX
  let v : Fin (d + 1) → M.Domain := Fin.cases one values
  obtain_dep ⟨U, uX, tu, sub, into⟩ := rd_finite_enclosed_l k cl vX tv (List.ofFn v) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have h : M.mem (v i) X := Fin.cases oneX inside i
    exact ja_transitive_enclosure_l Z hX h)
  have zeroU := sub zero zeroV
  have oneU : M.mem one U := into one (List.mem_ofFn.mpr ⟨0, rfl⟩)
  obtain_dep ⟨Q, qX, square⟩ := cl.exists_l k .prod uX uX uX
  obtain_dep ⟨S, sX, product⟩ := cl.exists_l k .prod uX qX uX
  obtain_dep ⟨P, pX, union⟩ := cl.union_l k qX sX
  refine ⟨U, P, uX, pX, ⟨tu, ?_, ?_⟩, fun i => into _ (List.mem_ofFn.mpr ⟨i.succ, rfl⟩)⟩
  · intro x hx
    obtain_dep ⟨p, pair⟩ := I.total zero x
    exact ⟨p, (union p).mpr (.inl ((square p).mpr ⟨zero, x, zeroU, hx, pair⟩)), pair⟩
  · intro a aU T TU
    obtain_dep ⟨q, pair⟩ := I.total a T
    obtain_dep ⟨p, tag⟩ := I.total one q
    have qQ := (square q).mpr ⟨a, T, aU, TU, pair⟩
    have pS := (product p).mpr ⟨one, q, oneU, qQ, tag⟩
    exact ⟨q, (union q).mpr (.inl qQ), p, (union p).mpr (.inr pS), pair, tag⟩

private def momega_query_args_l {d} : Fin (d + 1) → Term ((d + 3) + 2) :=
  Fin.cases (.bound 2) (fun i => .bound ⟨i.val + 5, by omega⟩)

private noncomputable def momega_query_box_m {d} : Formula 1 ((d + 3) + 2) :=
  .conj (momega_read_bounds_m (.bound 1) .newest (.bound 4) (.bound 3))
    (rb_conj_m fun i => .mem (momega_query_args_l (d := d) i) (.bound 1))

private theoremₛ momega_query_args_closed_l {d} (i : Fin (d + 1)) :
    (momega_query_args_l i).freeSupport = [] := Fin.cases rfl (fun _ => rfl) i

private theoremₛ momega_query_box_delta_l {d} : (momega_query_box_m (d := d)).IsDelta0 := by
  have rows {n t} (v : Fin n → Term t) (s : Term t) :
      (rb_conj_m fun i => .mem (v i) s).IsDelta0 := by
    induction n with
    | zero => exact .truth
    | succ n ih => exact .conj (.mem ..) (ih (fun i => v i.succ))
  exact .conj (momega_read_bounds_delta_l ..) (rows ..)

private theoremₛ momega_query_box_closed_l {d} : (momega_query_box_m (d := d)).FreeClosed :=
  ⟨momega_read_bounds_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    (rb_conj_closed_l _).mpr (fun i => ⟨momega_query_args_closed_l i, rfl⟩)⟩

/-- 从原环境依次压入零标签、一标签和候选值，两个存在量词给出层内界。 -/
noncomputable def pr_momega_restricted_query_m {d} (p : MomegaBounded (d + 1)) : Formula 1 (d + 3) :=
  .existsE (.existsE (.conj (pr_base_m momega_query_box_m)
    (p.compile momega_query_args_l (.bound 4) (.bound 3) .newest)))

theoremₛ pr_momega_restricted_query_sigma1_l {d} (p : MomegaBounded (d + 1)) :
    Pr_sigma1_d (pr_momega_restricted_query_m p) :=
  .existsE (.existsE (.bounded (.conj (.pure momega_query_box_delta_l) (p.compile_delta_l ..))))

theoremₛ pr_momega_restricted_query_closed_l {d} (p : MomegaBounded (d + 1)) :
    (pr_momega_restricted_query_m p).FreeClosed :=
  ⟨pr_base_closed_l _ momega_query_box_closed_l, p.compile_closed_l _ _ _ _ momega_query_args_closed_l rfl rfl rfl⟩

private noncomputable def pr_momega_query_bounds_m {d : Nat} : Formula 1 (d + 3) :=
  .existsE (.existsE (pr_base_m momega_query_box_m))

section Read
variable (k : M.Models KP)
variable {c X A R : M.Domain} (hs : Spred_d (kp_pair_l k) c X A R)

private theoremₛ momega_query_args_read_l {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (z o x U P : {v // M.mem v X}) :
    momega_query_env_l k hs (((((ρ.push z).push o).push x).push U).push P) momega_query_args_l =
      pr_env_l (kp_pair_l k) (hs := hs) (ρ.push x) := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (fun _ => rfl)), rfl⟩

private theoremₛ pr_momega_query_box_sat_l (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (z o x U P : {v // M.mem v X}) :
    Formula.satisfies (((((ρ.push z).push o).push x).push U).push P) (pr_base_m momega_query_box_m) ↔
      Momega_read_bounds_d U.val P.val z.val o.val ∧ ∀ i, M.mem ((ρ.push x).bound i).val U.val := by
  let σ := (((((ρ.push z).push o).push x).push U).push P)
  refine (pr_base_sat_l (kp_pair_l k) k hs tr σ _ momega_query_box_delta_l).trans ?_
  simp only [momega_query_box_m, Formula.satisfies_conj_iff, momega_read_bounds_sat_l k.1,
    rb_conj_sat_l, Formula.satisfies_mem_iff, pr_eval_l (kp_pair_l k) (hs := hs)]
  have read (i : Fin (d + 1)) :
      ((momega_query_args_l i).eval σ).val = ((ρ.push x).bound i).val :=
    congrArg (fun env : Env M (d + 1) => env.bound i) (momega_query_args_read_l k hs ρ z o x U P)
  exact and_congr Iff.rfl (forall_congr' fun i =>
    Iff.of_eq (congrArg (fun a => M.mem a U.val) (read i)))

private theoremₛ pr_momega_query_bounds_sat_l (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (z o x : {v // M.mem v X}) :
    Formula.satisfies (((ρ.push z).push o).push x) pr_momega_query_bounds_m ↔
      ∃ U P : {v // M.mem v X}, Momega_read_bounds_d U.val P.val z.val o.val ∧
        ∀ i, M.mem ((ρ.push x).bound i).val U.val := by
  simp only [pr_momega_query_bounds_m, Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨U, P, box⟩
    exact ⟨U, P, (pr_momega_query_box_sat_l k hs tr ρ z o x U P).mp box⟩
  · rintro ⟨U, P, box⟩
    exact ⟨U, P, (pr_momega_query_box_sat_l k hs tr ρ z o x U P).mpr box⟩

/-- 真值等价同时使用序列读法和顶测度读法。两者对任意真值极性有效。 -/
theoremₛ pr_momega_restricted_query_sat_l (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (z o x : {v // M.mem v X})
    {seq : M.Domain → Prop} {top : M.Domain → M.Domain → Prop}
    (readSeq : ∀ a, M.mem a X → (Momega_sequence_tag_d A z.val a ↔ seq a))
    (readTop : ∀ a T, M.mem a X → M.mem T X → (Momega_measure_tag_d A o.val a T ↔ top a T))
    (boxes : ∃ U P : {v // M.mem v X}, Momega_read_bounds_d U.val P.val z.val o.val ∧
      ∀ i, M.mem ((ρ.push x).bound i).val U.val) (p : MomegaBounded (d + 1)) :
    Formula.satisfies (((ρ.push z).push o).push x) (pr_momega_restricted_query_m p) ↔
      p.sat seq top (pr_env_l (kp_pair_l k) (hs := hs) (ρ.push x)) := by
  simp only [pr_momega_restricted_query_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff]
  have test (U P : {v // M.mem v X}) (h : Momega_read_bounds_d U.val P.val z.val o.val)
      (inside : ∀ i, M.mem ((ρ.push x).bound i).val U.val) :
      Formula.satisfies (((((ρ.push z).push o).push x).push U).push P)
        (p.compile momega_query_args_l (.bound 4) (.bound 3) .newest) ↔
      p.sat seq top (pr_env_l (kp_pair_l k) (hs := hs) (ρ.push x)) := by
    have env := momega_query_args_read_l k hs ρ z o x U P
    rw [← env]
    exact p.compile_sat_l k hs tr readSeq readTop _ _ _ _ _ U.val rfl rfl h
      (fun i => Eq.mpr (congrArg (fun θ : Env M (d + 1) => M.mem (θ.bound i) U.val) env) (inside i))
  constructor
  · rintro ⟨U, P, boundary, yes⟩
    obtain ⟨h, inside⟩ := (pr_momega_query_box_sat_l k hs tr ρ z o x U P).mp boundary
    exact (test U P h inside).mp yes
  · intro yes
    obtain ⟨U, P, h, inside⟩ := boxes
    exact ⟨U, P, (pr_momega_query_box_sat_l k hs tr ρ z o x U P).mpr ⟨h, inside⟩, (test U P h inside).mpr yes⟩

end Read

theoremₛ pr_momega_active_query_sat_l (Z : M.Models ZF) {α X E F A c R zero one : M.Domain}
    (oa : M.IsOrdinal α) (hX : Ja_value_d E α X) (active : Momega_active_predicate_d X E F zero one A)
    (ne : zero ≠ one) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (z o x : {v // M.mem v X}) (hz : z.val = zero) (ho : o.val = one) (p : MomegaBounded (d + 1)) :
    Formula.satisfies (((ρ.push z).push o).push x) (pr_momega_restricted_query_m p) ↔
      p.sat (fun a => M.mem a E) (fun a T => ∃ U, Rd_entry_d a U F ∧ M.mem T U)
        (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) (ρ.push x)) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K hX
  have cl := (ja_value_closed_l K oa hX).1
  obtain_dep ⟨U, P, uX, pX, box, values⟩ := momega_read_bounds_exists_l Z oa hX z.property o.property
    (fun i => ((ρ.push x).bound i).val) (fun i => ((ρ.push x).bound i).property)
  refine pr_momega_restricted_query_sat_l k hs tx ρ z o x ?_ ?_ ⟨⟨U, uX⟩, ⟨P, pX⟩, box, values⟩ p
  · intro a aX
    rw [hz]
    exact active.sequence_tag_l k ne cl (hz ▸ z.property) aX
  · intro a T aX TX
    rw [ho]
    exact active.measure_tag_l k ne cl (ho ▸ o.property) aX TX

/-- 原逆坍塌保持同一双谓词矩阵。坍塌端直接从实际谓词 D 的不同标签读取。
赋值界的存在由原图反射，不需要另假坍塌层是 Jensen 层。 -/
theoremₛ momega_active_query_inverse_l (Z : M.Models ZF) {α X E F A zero one B D j c R e S}
    (oa : M.IsOrdinal α) (hX : Ja_value_d E α X) (active : Momega_active_predicate_d X E F zero one A)
    (ne : zero ≠ one) (tb : M.TransitiveSet B)
    (hb : Spred_d (kp_pair_l (ZF.modelsKP Z)) e B D S)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (emb : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e S c R j hb.1 hs.1) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) hb.1.2.1) d)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (z₀ o₀ x₀ : {v // M.mem v B}) (z o x : {v // M.mem v X}) (hz : z.val = zero) (ho : o.val = one)
    (zz : Rd_entry_d z₀.val z.val j) (oo : Rd_entry_d o₀.val o.val j) (xx : Rd_entry_d x₀.val x.val j)
    (args : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) (p : MomegaBounded (d + 1)) :
    let I := kp_pair_l (ZF.modelsKP Z)
    p.sat (Momega_sequence_tag_d D z₀.val) (Momega_measure_tag_d D o₀.val)
      (pr_env_l I (hs := hb) (ρ.push x₀)) ↔
    p.sat (fun a => M.mem a E) (fun a T => ∃ U, Rd_entry_d a U F ∧ M.mem T U)
      (pr_env_l I (hs := hs) (η.push x)) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let Xη := (((η.push z).push o).push x)
  let Bρ := (((ρ.push z₀).push o₀).push x₀)
  have align : ∀ i, Rd_entry_d (Bρ.bound i).val (Xη.bound i).val j :=
    Fin.cases xx (Fin.cases oo (Fin.cases zz args))
  obtain_dep ⟨U, P, uX, pX, box, values⟩ := momega_read_bounds_exists_l Z oa hX z.property o.property
    (fun i => ((η.push x).bound i).val) (fun i => ((η.push x).bound i).property)
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) hX
  have boxX := (pr_momega_query_bounds_sat_l k hs tx η z o x).mpr ⟨⟨U, uX⟩, ⟨P, pX⟩, box, values⟩
  have bounded : Pr_sigma1_d (pr_momega_query_bounds_m (d := d)) :=
    .existsE (.existsE (.bounded (.pure momega_query_box_delta_l)))
  have closed : (pr_momega_query_bounds_m (d := d)).FreeClosed :=
    pr_base_closed_l _ momega_query_box_closed_l
  have boxB := (emb.source _ closed bounded Bρ Xη align).mpr boxX
  have boxes := (pr_momega_query_bounds_sat_l k hb tb ρ z₀ o₀ x₀).mp boxB
  exact (pr_momega_restricted_query_sat_l k hb tb ρ z₀ o₀ x₀
    (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) boxes p).symm.trans
    ((emb.source _ (pr_momega_restricted_query_closed_l p) (pr_momega_restricted_query_sigma1_l p) Bρ Xη align).trans
      (pr_momega_active_query_sat_l Z oa hX active ne hs η z o x hz ho p))

/-- 单个无界存在量词沿原图反射。反射出的坍塌见证仍满足同一个双谓词矩阵。 -/
theoremₛ momega_active_exists_inverse_l (Z : M.Models ZF) {α X E F A zero one B D j c R e S}
    (oa : M.IsOrdinal α) (hX : Ja_value_d E α X) (active : Momega_active_predicate_d X E F zero one A)
    (ne : zero ≠ one) (tb : M.TransitiveSet B)
    (hb : Spred_d (kp_pair_l (ZF.modelsKP Z)) e B D S)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (emb : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e S c R j hb.1 hs.1) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) hb.1.2.1) d)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (z₀ o₀ : {v // M.mem v B}) (z o : {v // M.mem v X}) (hz : z.val = zero) (ho : o.val = one)
    (zz : Rd_entry_d z₀.val z.val j) (oo : Rd_entry_d o₀.val o.val j)
    (args : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) (p : MomegaBounded (d + 1)) :
    let I := kp_pair_l (ZF.modelsKP Z)
    (∃ x : {v // M.mem v B}, p.sat (Momega_sequence_tag_d D z₀.val) (Momega_measure_tag_d D o₀.val)
      (pr_env_l I (hs := hb) (ρ.push x))) ↔
    ∃ x : {v // M.mem v X}, p.sat (fun a => M.mem a E) (fun a T => ∃ U, Rd_entry_d a U F ∧ M.mem T U)
      (pr_env_l I (hs := hs) (η.push x)) := by
  let Bρ := (ρ.push z₀).push o₀
  let Xη := (η.push z).push o
  have align : ∀ i, Rd_entry_d (Bρ.bound i).val (Xη.bound i).val j :=
    Fin.cases oo (Fin.cases zz args)
  have closed := pr_momega_restricted_query_closed_l p
  have form := pr_momega_restricted_query_sigma1_l p
  have transport (x : {v // M.mem v B}) (y : {v // M.mem v X}) (xy : Rd_entry_d x.val y.val j) :=
    momega_active_query_inverse_l Z oa hX active ne tb hb hs emb ρ η z₀ o₀ x z o y hz ho zz oo xy args p
  constructor
  · rintro ⟨x, yes⟩
    obtain_dep ⟨y, yX, xy⟩ := emb.inject.1.2.2 x.val x.property
    exact ⟨⟨y, yX⟩, (transport x ⟨y, yX⟩ xy).mp yes⟩
  · rintro ⟨y, yes⟩
    have hitX : Formula.satisfies Xη (.existsE (pr_momega_restricted_query_m p)) :=
      (Formula.satisfies_exists_iff ..).mpr
        ⟨y, (pr_momega_active_query_sat_l Z oa hX active ne hs η z o y hz ho p).mpr yes⟩
    have hitB := (emb.source (.existsE (pr_momega_restricted_query_m p)) closed (.existsE form)
      Bρ Xη align).mpr hitX
    obtain ⟨x, hx⟩ := (Formula.satisfies_exists_iff ..).mp hitB
    obtain_dep ⟨y', yX, xy⟩ := emb.inject.1.2.2 x.val x.property
    let y₀ : {v // M.mem v X} := ⟨y', yX⟩
    have hy := (emb.source _ closed form (Bρ.push x) (Xη.push y₀) (Fin.cases xy align)).mp hx
    exact ⟨x, (transport x y₀ xy).mpr
      ((pr_momega_active_query_sat_l Z oa hX active ne hs η z o y₀ hz ho p).mp hy)⟩

end YesMetaZFC.SetTheory.InnerModel
