import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClass
import YesMetaZFC.SetTheory.InnerModel.RankModel
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded

/-! # 类谓词生成的 Jensen 并类

先在背景中收集给定集合各成员的层号，再在共同层的后继中读秩表。
所得秩切片属于同一个并类，因而可用于纯隶属语言中的反射与收集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} {φ : UnarySchema n} {ρ : Env M n}


private theoremₛ jp_value_with_trace_l (kpModel : M.Models KPi) {a b X Y A}
    (oa : M.IsOrdinal a) (sub : M.MemberSubset a b)
    (hx : Jp_value_d φ ρ a X) (hy : Ja_value_d A b Y)
    (trace : ∀ t, M.mem t Y → (M.mem t A ↔ φ.denote ρ t)) : Ja_value_d A a X := by
  obtain ⟨U, hu⟩ := ja_value_exists_l kpModel A a
  have hU : Jp_value_d φ ρ a U :=
    ⟨A, hu, fun t ht => trace t (ja_value_mono_l kpModel sub hu hy t ht)⟩
  exact jp_value_unique_l kpModel oa hU hx ▸ hu

include Z in
/-- 并类中属于一个背景集合的对象可放进同一个 Jensen 层。 -/
theoremₛ lp_bound_l {B} (all : ∀ x, M.mem x B → Lp_d φ ρ x) :
    ∃ a X, M.IsOrdinal a ∧ Jp_value_d φ ρ a X ∧ M.MemberSubset B X := by
  let p (i : Fin n) : Term (n + 3) := .bound ⟨i.val + 3, by omega⟩
  let f : Formula 1 (n + 2) := .conj (KP.ord0_m .newest) (.existsE
    (.conj (jp_value_m φ p (.bound 1) .newest) (.mem (.bound 2) .newest)))
  have cf : f.FreeClosed := ⟨KP.ord0_m_freeClosed _ rfl,
    jp_value_m_freeClosed φ p _ _ (fun _ => rfl) rfl rfl, ⟨rfl, rfl⟩⟩
  let ψ : BinarySchema n := ⟨closedₛ[cf] f⟩
  have read x a : ψ.denote ρ x a ↔ M.IsOrdinal a ∧ ∃ Y, Jp_value_d φ ρ a Y ∧ M.mem x Y := by
    simp only [ψ, f, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_mem_iff, KP.ord0_sat_l (ZF.modelsKP Z), jp_value_sat_l]
    rfl
  obtain_dep ⟨D, rows⟩ := ZF.collection_exists_d Z ψ ρ B (by
    intro x hx
    obtain_dep ⟨a, Y, oa, hy, hxy⟩ := all x hx
    exact ⟨a, (read x a).mpr ⟨oa, Y, hy, hxy⟩⟩)
  obtainₛ J, ord := ⟪a ∈ D | Ord(a)⟫
  obtainₛ b, un := ⟪⋃J⟫
  have ob := Structure.IsOrdinal.of_union (ZF.modelsKP Z) un fun a ha => ((ord a).mp ha).2
  obtain_dep ⟨Y, A, hy, trace⟩ := jp_value_exists_l Z φ ρ ob
  refine ⟨b, Y, ob, ⟨A, hy, trace⟩, fun x hx => ?_⟩
  obtain_dep ⟨a, ad, ax⟩ := rows x hx
  obtain_dep ⟨oa, X, hX, hxy⟩ := (read x a).mp ax
  have subset : M.MemberSubset a b := fun i hi => (un i).mpr ⟨a, (ord a).mpr ⟨ad, oa⟩, hi⟩
  exact ja_value_mono_l (ZF.models_kpi_l Z) subset (jp_value_with_trace_l (ZF.models_kpi_l Z) oa subset hX hy trace) hy x hxy

/-- 背景秩层与类谓词并类的交是并类中的实际集合。 -/
theoremₛ lp_rank_cut_l {r V} (rank : V_d (kp_pair_l (ZF.modelsKP Z)) r V) :
    ∃ D, Lp_d φ ρ D ∧ ∀ x, M.mem x D ↔ M.mem x V ∧ Lp_d φ ρ x := by
  let p (i : Fin n) : Term (n + 1) := .bound i.succ
  let ψ : UnarySchema n := ⟨closedₛ[lp_m_freeClosed φ p _ (fun _ => rfl) rfl]
    lp_m φ p .newest⟩
  have read x : ψ.denote ρ x ↔ Lp_d φ ρ x :=
    readₛ lp_sat_l (ZF.modelsKP Z) φ (ρ.push x) p .newest
  obtain ⟨B, cut⟩ := ZF.separation_exists_d Z ψ ρ V
  obtainₛ C, hc := ⟪B ∪ {r}⟫
  obtain_dep ⟨a, X, oa, hX, sub⟩ := lp_bound_l Z (φ := φ) (ρ := ρ) (B := C) (by
    intro x hx
    rcases (hc x).mp hx with hx | rfl
    · exact (read x).mp ((cut x).mp hx).2
    · exact lp_ordinal_l Z (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rank))
  obtain_dep ⟨s, os, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain_dep ⟨Y, A, hy, trace⟩ := jp_value_exists_l Z φ ρ os
  have ha := jp_value_with_trace_l (ZF.models_kpi_l Z) oa (os.transitive a next.predecessor_mem) hX hy trace
  have xy := ja_value_mem_l (ZF.models_kpi_l Z) next.predecessor_mem ha hy
  have ry := ja_value_trans_l (ZF.models_kpi_l Z) hy X xy r (sub r ((hc r).mpr (.inr rfl)))
  obtain_dep ⟨D, dy, members⟩ := ja_rank_cut_l Z os hy xy ry rank
  refine ⟨D, ⟨s, Y, os, ⟨A, hy, trace⟩, dy⟩, fun x => (members x).trans ?_⟩
  exact and_congr_right fun xv => ⟨fun hx => ⟨a, X, oa, hX, hx⟩, fun hx =>
    sub x ((hc x).mpr (.inl ((cut x).mpr ⟨xv, (read x).mpr hx⟩)))⟩

/-- 并类的隶属关系是背景隶属关系的限制。 -/
def lp_model_l (φ : UnarySchema n) (ρ : Env M n) : Structure.{u} :=
  rc_model_l Z (Lp_d φ ρ) (fun _ => lp_ordinal_l Z)

private theoremₛ lp_same_bound_l {τ : Env M n} (same : τ.bound = ρ.bound) (x : M.Domain) :
    Lp_d φ τ x ↔ Lp_d φ ρ x := by
  have pred t : φ.denote τ t ↔ φ.denote ρ t :=
    (UnarySchema.denote_iff φ τ t).trans
      ((Formula.closed_env_l φ.code.erase φ.code.closed (funext (Fin.cases rfl (congrFun same)))).trans
        (UnarySchema.denote_iff φ ρ t).symm)
  constructor
  · rintro ⟨a, X, oa, ⟨A, hX, trace⟩, hx⟩
    exact ⟨a, X, oa, ⟨A, hX, fun t ht => (trace t ht).trans (pred t)⟩, hx⟩
  · rintro ⟨a, X, oa, ⟨A, hX, trace⟩, hx⟩
    exact ⟨a, X, oa, ⟨A, hX, fun t ht => (trace t ht).trans (pred t).symm⟩, hx⟩

private theoremₛ lp_rank_class_l :
    ∃ A χ, Rc_def_d (N := lp_model_l Z φ ρ) Z Subtype.val A χ := by
  obtain ⟨A, tuple⟩ := rt_tuple_exists_l (ZF.modelsKP Z) (Fin.cases (ρ.free 0) ρ.bound)
  let η : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let v (i : Fin (n + 1)) : Term (2 + (n + 1)) := .bound ⟨i.val, by omega⟩
  let p (i : Fin n) := v i.succ
  let q : Formula 1 (2 + (n + 1)) := .conj (rt_tuple_m v (rt_lift_m (n + 1) (.bound 1 : Term 2)))
    (lp_m φ p (rt_lift_m (n + 1) (.newest : Term 2)))
  have closed : q.FreeClosed := ⟨Internal.rt_tuple_closed_l v _ (fun _ => rfl) rfl,
    lp_m_freeClosed φ p _ (fun _ => rfl) rfl⟩
  let χ : UnarySchema 1 := ⟨closedₛ[(rt_exists_closed_l q).mpr closed] rt_exists_m (n + 1) q⟩
  refine ⟨A, χ, fun _ _ eq => Subtype.ext eq, ?_, ?_, ?_⟩
  · exact fun a y => ⟨fun h => ⟨⟨y, lp_transitive_l (ZF.models_kpi_l Z) a.property h⟩, h, rfl⟩,
      fun ⟨_, h, eq⟩ => eq ▸ h⟩
  · intro x
    have read (w : Fin (n + 1) → M.Domain) :
        Formula.satisfies (rt_push_d (η.push x) (n + 1) w) q ↔
          Rt_tuple_d w A ∧ Lp_d φ (⟨fun i => w i.succ, fun _ => A⟩ : Env M n) x := by
      have slot (i : Fin (n + 1)) : (v i).eval (rt_push_d (η.push x) (n + 1) w) = w i :=
        rt_push_new_l (η.push x) w i
      simp only [q, Formula.satisfies_conj_iff, rt_tuple_sat_l (ZF.modelsKP Z).1, lp_sat_l (ZF.modelsKP Z), slot, p,
        rt_lift_eval_l, rt_push_free_l] <;> rfl
    have hx : χ.denote η x ↔ Lp_d φ ρ x := by
      simp only [χ, schema_read, rt_exists_sat_l]
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨hw, h⟩ := (read w).mp hw
        have same : (fun i : Fin n => w i.succ) = ρ.bound :=
          funext fun i => congrFun (rt_tuple_inj_l hw tuple) i.succ
        exact (lp_same_bound_l (φ := φ) (ρ := ρ) same x).mp h
      · intro h
        refine ⟨Fin.cases (ρ.free 0) ρ.bound, (read _).mpr ⟨tuple, ?_⟩⟩
        exact (lp_same_bound_l (φ := φ) (ρ := ρ) rfl x).mpr h
    exact hx.trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, eq⟩ => eq ▸ y.property⟩
  · intro r V rank
    obtain_dep ⟨D, hd, cut⟩ := lp_rank_cut_l Z (φ := φ) (ρ := ρ) rank
    exact ⟨⟨D, hd⟩, fun x => (cut x.val).trans (and_iff_left x.property)⟩

/-- 任意有限参数定义的类谓词，其 Jensen 并类满足纯隶属语言中的 ZF。 -/
theoremₛ lp_model_zf_l : (lp_model_l Z φ ρ).Models ZF := by
  obtain_dep ⟨_, _, rc⟩ := lp_rank_class_l Z (φ := φ) (ρ := ρ)
  apply Rc_def_d.zf_l (P := Lp_d φ ρ) (ord := fun _ => lp_ordinal_l Z) rc
  intro g a b c ha hb hc y val
  obtainₛ D, hD := ⟪{a, b}⟫
  obtainₛ B, hB := ⟪D ∪ {c}⟫
  obtain_dep ⟨α, X, oa, ⟨A, lev, trace⟩, sub⟩ :=
    lp_bound_l Z (φ := φ) (ρ := ρ) (B := B) (by
    intro x hx
    rcases (hB x).mp hx with hx | rfl
    · rcases (hD x).mp hx with rfl | rfl
      · exact ha
      · exact hb
    · exact hc)
  have ax := sub a ((hB a).mpr (.inl ((hD a).mpr (.inl rfl))))
  have bx := sub b ((hB b).mpr (.inl ((hD b).mpr (.inr rfl))))
  have cx := sub c ((hB c).mpr (.inr rfl))
  exact ⟨α, X, oa, ⟨A, lev, trace⟩, (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1 g a b c ax bx cx y val⟩

end YesMetaZFC.SetTheory.InnerModel
