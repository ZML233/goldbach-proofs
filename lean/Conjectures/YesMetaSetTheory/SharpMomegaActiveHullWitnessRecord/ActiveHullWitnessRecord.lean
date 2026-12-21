import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.PredicateWitnessCuts
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded

/-! # 主动真见证记录

记录的第二坐标是返回值和四个证书的五元组，第一坐标为这些分量提供成员界。
同一条有界查询检查记录的每个字段及实际主动谓词截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

def Momega_witness_record_d (k : M.Models KP) (A u a i s w : M.Domain) (v : Fin 5 → M.Domain) : Prop :=
  ∃ T p, KPair_d M w T p ∧ (∀ j, M.mem (v j) T) ∧ Rt_tuple_d v p ∧
    Ra_cut_d A (v 1) (v 2) ∧ Ra_swc_d k (v 0) (v 1) (v 2) (v 3) (v 4) u a i s

theoremₛ Momega_witness_record_d.fields_unique_l {k : M.Models KP} {A u a i s w}
    {v z : Fin 5 → M.Domain} (h : Momega_witness_record_d k A u a i s w v)
    (g : Momega_witness_record_d k A u a i s w z) : v = z := by
  obtain ⟨_, p, tag, _, tuple, _, _⟩ := h
  obtain ⟨_, q, tag', _, tuple', _, _⟩ := g
  have eq : p = q := (kpair_injective_l M tag tag').2
  subst q
  exact rt_tuple_inj_l tuple tuple'

private theoremₛ momega_record_some_closed_l {d} (s : Term d) (p : Formula 1 (d + 1))
    (hs : s.freeSupport = []) (hp : p.FreeClosed) : (pr_some_m s p).FreeClosed :=
  ⟨pr_mem_closed_l _ _ rfl (by simpa using hs), hp⟩

private theoremₛ momega_record_some_sat_l (k : M.Models KP) {c X A R}
    (hs : Spred_d (kp_pair_l k) c X A R) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (s : Term d) (p : Formula 1 (d + 1)) :
    Formula.satisfies ρ (pr_some_m s p) ↔
      ∃ x : {z // M.mem z X}, M.mem x.val (s.eval ρ).val ∧ Formula.satisfies (ρ.push x) p := by
  simp only [pr_some_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    pr_mem_sat_l (kp_pair_l k) k hs, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken] <;> rfl

private noncomputable def pr_momega_record_exists_m {d} :
    (n : Nat) → Term d → Formula 1 (d + n) → Formula 1 d
  | 0, _, p => p
  | n + 1, T, p => pr_momega_record_exists_m n T (pr_some_m (rt_lift_m n T) p)

private theoremₛ pr_momega_record_exists_delta_l {d n} (T : Term d) {p : Formula 1 (d + n)}
    (hp : Pr_delta_d p) : Pr_delta_d (pr_momega_record_exists_m n T p) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact ih (.some _ hp)

private theoremₛ pr_momega_record_exists_closed_l {d n} (T : Term d) (p : Formula 1 (d + n))
    (hT : T.freeSupport = []) (hp : p.FreeClosed) : (pr_momega_record_exists_m n T p).FreeClosed := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    apply ih
    exact momega_record_some_closed_l _ _ (by simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using hT) hp

private theoremₛ pr_momega_record_exists_sat_l (k : M.Models KP) {c X A R}
    (hs : Spred_d (kp_pair_l k) c X A R) {d n}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (T : Term d) (p : Formula 1 (d + n)) :
    Formula.satisfies ρ (pr_momega_record_exists_m n T p) ↔
      ∃ v : Fin n → {z // M.mem z X}, (∀ j, M.mem (v j).val (T.eval ρ).val) ∧
        Formula.satisfies (rt_push_d ρ n v) p := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨Fin.elim0, fun j => Fin.elim0 j, h⟩, fun ⟨_, _, h⟩ => h⟩
  | succ n ih =>
    rw [pr_momega_record_exists_m, ih]
    simp only [momega_record_some_sat_l k hs]
    constructor
    · rintro ⟨v, hv, x, hx, h⟩
      have value := congrArg Subtype.val (rt_lift_eval_l ρ v T)
      have hx' : M.mem x.val (T.eval ρ).val := Eq.mp (congrArg (M.mem x.val) value) hx
      refine ⟨(Fin.cases x v : Fin (n + 1) → {z // M.mem z X}), ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa only [Fin.cases_zero] using hx'
        · simpa only [Fin.cases_succ] using hv i
      · simpa only [rt_push_d, Fin.cases_zero, Fin.cases_succ] using h
    · rintro ⟨v, hv, h⟩
      let tail (j : Fin n) := v j.succ
      have value := congrArg Subtype.val (rt_lift_eval_l ρ tail T)
      have hx : M.mem (v 0).val ((rt_lift_m n T).eval (rt_push_d ρ n tail)).val :=
        Eq.mpr (congrArg (M.mem (v 0).val) value) (hv 0)
      exact ⟨tail, fun j => hv j.succ, v 0, hx, h⟩

private def momega_record_slots_l (d : Nat) : Fin 5 → Term (d + 5) :=
  fun j => .bound ⟨j.val, by omega⟩

private noncomputable def pr_momega_record_payload_m {d} (T p u a i s : Term d) : Formula 1 d :=
  pr_momega_record_exists_m 5 T (.conj (pr_base_m (rt_tuple0_m (momega_record_slots_l d) (rt_lift_m 5 p)))
    (pr_swc_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (rt_lift_m 5 u) (rt_lift_m 5 a) (rt_lift_m 5 i) (rt_lift_m 5 s)))

private theoremₛ pr_momega_record_payload_delta_l {d} (T p u a i s : Term d) :
    Pr_delta_d (pr_momega_record_payload_m T p u a i s) :=
  pr_momega_record_exists_delta_l T (.conj (.pure (rt_tuple0_delta_l ..)) (pr_swc_delta_l ..))

private theoremₛ pr_momega_record_payload_closed_l {d} (T p u a i s : Term d)
    (hT : T.freeSupport = []) (hp : p.freeSupport = []) (hu : u.freeSupport = [])
    (ha : a.freeSupport = []) (hi : i.freeSupport = []) (hs : s.freeSupport = []) :
    (pr_momega_record_payload_m T p u a i s).FreeClosed := by
  have lift (t : Term d) (h : t.freeSupport = []) : (rt_lift_m 5 t).freeSupport = [] := by
    simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using h
  exact pr_momega_record_exists_closed_l T _ hT
    ⟨pr_base_closed_l _ (rt_tuple0_closed_l _ _ (fun _ => rfl) (lift p hp)),
      pr_swc_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (lift u hu) (lift a ha) (lift i hi) (lift s hs)⟩

private theoremₛ pr_momega_record_payload_sat_l (k : M.Models KP) {c X A R}
    (hs : Spred_d (kp_pair_l k) c X A R) (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (T p u a i s : Term d) :
    Formula.satisfies ρ (pr_momega_record_payload_m T p u a i s) ↔
      ∃ v : Fin 5 → {z // M.mem z X}, (∀ j, M.mem (v j).val (T.eval ρ).val) ∧
        Rt_tuple_d (fun j => (v j).val) (p.eval ρ).val ∧ Ra_cut_d A (v 1).val (v 2).val ∧
        Ra_swc_d k (v 0).val (v 1).val (v 2).val (v 3).val (v 4).val (u.eval ρ).val
          (a.eval ρ).val (i.eval ρ).val (s.eval ρ).val := by
  rw [pr_momega_record_payload_m, pr_momega_record_exists_sat_l k hs]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  let σ := rt_push_d ρ 5 v
  let η := pr_env_l (kp_pair_l k) (hs := hs) σ
  let t := rt_tuple0_m (momega_record_slots_l d) (rt_lift_m 5 p)
  have read (term : Term d) : (rt_lift_m 5 term).eval σ = term.eval ρ :=
    rt_lift_eval_l ρ v term
  have slots : (fun j => ((momega_record_slots_l d j).eval η)) = fun j => (v j).val := by
    funext j
    exact (pr_eval_l (kp_pair_l k) (hs := hs) σ (momega_record_slots_l d j)).trans
      (congrArg Subtype.val (rt_push_new_l ρ v j))
  have tuple : Formula.satisfies σ (pr_base_m t) ↔ Rt_tuple_d (fun j => (v j).val) (p.eval ρ).val := by
    refine (pr_base_sat_l (kp_pair_l k) k hs tr σ t (rt_tuple0_delta_l ..)).trans
      ((rt_tuple0_sat_l k.1 η (momega_record_slots_l d) (rt_lift_m 5 p)).trans ?_)
    have tagValue : (rt_lift_m 5 p).eval η = (p.eval ρ).val :=
      (pr_eval_l (kp_pair_l k) (hs := hs) σ (rt_lift_m 5 p)).trans (congrArg Subtype.val (read p))
    exact Iff.of_eq ((congrArg (fun fields => Rt_tuple_d fields ((rt_lift_m 5 p).eval η)) slots).trans
      (congrArg (Rt_tuple_d (fun j => (v j).val)) tagValue))
  have slot (j : Fin 5) : (Definitional.Term.bound ⟨j.val, by omega⟩ : Term (d + 5)).eval σ = v j :=
    rt_push_new_l ρ v j
  have h₀ : (Definitional.Term.bound 0 : Term (d + 5)).eval σ = v 0 := slot 0
  have h₁ : (Definitional.Term.bound 1 : Term (d + 5)).eval σ = v 1 := slot 1
  have h₂ : (Definitional.Term.bound 2 : Term (d + 5)).eval σ = v 2 := slot 2
  have h₃ : (Definitional.Term.bound 3 : Term (d + 5)).eval σ = v 3 := slot 3
  have h₄ : (Definitional.Term.bound 4 : Term (d + 5)).eval σ = v 4 := slot 4
  refine (Formula.satisfies_conj_iff σ _ _).trans (and_congr tuple ?_)
  simpa only [h₀, h₁, h₂, h₃, h₄, read] using
    (pr_swc_sat_l k hs tr σ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (rt_lift_m 5 u) (rt_lift_m 5 a) (rt_lift_m 5 i) (rt_lift_m 5 s))

/-- 槽从新到旧依次为记录、默认值、原生公式码、返回槽和实参列。 -/
noncomputable def pr_momega_witness_record_m : Formula 1 5 :=
  pr_some_m (.bound 0) (pr_some_m .newest (pr_some_m (.bound 1)
    (.conj (pr_base_m (kpair0_m (.bound 3) (.bound 1) .newest))
      (pr_momega_record_payload_m (.bound 1) .newest (.bound 4) (.bound 5) (.bound 6) (.bound 7)))))

theoremₛ pr_momega_witness_record_delta_l : Pr_delta_d pr_momega_witness_record_m :=
  .some _ (.some _ (.some _ (.conj (.pure (kpair0_delta_l ..)) (pr_momega_record_payload_delta_l ..))))

theoremₛ pr_momega_witness_record_closed_l : pr_momega_witness_record_m.FreeClosed :=
  momega_record_some_closed_l _ _ rfl (momega_record_some_closed_l _ _ rfl (momega_record_some_closed_l _ _ rfl
    ⟨pr_base_closed_l _ (kpair0_m_freeClosed _ _ _ rfl rfl rfl),
      pr_momega_record_payload_closed_l _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩))

theoremₛ pr_momega_witness_record_sat_l (k : M.Models KP) {c X A R}
    (hs : Spred_d (kp_pair_l k) c X A R) (tr : M.TransitiveSet X)
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) 4) (w : {x // M.mem x X}) :
    Formula.satisfies (ρ.push w) pr_momega_witness_record_m ↔
      ∃ v, Momega_witness_record_d k A (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val w.val v := by
  let J := kp_pair_l k
  let tag : Formula 1 8 := kpair0_m (.bound 3) (.bound 1) .newest
  have raw : Formula.satisfies (ρ.push w) pr_momega_witness_record_m ↔
      ∃ b : {x // M.mem x X}, M.mem b.val w.val ∧
        ∃ T : {x // M.mem x X}, M.mem T.val b.val ∧
          ∃ p : {x // M.mem x X}, M.mem p.val b.val ∧ KPair_d M w.val T.val p.val ∧
            ∃ v : Fin 5 → {x // M.mem x X}, (∀ j, M.mem (v j).val T.val) ∧
              Rt_tuple_d (fun j => (v j).val) p.val ∧ Ra_cut_d A (v 1).val (v 2).val ∧
              Ra_swc_d k (v 0).val (v 1).val (v 2).val (v 3).val (v 4).val
                (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val := by
    unfold pr_momega_witness_record_m
    simp only [momega_record_some_sat_l k hs, Formula.satisfies_conj_iff,
      pr_momega_record_payload_sat_l k hs tr]
    refine exists_congr (fun b => and_congr_right (fun _ => exists_congr (fun T =>
      and_congr_right (fun _ => exists_congr (fun p => and_congr_right (fun _ => and_congr ?_ Iff.rfl))))))
    let σ := (((ρ.push w).push b).push T).push p
    exact (pr_base_sat_l J k hs tr σ tag (kpair0_delta_l ..)).trans
      (kpair0_sat_l k.1 (pr_env_l J (hs := hs) σ) (.bound 3) (.bound 1) .newest)
  refine raw.trans ⟨?_, ?_⟩
  · rintro ⟨_, _, T, _, p, _, tag, v, hv, tuple, cut, cert⟩
    exact ⟨fun j => (v j).val, T.val, p.val, tag, hv, tuple, cut, cert⟩
  · rintro ⟨v, T, p, tag, hv, tuple, cut, cert⟩
    have code := tag
    obtain_dep ⟨_, b, _, fields, outer⟩ := code
    have bw : M.mem b w.val := (outer b).mpr (.inr rfl)
    have bX := tr w.val w.property b bw
    have Tb : M.mem T b := (fields T).mpr (.inl rfl)
    have pb : M.mem p b := (fields p).mpr (.inr rfl)
    have tX := tr b bX T Tb
    have pX := tr b bX p pb
    exact ⟨⟨b, bX⟩, bw, ⟨T, tX⟩, Tb, ⟨p, pX⟩, pb, tag,
      fun j => ⟨v j, tr T tX (v j) (hv j)⟩, hv, tuple, cut, cert⟩

theoremₛ momega_witness_record_exists_l {ω E α X A c R u a i s x n P r}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hX : Ja_value_d E α X) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r) (aX : M.mem a X) (uX : M.mem u X) (iw : M.mem i ω)
    (xX : M.mem x X) (yes : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x) :
    ∃ w v, M.mem w X ∧ v 0 = x ∧ Momega_witness_record_d (ZF.modelsKP Z) A u a i s w v := by
  let cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa hX).1
  obtain_dep ⟨U, D, Q, V, cut, cert⟩ := (ja_s1_witness_cert_of_cuts_l Z hw oa hX hs amen ha aX uX iw xX).mp yes
  let v : Fin 5 → M.Domain := fun j => [x, U.val, D.val, Q.val, V.val].get j
  have fields : ∀ j, M.mem (v j) X := Fin.cases xX (Fin.cases U.property (Fin.cases D.property
    (Fin.cases Q.property (Fin.cases V.property (fun j => Fin.elim0 j)))))
  obtain_dep ⟨p, tuple⟩ := rt_tuple_exists_l (ZF.modelsKP Z) v
  have pX := rd_tuple_mem_l (ZF.modelsKP Z) cl tuple fields
  obtain_dep ⟨T, tX, tt, pT⟩ := ja_transitive_enclosure_l Z hX pX
  obtain_dep ⟨w, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total T p
  have wX := cl .opair T p T tX pX tX w (rd_opair_value_l Z.1 tag)
  exact ⟨w, v, wX, rfl, T, p, tag, Rt_tuple_d.members_l (v := v) tuple tt pT, tuple, cut, cert⟩

theoremₛ momega_witness_record_value_l {ω E α X A c R u a i s w n P r}
    {v : Fin 5 → M.Domain} (hw : M.IsOmega ω) (hX : Ja_value_d E α X)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r) (iw : M.mem i ω)
    (wX : M.mem w X) (record : Momega_witness_record_d (ZF.modelsKP Z) A u a i s w v) :
    M.mem (v 0) X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s (v 0) := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hX
  obtain_dep ⟨T, _, tag, hv, _, cut, valid⟩ := record
  have tX := (tag.mem_l M tr wX).1
  have uX := tr T tX (v 1) (hv 1)
  have xX := tr T tX (v 0) (hv 0)
  obtain_dep ⟨tu, uu, xu, rel, cert⟩ := valid
  obtain_dep ⟨e, eu⟩ := rel.spred_l Z ⟨u, uu⟩ (fun y hy => ((ra_cut_iff_l.mp cut) y).mp hy |>.1)
  obtain_dep ⟨m, f, g, mw, sf, fill, upd, truth⟩ := cert.witness_l Z hw eu.1 uu iw xu
  have assign := upd.function_l (kp_pair_l (ZF.modelsKP Z)) (fill.function_l (kp_pair_l (ZF.modelsKP Z)) sf uu) iw xu
  have eval := ha.upward_l (kp_pair_l (ZF.modelsKP Z)) Z eu hs tu (tr (v 1) uX)
    (fun y hy => ((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy)) assign truth
  exact ⟨xX, m, f, g, mw, sf.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (tr (v 1) uX), fill, upd, eval⟩

end YesMetaZFC.SetTheory.InnerModel
