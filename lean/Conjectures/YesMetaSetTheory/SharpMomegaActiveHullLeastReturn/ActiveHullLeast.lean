import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullWitnessSelection

/-! # 规范良序与主动壳的最小见证 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def pr_momega_before_body_m {d} (zero x y : Term d) : Formula 1 (d + 8) :=
  .conj (pr_momega_order_mat_m (rt_lift_m 8 zero) (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest (.bound 7) (.bound 6))
    (.conj (pr_mem_m (rt_lift_m 8 x) (.bound 7))
      (pr_base_m (rd_entry0_m (rt_lift_m 8 y) (rt_lift_m 8 x) (.bound 6))))

private theoremₛ pr_momega_before_body_delta_l {d} (zero x y : Term d) :
    Pr_delta_d (pr_momega_before_body_m zero x y) :=
  .conj (pr_momega_order_mat_delta_l ..) (.conj (.member ..) (.pure (rd_entry0_delta_l ..)))

private theoremₛ pr_momega_before_body_closed_l {d} (zero x y : Term d)
    (hzero : zero.freeSupport = []) (hx : x.freeSupport = []) (hy : y.freeSupport = []) :
    (pr_momega_before_body_m zero x y).FreeClosed := by
  have lift (t : Term d) (h : t.freeSupport = []) : (rt_lift_m 8 t).freeSupport = [] := by
    simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using h
  exact ⟨pr_momega_order_mat_closed_l _ _ _ _ _ _ _ _ _ (lift zero hzero) rfl rfl rfl rfl rfl rfl rfl rfl,
    pr_mem_closed_l _ _ (lift x hx) rfl,
    pr_base_closed_l _ (rd_entry0_m_freeClosed _ _ _ (lift y hy) (lift x hx) rfl)⟩

private theoremₛ pr_momega_before_body_sat_l {X A c R}
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (tx : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d) (zero x y : Term d)
    (v : Fin 8 → {z // M.mem z X}) :
    Formula.satisfies (rt_push_d ρ 8 v) (pr_momega_before_body_m zero x y) ↔
      Ra_momega_order_d A (zero.eval ρ).val (v 5).val (v 4).val (v 3).val
        (v 2).val (v 1).val (v 0).val (v 7).val (v 6).val ∧
      M.mem (x.eval ρ).val (v 7).val ∧ Rd_entry_d (y.eval ρ).val (x.eval ρ).val (v 6).val := by
  let σ := rt_push_d ρ 8 v
  let y' := rt_lift_m 8 y
  let x' := rt_lift_m 8 x
  have slot (j : Fin 8) : (Term.bound (⟨j.val, by omega⟩ : Fin (d + 8))).eval σ = v j :=
    rt_push_new_l ρ v j
  have h₀ : (Term.bound 0 : Term (d + 8)).eval σ = v 0 := slot 0
  have h₁ : (Term.bound 1 : Term (d + 8)).eval σ = v 1 := slot 1
  have h₂ : (Term.bound 2 : Term (d + 8)).eval σ = v 2 := slot 2
  have h₃ : (Term.bound 3 : Term (d + 8)).eval σ = v 3 := slot 3
  have h₄ : (Term.bound 4 : Term (d + 8)).eval σ = v 4 := slot 4
  have h₅ : (Term.bound 5 : Term (d + 8)).eval σ = v 5 := slot 5
  have h₆ : (Term.bound 6 : Term (d + 8)).eval σ = v 6 := slot 6
  have h₇ : (Term.bound 7 : Term (d + 8)).eval σ = v 7 := slot 7
  have hz : (rt_lift_m 8 zero).eval σ = zero.eval ρ := by
    simpa [σ] using (rt_lift_eval_l ρ v zero)
  have hn : (Term.newest : Term (d + 8)).eval σ = v 0 := h₀
  have history :
      Formula.satisfies σ (pr_momega_order_mat_m (rt_lift_m 8 zero) (.bound 5) (.bound 4) (.bound 3)
        (.bound 2) (.bound 1) .newest (.bound 7) (.bound 6)) ↔
      Ra_momega_order_d A (zero.eval ρ).val (v 5).val (v 4).val (v 3).val
        (v 2).val (v 1).val (v 0).val (v 7).val (v 6).val := by
    simpa only [hz, hn, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇] using
      (pr_momega_order_mat_sat_l (ZF.modelsKP Z) hs tx σ (rt_lift_m 8 zero) (.bound 5) (.bound 4) (.bound 3)
        (.bound 2) (.bound 1) .newest (.bound 7) (.bound 6))
  have member : Formula.satisfies σ (pr_mem_m x' (.bound 7)) ↔ M.mem (x.eval ρ).val (v 7).val := by
    rw [pr_mem_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hs σ x' (.bound 7)]
    have hx' : x'.eval σ = x.eval ρ := by
      simpa [x', σ] using (rt_lift_eval_l ρ v x)
    rw [hx', h₇]
  have entry : Formula.satisfies σ (pr_base_m (rd_entry0_m y' x' (.bound 6))) ↔
      Rd_entry_d (y.eval ρ).val (x.eval ρ).val (v 6).val := by
    rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hs tx σ _ (rd_entry0_delta_l ..)]
    rw [rd_entry0_sat_l Z.1]
    rw [pr_eval_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) σ y', pr_eval_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) σ x',
      pr_eval_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) σ (.bound 6)]
    have hy' : y'.eval σ = y.eval ρ := rt_lift_eval_l ρ v y
    have hx' : x'.eval σ = x.eval ρ := rt_lift_eval_l ρ v x
    rw [hy', hx', h₆]
  change Formula.satisfies σ (pr_momega_before_body_m zero x y) ↔ _
  simp only [pr_momega_before_body_m, Formula.satisfies_conj_iff]
  exact and_congr history (and_congr member entry)

include Z in
private theoremₛ momega_before_cert_l {E α β X F zero one A c R W}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (zeroX : M.mem zero X) (x y : {z // M.mem z X}) :
    (∃ v : Fin 8 → {z // M.mem z X},
      Ra_momega_order_d A zero (v 5).val (v 4).val (v 3).val (v 2).val (v 1).val (v 0).val (v 7).val (v 6).val ∧
      M.mem x.val (v 7).val ∧ Rd_entry_d y.val x.val (v 6).val) ↔ Rd_entry_d y.val x.val W := by
  let K := ZF.models_kpi_l Z
  constructor
  · rintro ⟨v, hist, xU, before⟩
    obtain_dep ⟨b, bo, seg⟩ :=
      (ra_momega_order_mat_read_l Z (S := (v 6).val) oa source active ne zeroX (v 7).property).mp
        ⟨v 5, v 4, v 3, v 2, v 1, v 0, hist⟩
    have initial := ra_order_inside_l K bo ob seg whole (v 7).property
    obtain_dep ⟨Y, hu, hr, read⟩ := ra_order_value_equation_l K seg
    have yU : M.mem y.val (v 7).val := by
      obtain_dep ⟨p, hp, hpS⟩ := before
      obtain_dep ⟨V, T, hVT, hpT⟩ := (rp_union_entry_l hr p).mp hpS
      obtain_dep ⟨c, hc, B, Q, hB, step⟩ := (read V T).mp hVT
      have wo := (ra_order_coherence_l K (bo.mem hc) hB).2.1
      have hbound := (ra_order_step_correct_l (KPi.models_iff_l.mp K).1 wo step).2.2.1
      have hxyT : Rd_entry_d y.val x.val T := ⟨p, hp, hpT⟩
      exact (rp_union_entry_l hu y.val).mpr ⟨V, T, hVT, (hbound.entry_l hxyT).1⟩
    exact (initial.2 y.val x.val xU).mpr ⟨yU, before⟩
  · intro before
    obtain_dep ⟨b, U, uX, S, bo, seg, xU⟩ := ja_order_cover_l Z oa source x.property
    have initial := ra_order_inside_l K bo ob seg whole uX
    have sX : M.mem S X := by
      have tx := ja_value_trans_l K source
      obtain_dep ⟨p, hp, tag⟩ := seg
      obtain_dep ⟨V, vX, tv, pV, _⟩ := ra_order_history_in_l K (ja_value_closed_l K oa source) tx uX bo hp tag
      exact tx V vX S (tag.mem_l M tv pV).2
    obtain_dep ⟨b', p, T, D, L, Q, hist⟩ :=
      (ra_momega_order_mat_read_l Z (S := S) oa source active ne zeroX uX).mpr ⟨b, bo, seg⟩
    let v : Fin 8 → {z // M.mem z X} := fun j => [Q, L, D, T, p, b', ⟨S, sX⟩, ⟨U, uX⟩].get j
    exact ⟨v, hist, xU, ((initial.2 y.val x.val xU).mp before).2⟩

include Z in
private theoremₛ momega_closed_formula_witness_l {ω X A c R zero C Y}
    (hw : M.IsOmega ω) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (tx : M.TransitiveSet X)
    (sub : M.MemberSubset Y X) (zeroY : M.mem zero Y)
    (codes : ∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (closed : Ssk_closed_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero C Y) {d} {p : Formula 1 (d + 1)}
    (hp : Pr_sigma1_d p) (cp : p.FreeClosed) (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (inside : ∀ i, M.mem (ρ.bound i).val Y) (yes : ∃ x, Formula.satisfies (ρ.push x) p) :
    ∃ x, M.mem x.val Y ∧ Formula.satisfies (ρ.push x) p := by
  obtain_dep ⟨a, n, F, r, i, b, s, ha, iw, bw, fs, read⟩ :=
    pr_s1_query_l Z hw hs tx sub zeroY hp cp ρ inside
  obtain ⟨x, hit⟩ := yes
  obtain_dep ⟨y, yY, hy⟩ := closed a i b s ((codes a).mpr ⟨n, F, r, ha⟩) iw bw fs
    ⟨x.val, x.property, (read x).mpr hit⟩
  exact ⟨⟨y, sub y yY⟩, yY, (read _).mp hy⟩

/-- 一个候选若比壳内最小见证更早，联合查询在同一壳内返回一个更早的真候选。 -/
theoremₛ momega_closed_under_least_return_l
    {ω E α β X F zero one A c R W C Y a n P r i s b x}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (sub : M.MemberSubset Y X) (nat : M.MemberSubset ω Y) (zeroY : M.mem zero Y)
    (rud : Rd_closed_d Y) (closed : Ssk_closed_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero C Y)
    (codes : ∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r) (iw : M.mem i ω) (bw : M.mem b ω)
    (fs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b Y)
    (aX : M.mem a X) (sX : M.mem s X)
    (truth : ∀ (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 5),
      (ρ.bound 1).val = zero → (ρ.bound 2).val = a → (ρ.bound 3).val = i → (ρ.bound 4).val = s →
      (Formula.satisfies ρ pr_swt_m ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s (ρ.bound 0).val))
    (xX : M.mem x X) (yes : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s x)
    (minimal : ∀ y, M.mem y X → Rd_entry_d y x W → ¬ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s y) : M.mem x Y := by
  let K := ZF.models_kpi_l Z
  let tx := ja_value_trans_l K source
  let wo := (ra_order_coherence_l K ob whole).2.1
  have zeroX := sub zero zeroY
  have aY := rd_sformula_mem_l Z hw rud nat ha.1
  have sY := rd_finite_seq_mem_l Z hw rud zeroY bw fs
  obtain_dep ⟨y₀, y₀Y, hy₀⟩ := closed a i b s ((codes a).mpr ⟨n, P, r, ha⟩) iw bw fs ⟨x, xX, yes⟩
  obtainₛ U, marks := ⟪y ∈ Y | Ssk_wit_d(ω, c, X, zero, a, i, s, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨y, yU, ymin⟩ := wo.least U (fun y hy => sub y ((marks y).mp hy).1)
    ⟨y₀, (marks y₀).mpr ⟨y₀Y, hy₀⟩⟩
  obtain ⟨yY, hy⟩ := (marks y).mp yU
  have yX := sub y yY
  rcases (wo.linear.2.2 x xX y yX).imp_left (Z.1.eq_of_same_members x y) with eq | before | after
  · exact eq.symm ▸ yY
  · let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1
    let η : Env N 5 := ⟨fun j => [⟨zero, zeroX⟩, ⟨a, aX⟩, ⟨i, sub i (nat i iw)⟩, ⟨s, sX⟩, ⟨y, yX⟩].get j,
      fun _ => ⟨zero, zeroX⟩⟩
    let arg : Fin 5 → Term 14 := fun j => .bound ⟨8 + j.val, by omega⟩
    let guard : Formula 1 14 := pr_momega_before_body_m (.bound 1 : Term 6) (.bound 5) .newest
    have guardClosed : guard.FreeClosed := pr_momega_before_body_closed_l _ _ _ rfl rfl rfl
    have satClosed : (pr_swt_m.bind arg).FreeClosed :=
      (Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) pr_swt_m).mpr pr_swt_closed_l
    obtain ⟨q, hq, cq, qread⟩ := pr_s1_guard_l (pr_momega_before_body_delta_l ..) guardClosed
      (pr_swt_sigma1_l.bind_l arg) satClosed
    let p := rt_exists_m 8 q
    have read (z : N.Domain) : Formula.satisfies (η.push z) p ↔
        Rd_entry_d z.val y W ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s z.val := by
      have row (v : Fin 8 → N.Domain) : Formula.satisfies (rt_push_d (η.push z) 8 v) q ↔
          (Ra_momega_order_d A zero (v 5).val (v 4).val (v 3).val (v 2).val (v 1).val (v 0).val
            (v 7).val (v 6).val ∧ M.mem y (v 7).val ∧ Rd_entry_d z.val y (v 6).val) ∧
          Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s z.val := by
        refine (qread _).trans (and_congr
          (pr_momega_before_body_sat_l Z hs tx (η.push z) (.bound 1) (.bound 5) .newest v) ?_)
        have env_eq : (fun j => (arg j).eval (rt_push_d (η.push z) 8 v)) =
            (fun j : Fin 5 => (η.push z).bound j.castSucc) := by
          funext j
          exact rt_push_old_l (η.push z) v j.castSucc
        refine (Formula.satisfies_bind _ arg _).trans
          ((Formula.closed_env_l pr_swt_m pr_swt_closed_l
            (η := ⟨fun j => (η.push z).bound j.castSucc, fun _ => z⟩) env_eq).trans ?_)
        exact truth ⟨fun j => (η.push z).bound j.castSucc, fun _ => z⟩ rfl rfl rfl rfl
      change Formula.satisfies (η.push z) (rt_exists_m 8 q) ↔ _
      rw [rt_exists_sat_l]
      have order := momega_before_cert_l Z oa source ob whole active ne hs zeroX ⟨y, yX⟩ z
      constructor
      · rintro ⟨v, h⟩
        obtain ⟨hist, hit⟩ := (row v).mp h
        exact ⟨order.mp ⟨v, hist⟩, hit⟩
      · rintro ⟨before, hit⟩
        obtain ⟨v, hist⟩ := order.mpr before
        exact ⟨v, (row v).mpr ⟨hist, hit⟩⟩
    have inside : ∀ j, M.mem (η.bound j).val Y :=
      Fin.cases zeroY (Fin.cases aY (Fin.cases (nat i iw) (Fin.cases sY (Fin.cases yY (fun j => j.elim0)))))
    have hp : Pr_sigma1_d p :=
      .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE hq
    obtain ⟨z, zY, hz⟩ := momega_closed_formula_witness_l Z hw hs tx sub zeroY codes closed
      hp ((rt_exists_closed_l q).mpr cq) η inside
      ⟨⟨x, xX⟩, (read ⟨x, xX⟩).mpr ⟨before, yes⟩⟩
    obtain ⟨zy, hz⟩ := (read z).mp hz
    rcases (ymin z.val ((marks z.val).mpr ⟨zY, hz⟩)).imp_left (Z.1.eq_of_same_members y z.val) with eq | yz
    · exact (wo.linear.2.1.1 z.val z.property (eq ▸ zy)).elim
    · exact (wo.linear.2.1.1 z.val z.property (wo.linear.2.1.2 z.val z.property y yX z.val z.property zy yz)).elim
  · exact (minimal y yX after hy).elim

/-- 逐个主动截面的局部真值证书给出原规范良序下的最小返回值闭性。 -/
theoremₛ momega_closed_under_least_return_of_cuts_l
    {ω E α β X F zero one A c R W C Y a n P r i s b x}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (sub : M.MemberSubset Y X) (nat : M.MemberSubset ω Y) (zeroY : M.mem zero Y)
    (rud : Rd_closed_d Y) (closed : Ssk_closed_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero C Y)
    (codes : ∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r) (iw : M.mem i ω) (bw : M.mem b ω)
    (fs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b Y) (xX : M.mem x X) (yes : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s x)
    (minimal : ∀ y, M.mem y X → Rd_entry_d y x W → ¬ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s y) : M.mem x Y := by
  have aX := sub a (rd_sformula_mem_l Z hw rud nat ha.1)
  have sX := sub s (rd_finite_seq_mem_l Z hw rud zeroY bw fs)
  apply momega_closed_under_least_return_l Z hw oa source ob whole active ne hs sub nat zeroY rud closed
    codes ha iw bw fs aX sX _ xX yes minimal
  intro ρ e₁ e₂ e₃ e₄
  exact (pr_swt_read_of_cuts_l Z hw oa source hs amen ρ (e₂.symm ▸ ha) (e₃.symm ▸ iw)).trans
    (by rw [e₁, e₂, e₃, e₄])

/-- 任意包含内部自然数的见证闭集都包含同一选择图生成的原主动壳。 -/
theoremₛ momega_hull_subset_of_witness_closed_l
    {ω E α β X F zero one A c R W C T S G H Y}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H)
    (sub : M.MemberSubset Y X) (nat : M.MemberSubset ω Y) (zeroY : M.mem zero Y)
    (rud : Rd_closed_d Y) (closed : Ssk_closed_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero C Y) : M.MemberSubset H Y := by
  apply hull.2.2.2 Y nat
  rintro x ⟨b, s, t, p, bw, fs, tT, tag, entry⟩
  obtain_dep ⟨xX, t', _, s', _, a, i, tag', label, yes, minimal⟩ := (table p x).mp entry
  obtain ⟨sameLabel, sameArgs⟩ := kpair_injective_l M tag' tag
  subst t'
  subst s'
  obtain_dep ⟨a', aC, i', iw, label'⟩ := (labels t).mp tT
  obtain ⟨sameCode, sameIndex⟩ := kpair_injective_l M label' label
  subst a'
  subst i'
  obtain_dep ⟨n, P, r, ha⟩ := (codes a).mp aC
  exact momega_closed_under_least_return_of_cuts_l Z hw oa source ob whole active ne hs amen
    sub nat zeroY rud closed codes ha iw bw fs xX yes minimal

end YesMetaZFC.SetTheory.InnerModel
