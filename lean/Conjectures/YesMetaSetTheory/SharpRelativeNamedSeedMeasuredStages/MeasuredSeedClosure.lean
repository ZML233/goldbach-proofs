import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredStageProducer
import YesMetaZFC.Model.SetTheory.ProjectTarski

/-! # 从实际项值的见证闭包坍塌一般传递种子 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一原取值图的像既包含种子又对原公式的见证闭合时，实际项商的逆坍塌固定种子。 -/
theorem sharp_seed_term_collapse_of_witness_l
    {ω c X R u₀ V A T P D f S β : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (ts : M.TransitiveSet S) {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (flat : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T P D f)
    (base : ∀ x, x = S ∨ M.mem x S → M.mem x V)
    (closedRange : ∀ {n} (φ : UnarySchema n) (ρ : Env (rt_model_l X nx) n),
      (∀ i, ∃ t, Rd_entry_d t (ρ.bound i).val f) → (∃ x, φ.denote ρ x) →
        ∃ x, φ.denote ρ x ∧ ∃ t, Rd_entry_d t x.val f)
    (ord : M.IsOrdinal β) (cut : ∀ a, M.mem a β ↔ M.mem a X ∧ M.IsOrdinal a)
    (level : Ja_value_d S β X) : ∃ C k, SharpSeedTermCollapse_d Z S C X β k D f R := by
  have ff := fn0_of_function_l (ZF.modelsKP Z) flat.graph
  obtain_dep ⟨Eqv, q, Q, v, quotientRelation, quotient⟩ := et_quotient_exists_l Z ff R
  obtain_dep ⟨_, vf, range, onto⟩ := quotient.range_l Z ff
  have baseValue x hx := flat.seed_l Z hw source tr (base x hx)
  obtain ⟨p, hp, _⟩ := onto S ((range S).mpr (baseValue S (Or.inl rfl)))
  let U : Structure.{u} := ⟨{a // M.mem a Q}, ⟨⟨p, hp⟩⟩, fun a b => Rd_entry_d a.val b.val quotientRelation⟩
  let N := rt_model_l X nx
  let Eval (a : U.Domain) (x : N.Domain) := Rd_entry_d a.val x.val v
  have total (a : U.Domain) : ∃ x, Eval a x := by
    obtain ⟨x, hx, ax⟩ := quotient.values.2.1 a.val a.property
    exact ⟨⟨x, hx⟩, ax⟩
  have mem {a b : U.Domain} {x y : N.Domain} (ax : Eval a x) (by₀ : Eval b y) : U.mem a b ↔ N.mem x y :=
    (quotient.atoms a.val b.val x.val y.val ax by₀).trans ((source.2 x.val y.val).trans
      ⟨fun h => h.2.2, fun h => ⟨x.property, y.property, h⟩⟩)
  have witnesses {n} (φ : UnarySchema n) (ρ : Env U n) (τ : Env N n)
      (args : ∀ i, Eval (ρ.bound i) (τ.bound i)) (yes : ∃ x, φ.denote τ x) :
      ∃ a x, Eval a x ∧ φ.denote τ x := by
    obtain ⟨x, hx, hit⟩ := closedRange φ τ
      (fun i => (range (τ.bound i).val).mp (vf.bound_l (args i)).2) yes
    obtain ⟨a, ha, ax⟩ := onto x.val ((range _).mpr hit)
    exact ⟨⟨a, ha⟩, x, ax, hx⟩
  have elem {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env U n) (τ : Env N n)
      (args : ∀ i, Eval (ρ.bound i) (τ.bound i)) : Formula.satisfies ρ φ ↔ Formula.satisfies τ φ :=
    pc_tarski_l (M := U) (N := N) Eval total (fun {_ _ _ _} => mem) witnesses φ closed ρ τ args
  have ext : Extensional U := by
    refine ⟨fun a b same => ?_⟩
    obtain ⟨x, ax⟩ := total a
    obtain ⟨y, by₀⟩ := total b
    let ρ : Env U 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    let τ : Env N 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
    let φ := Formula.extensionalEq (.bound 0 : Term 2) (.bound 1)
    have yes : Formula.satisfies ρ φ := (Formula.satisfies_atom_extensionalEq_iff ρ ..).mpr same
    have xy : x = y := (Formula.satisfies_extensionalEq_iff_eq native.1 τ (.bound 0) (.bound 1)).mp
      ((elem φ (by decide) ρ τ (Fin.cases ax (fun _ => by₀))).mp yes)
    exact Subtype.ext (quotient.injective a.val b.val x.val ax (xy.symm ▸ by₀))
  have model : U.Models ZF := by
    refine ⟨ext, fun φ belongs => (Structure.satisfiesSentence_iff U φ).mpr (fun free => ?_)⟩
    let τ : Env N 0 := ⟨Fin.elim0, fun _ => ⟨u₀, flat.point⟩⟩
    exact (elem φ.formula φ.freeClosed ⟨Fin.elim0, free⟩ τ (fun i => Fin.elim0 i)).mpr
      ((Structure.satisfiesSentence_iff N φ).mp (native.2 φ belongs) τ.free)
  have qext : Wc_ext_d Q quotientRelation := fun a ha b hb same =>
    congrArg Subtype.val (ext.eq_of_same_members (⟨a, ha⟩ : U.Domain) ⟨b, hb⟩ (fun x => same x.val x.property))
  have wf : Wf_rel_d X R := by
    intro Y _ hn
    obtain_dep ⟨a, ha, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) hn
    exact ⟨a, ha, fun b hb ba => minimal b hb ((source.2 b a).mp ba).2.2⟩
  obtain_dep ⟨C, h, iso⟩ := wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) (quotient.wf_l Z wf) qext
  obtainₛ g, gf, gspec := ⟪invₛ(h)⟫ via (iso.bijection_l (ZF.modelsKP Z))
  obtainₛ k, kf, ks := ⟪v ∘ g⟫ via gf.1.1, (fn0_function_l (ZF.modelsKP Z) quotient.values)
  have chart a x : Rd_entry_d a x k ↔ ∃ q₀, Rd_entry_d q₀ a h ∧ Rd_entry_d q₀ x v :=
    (ks a x).trans ⟨fun ⟨_, q₀, aq, qx⟩ => ⟨q₀, (gspec a q₀).mp aq, qx⟩,
      fun ⟨q₀, qa, qx⟩ => ⟨(iso.function.bound_l qa).2, q₀, (gspec a q₀).mpr qa, qx⟩⟩
  have inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C X := ⟨kf, by
    intro a b x ax bx
    obtain ⟨q₀, qa, qx⟩ := (chart a x).mp ax
    obtain ⟨q₁, qb, q'x⟩ := (chart b x).mp bx
    exact (fn0_function_l (ZF.modelsKP Z) iso.function).1.2 q₀ a b qa (quotient.injective q₀ q₁ x qx q'x ▸ qb)⟩
  obtain ⟨a₀, ha₀, _⟩ := iso.function.2.1 p hp
  let nc : Nonempty {a // M.mem a C} := ⟨⟨a₀, ha₀⟩⟩
  let A₀ := rt_model_l C nc
  let Collapse (p : U.Domain) (a : A₀.Domain) := Rd_entry_d p.val a.val h
  have left (p : U.Domain) : ∃ a, Collapse p a := by
    obtain ⟨a, ha, pa⟩ := iso.function.2.1 p.val p.property
    exact ⟨(⟨a, ha⟩ : A₀.Domain), pa⟩
  have right (a : A₀.Domain) : ∃ p, Collapse p a := by
    obtain ⟨q₀, hq, qa⟩ := iso.onto a.val a.property
    exact ⟨(⟨q₀, hq⟩ : U.Domain), qa⟩
  have preserves {p q₀ : U.Domain} {a b : A₀.Domain} (pa : Collapse p a) (qb : Collapse q₀ b) :
      U.mem p q₀ ↔ A₀.mem a b := iso.member _ p.property _ q₀.property _ a.property _ b.property pa qb
  have single {p : U.Domain} {a b : A₀.Domain} (pa : Collapse p a) (pb : Collapse p b) : a = b :=
    Subtype.ext ((fn0_function_l (ZF.modelsKP Z) iso.function).1.2 p.val a.val b.val pa pb)
  have nativeC : A₀.Models ZF :=
    pc_models_l (M := U) (N := A₀) Collapse left right (fun {_ _ _ _} => preserves)
      (fun {_ _ _} => single) model
  have elementary {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env A₀ n) (τ : Env N n)
      (args : ∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) :
      Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
    obtain_dep ⟨w, reads⟩ := wt_collect_l fun i => (chart _ _).mp (args i)
    let σ : Env U n := ⟨fun i => ⟨w i, (iso.function.bound_l (reads i).1).1⟩, fun _ => ⟨p, hp⟩⟩
    exact (pc_formula_l (M := U) (N := A₀) Collapse left right (fun {_ _ _ _} => preserves) φ closed σ ρ
      (fun i => (reads i).1)).symm.trans (elem φ closed σ τ (fun i => (reads i).2))
  have km a b x y (ax : Rd_entry_d a x k) (by₀ : Rd_entry_d b y k) : M.mem a b ↔ M.mem x y := by
    obtain ⟨p₀, pa, px⟩ := (chart a x).mp ax
    obtain ⟨p₁, pb, py⟩ := (chart b y).mp by₀
    exact (iso.member p₀ (iso.function.bound_l pa).1 p₁ (iso.function.bound_l pb).1
      a (iso.function.bound_l pa).2 b (iso.function.bound_l pb).2 pa pb).symm.trans
      ((quotient.atoms p₀ p₁ x y px py).trans ((source.2 x y).trans
        ⟨fun h => h.2.2, fun edge => ⟨(quotient.values.bound_l px).2, (quotient.values.bound_l py).2, edge⟩⟩))
  obtainₛ S₁, insert := ⟪S ∪ {S}⟫
  have tr₁ : M.TransitiveSet S₁ := by
    intro x hx y hy
    refine (insert y).mpr (Or.inl ?_)
    rcases (insert x).mp hx with hx | rfl
    · exact ts x hx y hy
    · exact hy
  have covers x (hx : M.mem x S₁) : ∃ a, Rd_entry_d a x k := by
    have hx' : x = S ∨ M.mem x S := ((insert x).mp hx).elim Or.inr Or.inl
    obtain ⟨w, hw₀, wx⟩ := onto x ((range x).mpr (baseValue x hx'))
    obtain ⟨a, _, wa⟩ := iso.function.2.1 w hw₀
    exact ⟨a, (chart a x).mpr ⟨w, wa, wx⟩⟩
  have fixed := (mem_embedding_fixed_l Z iso.transitive inj km tr₁ covers).2
  exact ⟨C, k, ⟨⟨iso.transitive, tr, nc, nx, nativeC, native, kf, elementary,
    fixed S ((insert S).mpr (Or.inr rfl)), fun x hx => fixed x ((insert x).mpr (Or.inl hx)),
    ord, cut, level⟩, inj, Eqv, q, Q, v, quotientRelation, h, quotient, iso, chart⟩⟩

/-- 一般种子的全窗和各短阶段只需实际平坦取值域的见证闭包。 -/
theorem sharp_seed_measured_window_of_witness_l {ω B S u₀ κ U H e c X R : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tr : M.TransitiveSet X) (point : M.mem u₀ X) (base : M.MemberSubset B X)
    (ts : M.TransitiveSet S) (seed : ∀ x, x = S ∨ M.mem x S → M.mem x B)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (level : Ja_value_d S κ X) (cut : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    (measure : Nm_measure_d κ U) (large : M.mem H U) (ready : Ep_ready_d (kp_pair_l (ZF.modelsKP Z)) ω κ c X B u₀ H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e κ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e κ)
    (witness : ∀ {L V A T P D f}, M.MemberSubset L H →
      (∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x L) → Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T P D f →
      ∀ {n} (φ : UnarySchema n) (ρ : Env (rt_model_l X nx) n),
        (∀ i, ∃ t, Rd_entry_d t (ρ.bound i).val f) → (∃ x, φ.denote ρ x) →
          ∃ x, φ.denote ρ x ∧ ∃ t, Rd_entry_d t x.val f) :
    ∃ W : SharpSeedMeasuredWindow_m Z ω B S u₀, W.height = κ ∧ W.measureSet = U ∧ W.enumeration = e ∧
      ∀ δ, M.IsLimitOrdinal δ → M.mem δ κ → ∃ C k E L, SharpSeedMeasuredStage_d Z W δ C k E L :=
  sharp_seed_measured_window_l Z hw lim source tr point base (fun a ha => ((cut a).mp ha).1)
    measure large ready en inc (fun sub union flat =>
      sharp_seed_term_collapse_of_witness_l Z hw source tr ts native flat
        (fun x hx => (union x).mpr (Or.inl (seed x hx))) (witness sub union flat) lim.1 cut level)

end YesMetaZFC.SetTheory.InnerModel.Relative
