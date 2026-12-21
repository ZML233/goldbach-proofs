import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.MeasuredPrefixComparison

/-! # 实际测度项商的坍塌图比较 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 相对层图使用实际项商的原取值图及其 Mostowski 坍塌图。 -/
structure SharpSeedTermCollapse_d (S C X β k D f R : M.Domain) : Prop where
  layer : SharpSeedLayerMap_d Z S C X β k
  injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C X
  collapse : ∃ E q Q v P h,
    Et_quotient_d D f X R E q Q v P ∧ Wc_iso_d Q P C h ∧
    ∀ a x, Rd_entry_d a x k ↔ ∃ p, Rd_entry_d p a h ∧ Rd_entry_d p x v

private theorem sharp_seed_quotient_range_l
    {ω c X u₀ V A T Q₀ D f R E q Q v P C h k : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T Q₀ D f)
    (quotient : Et_quotient_d D f X R E q Q v P) (iso : Wc_iso_d Q P C h)
    (read : ∀ a x, Rd_entry_d a x k ↔ ∃ p, Rd_entry_d p a h ∧ Rd_entry_d p x v) :
    ∀ x, (∃ a, Rd_entry_d a x k) ↔ ∃ t, Rd_entry_d t x f := by
  obtain ⟨_, vf, range, onto⟩ := quotient.range_l Z (fn0_of_function_l (ZF.modelsKP Z) terms.graph)
  intro x
  constructor
  · rintro ⟨a, ax⟩
    obtain ⟨p, _, px⟩ := (read a x).mp ax
    exact (range x).mp (vf.bound_l px).2
  · intro hx
    obtain ⟨p, hp, px⟩ := onto x ((range x).mpr hx)
    obtain ⟨a, _, pa⟩ := iso.function.2.1 p hp
    exact ⟨a, (read a x).mpr ⟨p, pa, px⟩⟩

private theorem sharp_seed_term_collapse_range_l
    {ω c X u₀ V P T Q D f S C β k R : M.Domain}
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V P T Q D f)
    (d : SharpSeedTermCollapse_d Z S C X β k D f R) :
    ∀ x, (∃ a, Rd_entry_d a x k) ↔ ∃ t, Rd_entry_d t x f := by
  obtain ⟨_, _, _, _, _, _, quotient, iso, read⟩ := d.collapse
  exact sharp_seed_quotient_range_l Z terms quotient iso read

/-- 原实数作为实际项参数时，取值图和坍塌图给出固定整个实数种子的层图。 -/
theorem sharp_lr_term_collapse_l
    {ω B S c X R u₀ V A T Q₀ D f E q Q v P C h k β : M.Domain}
    (seed : Lr_seed_d Z ω B S) (standard : Omega_std_d ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zC : (rt_model_l C nc).Models ZF) (zX : (rt_model_l X nx).Models ZF)
    (ωX : M.mem ω X) (BX : M.mem B X)
    (space : Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨ω, ωX⟩ : (rt_model_l X nx).Domain) ⟨B, BX⟩)
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V A T Q₀ D f) (reals : M.MemberSubset B V)
    (quotient : Et_quotient_d D f X R E q Q v P) (iso : Wc_iso_d Q P C h)
    (read : ∀ a x, Rd_entry_d a x k ↔ ∃ p, Rd_entry_d p a h ∧ Rd_entry_d p x v)
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (elementary : ∀ {n} (φ : Formula 1 n), φ.FreeClosed →
      ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
        (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (oβ : M.IsOrdinal β) (cut : ∀ x, M.mem x β ↔ M.mem x X ∧ M.IsOrdinal x)
    (level : Ja_value_d S β X) :
    SharpSeedTermCollapse_d Z S C X β k D f R := by
  have realFn (x : M.Domain) (hx : M.mem x B) : Fn0_d ω ω x :=
    fn0_of_function_l (ZF.modelsKP Z) ((seed.1.2 x).mp hx)
  have range := sharp_seed_quotient_range_l Z terms quotient iso read
  have fixed := er_real_seed_l Z seed.2 seed.1.1 realFn tr iso.transitive ωX BX zX space
    kf km elementary standard (fun x hx => (range x).mpr (terms.seed_l Z seed.1.1 source tr (reals x hx)))
  exact ⟨⟨iso.transitive, tr, nc, nx, zC, zX, kf.1, elementary, fixed.1, fixed.2, oβ, cut, level⟩,
    kf, E, q, Q, v, P, h, quotient, iso, read⟩

private theorem sharp_seed_flat_edges_l
    {ω c X u₀ V P₀ T₀ Q₀ D₀ f₀ P₁ T₁ Q₁ D₁ f₁ : M.Domain}
    (left : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V P₀ T₀ Q₀ D₀ f₀)
    (right : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V P₁ T₁ Q₁ D₁ f₁) :
    ∀ t x, Rd_entry_d t x f₀ ↔ Rd_entry_d t x f₁ := by
  have codes : P₀ = P₁ := scode_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 left.codes right.codes
  subst P₁
  have labels : T₀ = T₁ :=
    Z.1.eq_of_same_members T₀ T₁ (fun t => (left.labels t).trans (right.labels t).symm)
  subst T₁
  have params : Q₀ = Q₁ :=
    Z.1.eq_of_same_members Q₀ Q₁ (fun s => (left.params s).trans (right.params s).symm)
  subst Q₁
  have domain : D₀ = D₁ :=
    Z.1.eq_of_same_members D₀ D₁ (fun t => (left.domain t).trans (right.domain t).symm)
  subst D₁
  exact fun t x => (left.values t x).trans (right.values t x).symm

/-- 独立产生的短项取值图与全项图在实际短域上的限制相同。
    同一测度的序数截口由此使短逆坍塌图包含于全图。 -/
theorem sharp_seed_measured_quotient_prefix_l
    {ω κ δ b U H e c Y B S u₀ V P T Q D f L V₀ P₀ T₀ Q₀ D₀ f₀ C X k l R : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (short : M.IsLimitOrdinal δ)
    (edge : Rd_entry_d δ b e) (measure : Nm_measure_d κ U) (large : M.mem H U)
    (ready : Ep_ready_d (kp_pair_l (ZF.modelsKP Z)) ω κ c Y B u₀ H)
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c Y u₀ V P T Q D f)
    (seeds : ∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e κ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e κ)
    (initial : Bp_initial_d (kp_pair_l (ZF.modelsKP Z)) e δ L)
    (union : ∀ x, M.mem x V₀ ↔ M.mem x B ∨ M.mem x L)
    (part : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c Y u₀ V₀ P₀ T₀ Q₀ D₀ f₀)
    (shortChart : SharpSeedTermCollapse_d Z S C Y κ k D₀ f₀ R)
    (fullChart : SharpSeedTermCollapse_d Z S X Y κ l D f R) :
    ∀ a x, Rd_entry_d a x k → Rd_entry_d a x l := by
  have subL : M.MemberSubset L H := by
    intro x hx
    obtain ⟨i, _, ix⟩ := (initial x).mp hx
    exact en.1.1.output_mem_of_pairMember ix
  have subV : M.MemberSubset V₀ V := fun x hx =>
    (seeds x).mpr (((union x).mp hx).imp_right (subL x))
  obtain ⟨_, _, f', part', read⟩ := terms.narrow_l Z hw subV
  have edges := sharp_seed_flat_edges_l Z part part'
  have shortRange x : (∃ a, Rd_entry_d a x k) ↔ ∃ t, Rd_entry_d t x f' :=
    (sharp_seed_term_collapse_range_l Z part shortChart x).trans
      (exists_congr fun t => edges t x)
  exact sharp_seed_measured_prefix_l Z hw lim short edge measure large ready terms seeds en inc initial union
    part' read shortChart.layer fullChart.layer shortChart.injection fullChart.injection shortRange
    (sharp_seed_term_collapse_range_l Z terms fullChart)

/-- 同一枚举和同一前缀的两次实际项商坍塌给出同一个源层和同一张逆坍塌图。 -/
theorem sharp_seed_quotient_prefix_choice_l
    {ω e δ c Y B S u₀ L₀ V₀ P₀ T₀ Q₀ D₀ f₀ C k
      L₁ V₁ P₁ T₁ Q₁ D₁ f₁ X l β R : M.Domain}
    (initial₀ : Bp_initial_d (kp_pair_l (ZF.modelsKP Z)) e δ L₀) (initial₁ : Bp_initial_d (kp_pair_l (ZF.modelsKP Z)) e δ L₁)
    (union₀ : ∀ x, M.mem x V₀ ↔ M.mem x B ∨ M.mem x L₀)
    (union₁ : ∀ x, M.mem x V₁ ↔ M.mem x B ∨ M.mem x L₁)
    (part₀ : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c Y u₀ V₀ P₀ T₀ Q₀ D₀ f₀)
    (part₁ : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c Y u₀ V₁ P₁ T₁ Q₁ D₁ f₁)
    (left : SharpSeedTermCollapse_d Z S C Y β k D₀ f₀ R)
    (right : SharpSeedTermCollapse_d Z S X Y β l D₁ f₁ R) :
    C = X ∧ k = l := by
  have sameL : L₀ = L₁ :=
    Z.1.eq_of_same_members L₀ L₁ (fun x => (initial₀ x).trans (initial₁ x).symm)
  subst L₁
  have sameV : V₀ = V₁ :=
    Z.1.eq_of_same_members V₀ V₁ (fun x => (union₀ x).trans (union₁ x).symm)
  subst V₁
  have edges := sharp_seed_flat_edges_l Z part₀ part₁
  have range (x : M.Domain) : (∃ a, Rd_entry_d a x k) ↔ ∃ a, Rd_entry_d a x l :=
    (sharp_seed_term_collapse_range_l Z part₀ left x).trans
      ((exists_congr fun t => edges t x).trans (sharp_seed_term_collapse_range_l Z part₁ right x).symm)
  have toRight := sharp_seed_initial_comparison_l Z left.layer right.layer left.injection right.injection
    (fun x => (range x).mp) (fun _ y _ _ _ => (range y).mpr)
  have toLeft := sharp_seed_initial_comparison_l Z right.layer left.layer right.injection left.injection
    (fun x => (range x).mpr) (fun _ y _ _ _ => (range y).mp)
  refine ⟨Z.1.eq_of_same_members C X (fun a => ⟨?_, ?_⟩), ?_⟩
  · intro ha
    obtain ⟨x, _, ax⟩ := left.layer.graph.2.2 a ha
    exact right.layer.graph.input_mem_of_pairMember (toRight a x ax)
  · intro ha
    obtain ⟨x, _, ax⟩ := right.layer.graph.2.2 a ha
    exact left.layer.graph.input_mem_of_pairMember (toLeft a x ax)
  · exact left.layer.graph.1.1.eq_of_pairMember_iff Z.1 right.layer.graph.1.1
      (fun a x => ⟨toRight a x, toLeft a x⟩)

end YesMetaZFC.SetTheory.InnerModel.Relative
