import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassStages

/-! # 相容临界截段的类并及原测试 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {ω c₀ : M.Domain} (h : Nd_top_prefix_family_d Z ω c₀)

/-- The class carrier is the union of the actual critical rank cuts. -/
def Nd_top_prefix_family_d.contains (x : M.Domain) : Prop :=
  ∃ i : {i : M.Domain // M.IsOrdinal i}, M.mem x (h.cut Z i)

theoremₛ Nd_top_prefix_family_d.contains_transitive_l {a b : M.Domain}
    (aL : h.contains Z a) (ba : M.mem b a) : h.contains Z b := by
  obtain ⟨i, ha⟩ := aL
  exact ⟨i, h.cut_transitive_l Z i a ha b ba⟩

noncomputable def Nd_top_prefix_family_d.class_model_l : Structure.{u} where
  Domain := {x : M.Domain // h.contains Z x}
  nonempty := by
    obtain ⟨x⟩ := h.cut_nonempty_l Z h.root
    exact ⟨⟨x.val, h.root, x.property⟩⟩
  mem x y := M.mem x.val y.val

theoremₛ Nd_top_prefix_family_d.class_ext_l : Extensional (h.class_model_l Z) := by
  refine ⟨fun a b same => Subtype.ext (Z.1.eq_of_same_members a.val b.val (fun x => ?_))⟩
  exact ⟨fun hx => (same ⟨x, h.contains_transitive_l Z a.property hx⟩).mp hx,
    fun hx => (same ⟨x, h.contains_transitive_l Z b.property hx⟩).mpr hx⟩

theoremₛ Nd_top_prefix_family_d.class_all_ordinals_l (δ : M.Domain) (oδ : M.IsOrdinal δ) :
    h.contains Z δ := h.cut_covers_ordinals_l Z δ oδ

/-- No ambient set contains the whole union. -/
theoremₛ Nd_top_prefix_family_d.class_proper_l (A : M.Domain) :
    ∃ x, h.contains Z x ∧ ¬ M.mem x A := by
  obtain_dep ⟨δ, V, rank, hA⟩ := ZF.v_cover_l (kp_pair_l (ZF.modelsKP Z)) Z A
  have ord := v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rank
  refine ⟨δ, h.class_all_ordinals_l Z δ ord, ?_⟩
  intro hδ
  exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (ZF.v_ordinal_height_l Z rank ord (v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank A hA δ hδ))

noncomputable def Nd_top_prefix_family_d.cut_model_l (i : {i : M.Domain // M.IsOrdinal i}) : Structure.{u} :=
  rt_model_l (h.cut Z i) (h.cut_nonempty_l Z i)

noncomputable def Nd_top_prefix_family_d.include_cut_l (i : {i : M.Domain // M.IsOrdinal i})
    (x : (h.cut_model_l Z i).Domain) : (h.class_model_l Z).Domain :=
  ⟨x.val, i, x.property⟩

private theoremₛ nd_top_class_mem_full_l (i : {i : M.Domain // M.IsOrdinal i}) (x : (h.cut_model_l Z i).Domain)
    (y : (h.class_model_l Z).Domain) :
    (h.class_model_l Z).mem y (h.include_cut_l Z i x) ↔
      ∃ z : (h.cut_model_l Z i).Domain, (h.cut_model_l Z i).mem z x ∧ h.include_cut_l Z i z = y := by
  refine ⟨fun hy => ⟨⟨y.val, h.cut_transitive_l Z i x.val x.property y.val hy⟩, hy, Subtype.ext rfl⟩, ?_⟩
  rintro ⟨z, hz, eq⟩
  have inClass : (h.class_model_l Z).mem (h.include_cut_l Z i z) (h.include_cut_l Z i x) := hz
  exact eq ▸ inClass

private theoremₛ nd_top_class_common_l (zf : M.Models ZF) (i j : {i : M.Domain // M.IsOrdinal i}) :
    ∃ k : {i : M.Domain // M.IsOrdinal i}, (i.val = k.val ∨ M.mem i.val k.val) ∧ (j.val = k.val ∨ M.mem j.val k.val) := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) i.property j.property with eq | lt | gt
  · exact ⟨j, Or.inl eq, Or.inl rfl⟩
  · exact ⟨j, Or.inr lt, Or.inl rfl⟩
  · exact ⟨i, Or.inl rfl, Or.inr gt⟩

private theoremₛ nd_top_cut_pairs_l (i : {i : M.Domain // M.IsOrdinal i}) (a b : M.Domain)
    (ha : M.mem a (h.cut Z i)) (hb : M.mem b (h.cut Z i)) :
    ∃ p, M.mem p (h.cut Z i) ∧ Pair_d M p a b := by
  let s := h.stage i
  have cut := h.cut_rank_l Z i
  have tx := s.source.transitive
  obtain_dep ⟨p, hp, pair⟩ := (s.source.algebra_l (ZF.modelsKP Z)).pair a b
    (tx (h.cut Z i) cut.member a ha) (tx (h.cut Z i) cut.member b hb)
  exact ⟨p, cut.hierarchy.pair_mem_l Z tx cut.member (h.stage_critical_limit_l Z i) ha hb hp pair, pair⟩

/-- The cut reads its native pairing through its own limit rank history. -/
noncomputable def Nd_top_prefix_family_d.cut_pair_l (i : {i : M.Domain // M.IsOrdinal i}) :
    kpair_convention_l.Interpretation (h.cut_model_l Z i) :=
  rt_pair_l (h.cut_transitive_l Z i) (h.cut_nonempty_l Z i) Z.1 (nd_top_cut_pairs_l Z h i)

/-- A pair in the union is formed in a common actual critical cut. -/
noncomputable def Nd_top_prefix_family_d.class_pair_l :
    kpair_convention_l.Interpretation (h.class_model_l Z) :=
  kpair_interpretation_l _ (h.class_ext_l Z) (fun a b => by
    obtain ⟨i, ha⟩ := a.property
    obtain ⟨j, hb⟩ := b.property
    obtain ⟨k, ik, jk⟩ := nd_top_class_common_l Z i j
    obtain_dep ⟨_, _, _, _, sub, _, _, _, _⟩ := h.edge_cut_l Z i k ik
    obtain_dep ⟨_, _, _, _, sub', _, _, _, _⟩ := h.edge_cut_l Z j k jk
    obtain_dep ⟨p, hp, pair⟩ := nd_top_cut_pairs_l Z h k a.val b.val (sub a.val ha) (sub' b.val hb)
    have same (x y : (h.class_model_l Z).Domain) : x.val = y.val ↔ x = y :=
      ⟨fun eq => Subtype.ext eq, fun eq => congrArg (fun a : (h.class_model_l Z).Domain => a.val) eq⟩
    exact ⟨⟨p, k, hp⟩, fun x => (pair x.val).trans (or_congr (same x a) (same x b))⟩)

private theoremₛ nd_top_class_common_point_l (i : {i : M.Domain // M.IsOrdinal i}) (x : (h.class_model_l Z).Domain) :
    ∃ (k : {i : M.Domain // M.IsOrdinal i}) (e : (h.cut_model_l Z i).Domain → (h.cut_model_l Z k).Domain)
      (a : (h.cut_model_l Z k).Domain),
      Pe_d (M := h.cut_model_l Z i) (N := h.cut_model_l Z k) e ∧
      h.include_cut_l Z k a = x ∧ ∀ t, h.include_cut_l Z k (e t) = h.include_cut_l Z i t := by
  obtain ⟨j, hx⟩ := x.property
  obtain ⟨k, ik, jk⟩ := nd_top_class_common_l Z i j
  obtain_dep ⟨_, _, _, _, sub, _, _, _, elem⟩ := h.edge_cut_l Z i k ik
  obtain_dep ⟨_, _, _, _, sub', _, _, _, _⟩ := h.edge_cut_l Z j k jk
  exact ⟨k, fun t => ⟨t.val, sub t.val t.property⟩, ⟨x.val, sub' x.val hx⟩,
    elem, Subtype.ext rfl, fun _ => Subtype.ext rfl⟩

private theoremₛ nd_top_class_env_l {i k : {i : M.Domain // M.IsOrdinal i}}
    (e : (h.cut_model_l Z i).Domain → (h.cut_model_l Z k).Domain)
    (same : ∀ t, h.include_cut_l Z k (e t) = h.include_cut_l Z i t)
    {n} (ρ : Env (h.cut_model_l Z i) n) :
    image_env_l (h.include_cut_l Z k) (image_env_l e ρ) = image_env_l (h.include_cut_l Z i) ρ := by
  unfold image_env_l
  rw [Env.mk.injEq]
  exact ⟨funext (fun k => same (ρ.bound k)), funext (fun k => same (ρ.free k))⟩

private theoremₛ nd_top_class_formula_l {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (i : {i : M.Domain // M.IsOrdinal i}) (ρ : Env (h.cut_model_l Z i) n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (h.include_cut_l Z i) ρ) φ := by
  have injective (k : {i : M.Domain // M.IsOrdinal i}) : Function.Injective (h.include_cut_l Z k) := by
    intro x y same
    apply Subtype.ext
    exact congrArg (fun a : (h.class_model_l Z).Domain => a.val) same
  induction φ generalizing i with
  | falsum => rfl
  | truth => rfl
  | mem a b =>
    exact delta0_image_l (h.include_cut_l Z i) (injective i)
      (nd_top_class_mem_full_l Z h i) (.mem a b) ρ
  | atom r hr ts =>
    exact delta0_image_l (h.include_cut_l Z i) (injective i)
      (nd_top_class_mem_full_l Z h i) (.atom r hr ts) ρ
  | neg ψ ih =>
    simpa only [Formula.satisfies_neg_iff] using not_congr (ih closed i ρ)
  | conj ψ θ ih jh =>
    simpa only [Formula.satisfies_conj_iff] using and_congr (ih closed.1 i ρ) (jh closed.2 i ρ)
  | disj ψ θ ih jh =>
    simpa only [Formula.satisfies_disj_iff] using or_congr (ih closed.1 i ρ) (jh closed.2 i ρ)
  | imp ψ θ ih jh =>
    simpa only [Formula.satisfies_imp_iff] using imp_congr (ih closed.1 i ρ) (jh closed.2 i ρ)
  | iff ψ θ ih jh =>
    simpa only [Formula.satisfies_iff_iff] using iff_congr (ih closed.1 i ρ) (jh closed.2 i ρ)
  | existsE ψ ih =>
    simp only [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨h.include_cut_l Z i a, ?_⟩
      simpa only [image_env_push_l] using (ih closed i (ρ.push a)).mp ha
    · rintro ⟨x, hx⟩
      obtain_dep ⟨k, e, a, elem, ax, commutes⟩ := nd_top_class_common_point_l Z h i x
      let η : Env (h.cut_model_l Z k) _ := image_env_l e ρ
      have agree : image_env_l (h.include_cut_l Z k) η = image_env_l (h.include_cut_l Z i) ρ :=
        nd_top_class_env_l Z h e commutes ρ
      have hx' : Formula.satisfies (image_env_l (h.include_cut_l Z k) (η.push a)) ψ := by
        rwa [image_env_push_l, agree, ax]
      have trueThere : Formula.satisfies η (.existsE ψ) := by
        simpa only [Formula.satisfies_exists_iff] using
          (show ∃ z, Formula.satisfies (η.push z) ψ from ⟨a, (ih closed k (η.push a)).mpr hx'⟩)
      simpa only [Formula.satisfies_exists_iff] using (elem (.existsE ψ) closed ρ).mpr trueThere
  | forallE ψ ih =>
    simp only [Formula.satisfies_forall_iff]
    constructor
    · intro valid x
      obtain_dep ⟨k, e, a, elem, ax, commutes⟩ := nd_top_class_common_point_l Z h i x
      let η : Env (h.cut_model_l Z k) _ := image_env_l e ρ
      have agree : image_env_l (h.include_cut_l Z k) η = image_env_l (h.include_cut_l Z i) ρ :=
        nd_top_class_env_l Z h e commutes ρ
      have trueHere : Formula.satisfies ρ (.forallE ψ) := by
        simpa only [Formula.satisfies_forall_iff] using valid
      have all : ∀ z, Formula.satisfies (η.push z) ψ := by
        simpa only [Formula.satisfies_forall_iff] using (elem (.forallE ψ) closed ρ).mp trueHere
      have ha := (ih closed k (η.push a)).mp (all a)
      rwa [image_env_push_l, agree, ax] at ha
    · intro all a
      apply (ih closed i (ρ.push a)).mpr
      simpa only [image_env_push_l] using all (h.include_cut_l Z i a)

/-- Every actual cut is elementary in the same transitive class union. -/
theoremₛ Nd_top_prefix_family_d.include_elementary_l (i : {i : M.Domain // M.IsOrdinal i}) :
    Pe_d (M := h.cut_model_l Z i) (N := h.class_model_l Z) (h.include_cut_l Z i) := by
  intro n φ closed ρ
  exact nd_top_class_formula_l Z h φ closed i ρ

/-- A class answer uses a stage that actually contains the given test. -/
def Nd_top_prefix_family_d.class_accepts (x : M.Domain) : Prop :=
  ∃ i : {i : M.Domain // M.IsOrdinal i}, M.mem x (h.cut Z i) ∧ (h.stage i).accepts Z x

/-- Every cut containing the test reads the same answer from its original move. -/
theoremₛ Nd_top_prefix_family_d.class_accepts_l (i : {i : M.Domain // M.IsOrdinal i}) {x : M.Domain} (hx : M.mem x (h.cut Z i)) :
    (h.stage i).accepts Z x ↔ h.class_accepts Z x := by
  refine ⟨fun marked => ⟨i, hx, marked⟩, ?_⟩
  rintro ⟨j, hj, marked⟩
  obtain ⟨k, ik, jk⟩ := nd_top_class_common_l Z i j
  obtain_dep ⟨_, _, _, _, _, _, _, left, _⟩ := h.edge_cut_l Z i k ik
  obtain_dep ⟨_, _, _, _, _, _, _, right, _⟩ := h.edge_cut_l Z j k jk
  exact (left x hx).mpr ((right x hj).mp marked)

/-- The two embeddings into the class union commute on the original transition
graph, restricted to the source critical cut. -/
theoremₛ Nd_top_prefix_family_d.class_edge_l (i j : {i : M.Domain // M.IsOrdinal i})
    (ij : i.val = j.val ∨ M.mem i.val j.val) :
    ∃ f, h.edge i.val j.val f ∧ Rd_entry_d (h.stage i).critical (h.stage j).critical f ∧
      (M.mem i.val j.val → M.mem (h.stage i).critical (h.stage j).critical) ∧
      Pe_d (M := h.cut_model_l Z i) (N := h.class_model_l Z) (h.include_cut_l Z i) ∧
      Pe_d (M := h.cut_model_l Z j) (N := h.class_model_l Z) (h.include_cut_l Z j) ∧
      ∀ (x : (h.cut_model_l Z i).Domain) (y : (h.cut_model_l Z j).Domain),
        Rd_entry_d x.val y.val f ↔ h.include_cut_l Z i x = h.include_cut_l Z j y := by
  obtain_dep ⟨f, hf, critical, rise, _, _, graph, _, _⟩ := h.edge_cut_l Z i j ij
  refine ⟨f, hf, critical, rise, h.include_elementary_l Z i, h.include_elementary_l Z j, ?_⟩
  intro x y
  exact (graph x.val y.val x.property).trans
    ⟨fun eq => Subtype.ext eq, fun eq => congrArg (fun a : (h.class_model_l Z).Domain => a.val) eq⟩

private theoremₛ nd_top_class_prefix_finite_l {α V} (lim : M.IsLimitOrdinal α)
    (cover : ∀ x, M.mem x V → ∃ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val α ∧ M.mem x (h.cut Z i))
    {n : Nat} (values : Fin n → {x : M.Domain // M.mem x V}) :
    ∃ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val α ∧ ∀ k, M.mem (values k).val (h.cut Z i) := by
  induction n with
  | zero =>
    obtain_dep ⟨a, ha⟩ := lim.2.1
    exact ⟨⟨a, lim.1.mem ha⟩, ha, fun k => k.elim0⟩
  | succ n ih =>
    obtain ⟨i, hi, tail⟩ := ih (fun k => values k.succ)
    obtain ⟨j, hj, head⟩ := cover (values 0).val (values 0).property
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) i.property j.property with same | before | after
    · have eq : i = j := Subtype.ext same
      subst i
      exact ⟨j, hj, Fin.cases head tail⟩
    · obtain_dep ⟨_, _, _, _, sub, _, _, _, _⟩ := h.edge_cut_l Z i j (Or.inr before)
      exact ⟨j, hj, Fin.cases head (fun k => sub (values k.succ).val (tail k))⟩
    · obtain_dep ⟨_, _, _, _, sub, _, _, _, _⟩ := h.edge_cut_l Z j i (Or.inr after)
      exact ⟨i, hi, Fin.cases (sub (values 0).val head) tail⟩

/-- The critical cut of a bounded limit cone includes elementarily in the same
class as the original stages. The cone's original legs read through this
inclusion, and the limit predicate agrees with the class on the entire cut. -/
theoremₛ Nd_top_prefix_family_d.class_prefix_l
    {α T Q G E C d N W P} (lim : M.IsLimitOrdinal α)
    (old : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (stages : ∀ i : {i : M.Domain // M.IsOrdinal i}, M.mem i.val α → Rd_entry_d i.val (h.stage i).code Q ∧
      Rd_entry_d i.val (h.stage i).critical C ∧ Rd_entry_d i.val (h.stage i).move E) :
    ∃ (ν V A e H : M.Domain) (nv : Nonempty {x : M.Domain // M.mem x V})
      (enter : (rt_model_l V nv).Domain → (h.class_model_l Z).Domain),
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α ν ∧ Nd_rank_cut_d N ν V ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) e N A H ∧
      Pe_d (M := rt_model_l V nv) (N := h.class_model_l Z) enter ∧
      (∀ x, (enter x).val = x.val ∧ (M.mem x.val A ↔ h.class_accepts Z x.val)) ∧
      ∀ (i : {i : M.Domain // M.IsOrdinal i}), M.mem i.val α → ∀ f, Rd_entry_d i.val f P →
        Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) (h.stage i).carrier f (h.stage i).critical ν ∧ Rd_entry_d (h.cut Z i) V f ∧
        ∀ (x : (h.cut_model_l Z i).Domain) (y : (rt_model_l V nv).Domain),
          Rd_entry_d x.val y.val f ↔ h.include_cut_l Z i x = enter y := by
  obtain_dep ⟨ν, V, A, e, H, cofinal, cut, active, cover, legs⟩ := h.prefix_cut_l Z lim old cone mn tn stages
  obtain_dep ⟨a, ha⟩ := lim.2.1
  let first : {i : M.Domain // M.IsOrdinal i} := ⟨a, lim.1.mem ha⟩
  obtain ⟨a₀⟩ := h.cut_nonempty_l Z first
  let nv : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨a₀.val, (cover a₀.val).mpr ⟨first, ha, a₀.property⟩⟩⟩
  let enter : (rt_model_l V nv).Domain → (h.class_model_l Z).Domain := fun x =>
    ⟨x.val, ((cover x.val).mp x.property).imp (fun _ hx => hx.2)⟩
  refine ⟨ν, V, A, e, H, nv, enter, cofinal, cut, active, ?_, ?_, ?_⟩
  · intro n φ closed η
    obtain ⟨i, hi, params⟩ := nd_top_class_prefix_finite_l Z h lim (fun x hx => (cover x).mp hx) η.bound
    obtain_dep ⟨f, hf⟩ := (cone.domain i.val).mp hi
    obtain_dep ⟨_, _, sub, _, _, elementary⟩ := legs i hi f hf
    obtain ⟨b⟩ := h.cut_nonempty_l Z i
    let go : (h.cut_model_l Z i).Domain → (rt_model_l V nv).Domain :=
      fun x => ⟨x.val, sub x.val x.property⟩
    let ρ : Env (h.cut_model_l Z i) n := ⟨fun k => ⟨(η.bound k).val, params k⟩, fun _ => b⟩
    have there : (image_env_l go ρ).bound = η.bound := funext (fun _ => Subtype.ext rfl)
    have inClass : (image_env_l (h.include_cut_l Z i) ρ).bound = (image_env_l enter η).bound :=
      funext (fun _ => Subtype.ext rfl)
    have boundTruth := Formula.closed_env_l φ closed (ρ := image_env_l go ρ) (η := η) there
    have classTruth := Formula.closed_env_l φ closed
      (ρ := image_env_l (h.include_cut_l Z i) ρ) (η := image_env_l enter η) inClass
    exact boundTruth.symm.trans
      ((elementary nv φ closed ρ).symm.trans ((h.include_elementary_l Z i φ closed ρ).trans classTruth))
  · intro x
    obtain ⟨i, hi, hx⟩ := (cover x.val).mp x.property
    obtain_dep ⟨f, hf⟩ := (cone.domain i.val).mp hi
    obtain_dep ⟨_, _, _, _, tests, _⟩ := legs i hi f hf
    exact ⟨rfl, (tests x.val hx).symm.trans (h.class_accepts_l Z i hx)⟩
  · intro i hi f hf
    obtain_dep ⟨crit, uv, _, graph, _, _⟩ := legs i hi f hf
    refine ⟨crit, uv, ?_⟩
    intro x y
    exact (graph x.val y.val x.property).trans
      ⟨fun eq => Subtype.ext eq, fun eq => congrArg (fun a : (h.class_model_l Z).Domain => a.val) eq⟩

end YesMetaZFC.SetTheory.LargeCardinal
