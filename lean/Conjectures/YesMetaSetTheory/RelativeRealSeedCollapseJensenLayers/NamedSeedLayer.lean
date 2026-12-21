import YesMetaZFC.Model.SetTheory.EM.CollapseRelativeLayer
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallModel
import YesMetaZFC.SetTheory.TransitiveClosureImage

/-! # 命名种子与相对 Jensen 层的坍塌图 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Relative
universe u
variable {M : Structure.{u}}

/-- 实际取值域包含传递种子的每个成员时，坍塌图也固定种子集合本身。
    种子集合的原像由参数原像的内部传递闭包给出。 -/
theoremₛ er_named_seed_l (z : M.Models ZF) {B S C X k : M.Domain}
    (tc : Tc_d B S) (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zC : (rt_model_l C nc).Models ZF) (zX : (rt_model_l X nx).Models ZF)
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed →
      ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
        (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (cover : ∀ x, M.mem x S → ∃ a, Rd_entry_d a x k) :
    Rd_entry_d S S k ∧ ∀ x, M.mem x S → Rd_entry_d x x k := by
  let kp := ZF.modelsKP z
  let U := rt_model_l C nc
  let N := rt_model_l X nx
  obtain ⟨b, hb⟩ := cover B tc.2.1
  let b₀ : U.Domain := ⟨b, kf.1.input_mem_of_pairMember hb⟩
  let b₁ : N.Domain := ⟨B, kf.1.output_mem_of_pairMember hb⟩
  obtain ⟨s, hs⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP zC)) zC b₀
  obtain_dep ⟨t, ht, st⟩ := kf.1.2.2 s.val s.property
  let t₁ : N.Domain := ⟨t, ht⟩
  let ρ : Env U 2 := ⟨Fin.cases b₀ (fun _ => s), fun _ => b₀⟩
  let τ : Env N 2 := ⟨Fin.cases b₁ (fun _ => t₁), fun _ => b₁⟩
  let φ : Formula 1 2 := tc_m (.bound 0) (.bound 1)
  have target : Tc_d b₁ t₁ := (tc_sat_l τ (.bound 0) (.bound 1)).mp
    ((elem φ (tc_m_freeClosed _ _ rfl rfl) ρ τ (Fin.cases hb (fun _ => st))).mp
      ((tc_sat_l ρ (.bound 0) (.bound 1)).mpr hs))
  have outer : Tc_d (M := M) B t :=
    Tc_d.image_l (ZF.models_kpi_l zX) (ZF.models_kpi_l z) Subtype.val
      (fun _ _ eq => Subtype.ext eq) (rt_model_full_l trX nx) target
  have eq := tc_unique_l z.1 outer tc
  have seed : ∃ a, Rd_entry_d a S k := ⟨s.val, eq ▸ st⟩
  obtainₛ T, insert := ⟪S ∪ {S}⟫
  have trT : M.TransitiveSet T := by
    intro x hx y hy
    refine (insert y).mpr (Or.inl ?_)
    rcases (insert x).mp hx with hx | rfl
    · exact tc.1 x hx y hy
    · exact hy
  have fixed := (mem_embedding_fixed_l z trC kf km trT (fun x hx =>
    ((insert x).mp hx).elim (cover x) (fun ex => ex.symm ▸ seed))).2
  exact ⟨fixed S ((insert S).mpr (Or.inr rfl)),
    fun x hx => fixed x ((insert x).mpr (Or.inl hx))⟩

private theorem er_layer_value_transport_l {C X k : M.Domain}
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed →
      ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
        (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (s a P : (rt_model_l C nc).Domain) (t b Q : (rt_model_l X nx).Domain)
    (st : Rd_entry_d s.val t.val k) (ab : Rd_entry_d a.val b.val k)
    (PQ : Rd_entry_d P.val Q.val k)
    (layer : Ja_value_d (M := rt_model_l C nc) s a P) :
    Ja_value_d (M := rt_model_l X nx) t b Q := by
  let ρ : Env (rt_model_l C nc) 3 := ⟨Fin.cases s (Fin.cases a fun _ => P), fun _ => s⟩
  let τ : Env (rt_model_l X nx) 3 := ⟨Fin.cases t (Fin.cases b fun _ => Q), fun _ => t⟩
  let φ : Formula 1 3 := ja_value_m (.bound 0) (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := ja_value_m_freeClosed _ _ _ rfl rfl rfl
  have graph : ∀ i : Fin 3, Rd_entry_d (ρ.bound i).val (τ.bound i).val k :=
    Fin.cases st (Fin.cases ab fun _ => PQ)
  have source : Formula.satisfies ρ φ :=
    (ja_value_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).mpr layer
  have target : Formula.satisfies τ φ := (elem φ closed ρ τ graph).mp source
  exact (ja_value_sat_l τ (.bound 0) (.bound 1) (.bound 2)).mp target

private theorem er_layer_value_ambient_l {D : M.Domain} (tr : M.TransitiveSet D)
    (nd : Nonempty {x // M.mem x D}) {s a P : (rt_model_l D nd).Domain}
    (layer : Ja_value_d (M := rt_model_l D nd) s a P) :
    Ja_value_d (M := M) s.val a.val P.val := by
  let e : (rt_model_l D nd).Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  exact ja_value_image_l (M := rt_model_l D nd) (N := M) e inj (rt_model_full_l tr nd) layer

/-- 固定传递种子的坍塌图把每对相关层号上的实际 Jensen 层连在同一张图上。 -/
private theorem er_layer_graph_l (z : M.Models ZF) {S C X k a b : M.Domain}
    (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zC : (rt_model_l C nc).Models ZF)
    (kf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed →
      ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
        (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (fix : Rd_entry_d S S k) (ab : Rd_entry_d a b k) :
    ∃ P Q, Ja_value_d S a P ∧ Ja_value_d S b Q ∧ Rd_entry_d P Q k := by
  let U := rt_model_l C nc
  let N := rt_model_l X nx
  let s : U.Domain := ⟨S, kf.input_mem_of_pairMember fix⟩
  let t : N.Domain := ⟨S, kf.output_mem_of_pairMember fix⟩
  let α : U.Domain := ⟨a, kf.input_mem_of_pairMember ab⟩
  let β : N.Domain := ⟨b, kf.output_mem_of_pairMember ab⟩
  obtain ⟨W, w⟩ := ja_value_exists_l (M := U) s (ZF.models_kpi_l zC) α
  obtain_dep ⟨V, hV, WV⟩ := kf.2.2 W.val W.property
  let v : N.Domain := ⟨V, hV⟩
  have vv : Ja_value_d (M := N) t β v :=
    er_layer_value_transport_l (C := C) (X := X) (k := k) (nc := nc) (nx := nx)
      elem s α W t β v fix ab WV w
  have wp : Ja_value_d (M := M) S a W.val :=
    er_layer_value_ambient_l trC nc (s := s) (a := α) (P := W) w
  have vq : Ja_value_d (M := M) S b V :=
    er_layer_value_ambient_l trX nx (s := t) (a := β) (P := v) vv
  exact ⟨W.val, V, wp, vq, WV⟩

/-- 目标为自身高度处的相对层时，源也在自身高度处实现该构造，
    且同一张坍塌图搬运所有相关层号上的层。 -/
theoremₛ er_relative_levels_l (z : M.Models ZF) {S C X k β : M.Domain}
    (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zC : (rt_model_l C nc).Models ZF) (zX : (rt_model_l X nx).Models ZF)
    (kf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed →
      ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
        (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (fix : Rd_entry_d S S k) (oβ : M.IsOrdinal β)
    (cut : ∀ x, M.mem x β ↔ M.mem x X ∧ M.IsOrdinal x)
    (level : Ja_value_d S β X) :
    ∃ α, M.IsOrdinal α ∧ (∀ x, M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x) ∧
      Ja_value_d S α C ∧ ∀ a b, M.IsOrdinal a → Rd_entry_d a b k →
        M.IsOrdinal b ∧ ∃ P Q, Ja_value_d S a P ∧ Ja_value_d S b Q ∧ Rd_entry_d P Q k := by
  let s : (rt_model_l X nx).Domain := ⟨S, kf.output_mem_of_pairMember fix⟩
  have relation := (ja_level_class_l z trX nx zX s oβ cut level).2
  obtain_dep ⟨α, oa, read, lev⟩ := er_relative_cut_l z trC zC zX kf elem fix
    (fun x => (relation x).mp x.property)
  exact ⟨α, oa, read, lev, fun _ _ ord ab =>
    ⟨(er_ordinal_l z trC trX kf elem ab).mp ord,
      er_layer_graph_l z trC trX zC kf elem fix ab⟩⟩

/-- 从同一个项商坍塌的实际值域读出命名参数的固定与两侧相对层的一致性。 -/
theoremₛ er_named_relative_layer_l (z : M.Models ZF) {B S C X k f β : M.Domain}
    (tc : Tc_d B S) (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zC : (rt_model_l C nc).Models ZF) (zX : (rt_model_l X nx).Models ZF)
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed →
      ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
        (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (range : ∀ x, (∃ a, Rd_entry_d a x k) ↔ ∃ i, Rd_entry_d i x f)
    (named : ∀ x, M.mem x S → ∃ i, Rd_entry_d i x f)
    (oβ : M.IsOrdinal β) (cut : ∀ x, M.mem x β ↔ M.mem x X ∧ M.IsOrdinal x)
    (layer : Ja_value_d S β X) :
    Rd_entry_d S S k ∧ (∀ x, M.mem x S → Rd_entry_d x x k) ∧
      ∃ α, M.IsOrdinal α ∧ (∀ x, M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x) ∧
        Ja_value_d S α C ∧ ∀ a b, M.IsOrdinal a → Rd_entry_d a b k →
          M.IsOrdinal b ∧ ∃ P Q, Ja_value_d S a P ∧ Ja_value_d S b Q ∧ Rd_entry_d P Q k := by
  have fixed := er_named_seed_l z tc trC trX zC zX kf km elem
    (fun x hx => (range x).mpr (named x hx))
  exact ⟨fixed.1, fixed.2, er_relative_levels_l z trC trX zC zX kf.1 elem fixed.1 oβ cut layer⟩

end YesMetaZFC.SetTheory.Internal
