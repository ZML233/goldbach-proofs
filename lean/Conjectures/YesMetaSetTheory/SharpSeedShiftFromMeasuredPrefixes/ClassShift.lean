import Conjectures.YesMetaSetTheory.RelativeRealSeedCollapseJensenLayers.NamedSeedLayer
import YesMetaZFC.Model.SetTheory.LevyReflection.Gaifman
import YesMetaZFC.Model.SetTheory.ProjectEmbedding

/-! # 从相容的种子坍塌图得到全类初等移位 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u v
variable {M : Structure.{u}}

/-- 一张实际坍塌图的局部数据。目标在自身的序数截口处实现同种子的相对构造。 -/
structure SharpSeedLayerMap_d (Z : M.Models ZF) (S C X β k : M.Domain) : Prop where
  source_transitive : M.TransitiveSet C
  target_transitive : M.TransitiveSet X
  source_nonempty : Nonempty {x // M.mem x C}
  target_nonempty : Nonempty {x // M.mem x X}
  source_zf : (rt_model_l C source_nonempty).Models ZF
  target_zf : (rt_model_l X target_nonempty).Models ZF
  graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) k C X
  elementary : ∀ {n} (φ : Formula 1 n), φ.FreeClosed →
    ∀ (ρ : Env (rt_model_l C source_nonempty) n) (τ : Env (rt_model_l X target_nonempty) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) →
        (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ)
  seed : Rd_entry_d S S k
  seed_members : ∀ x, M.mem x S → Rd_entry_d x x k
  height : M.IsOrdinal β
  cut : ∀ x, M.mem x β ↔ M.mem x X ∧ M.IsOrdinal x
  level : Ja_value_d S β X

private theorem SharpSeedLayerMap_d.delta_l {Z : M.Models ZF} {S C X β k : M.Domain}
    (d : SharpSeedLayerMap_d Z S C X β k) (ts : M.TransitiveSet S)
    {n} {φ : Formula 1 n} (delta : φ.IsDelta0) (closed : φ.FreeClosed)
    (ρ τ : Env (la_model_l S (ZF.models_kpi_l Z)) n)
    (graph : ∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) :
    Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
  let K := ZF.models_kpi_l Z
  let L := la_model_l S K
  let A := rt_model_l C d.source_nonempty
  let B := rt_model_l X d.target_nonempty
  let ρ₀ : Env A n := ⟨fun i => ⟨(ρ.bound i).val, d.graph.input_mem_of_pairMember (graph i)⟩,
    fun _ => ⟨S, d.graph.input_mem_of_pairMember d.seed⟩⟩
  let τ₀ : Env B n := ⟨fun i => ⟨(τ.bound i).val, d.graph.output_mem_of_pairMember (graph i)⟩,
    fun _ => ⟨S, d.graph.output_mem_of_pairMember d.seed⟩⟩
  have lhs : Formula.satisfies ρ φ ↔ Formula.satisfies ρ₀ φ :=
    (la_model_delta_l S K ts delta ρ).trans
      ((Formula.closed_env_l φ closed
        (ρ := image_env_l (M := L) (N := M) Subtype.val ρ)
        (η := image_env_l (M := A) (N := M) Subtype.val ρ₀) rfl).trans
        (rt_model_delta_l d.source_transitive d.source_nonempty delta ρ₀).symm)
  have rhs : Formula.satisfies τ₀ φ ↔ Formula.satisfies τ φ :=
    (rt_model_delta_l d.target_transitive d.target_nonempty delta τ₀).trans
      ((Formula.closed_env_l φ closed
        (ρ := image_env_l (M := B) (N := M) Subtype.val τ₀)
        (η := image_env_l (M := L) (N := M) Subtype.val τ) rfl).trans
        (la_model_delta_l S K ts delta τ).symm)
  exact lhs.trans ((d.elementary φ closed ρ₀ τ₀ graph).trans rhs)

private theorem SharpSeedLayerMap_d.member_l {Z : M.Models ZF} {S C X β k : M.Domain}
    (d : SharpSeedLayerMap_d Z S C X β k)
    {a b x y : M.Domain} (ax : Rd_entry_d a x k) (by₀ : Rd_entry_d b y k) :
    M.mem a b ↔ M.mem x y := by
  let A := rt_model_l C d.source_nonempty
  let B := rt_model_l X d.target_nonempty
  let a₀ : A.Domain := ⟨a, d.graph.input_mem_of_pairMember ax⟩
  let b₀ : A.Domain := ⟨b, d.graph.input_mem_of_pairMember by₀⟩
  let x₀ : B.Domain := ⟨x, d.graph.output_mem_of_pairMember ax⟩
  let y₀ : B.Domain := ⟨y, d.graph.output_mem_of_pairMember by₀⟩
  let ρ : Env A 2 := ⟨Fin.cases a₀ (fun _ => b₀), fun _ => a₀⟩
  let τ : Env B 2 := ⟨Fin.cases x₀ (fun _ => y₀), fun _ => x₀⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((d.elementary φ ⟨rfl, rfl⟩ ρ τ (Fin.cases ax (fun _ => by₀))).trans
      (Formula.satisfies_mem_iff τ .newest (.bound 1)))

private theoremₛ SharpSeedLayerMap_d.ordinal_no_drop_l
    {Z : M.Models ZF} {S C X β k α a b : M.Domain}
    (d : SharpSeedLayerMap_d Z S C X β k)
    (oα : M.IsOrdinal α) (cut : ∀ x, M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x)
    (oa : M.IsOrdinal a) (ab : Rd_entry_d a b k) :
    ¬ M.mem b a := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  have aα := (cut a).mpr ⟨d.graph.input_mem_of_pairMember ab, oa⟩
  obtainₛ f, spec := ⟪k ↾ α⟫ using I
  have ff := spec.isSetFunctionFromTo d.graph (fun x hx => ((cut x).mp hx).1)
  have inc i j x y (ij : M.mem i j) (ix : Rd_entry_d i x f) (jy : Rd_entry_d j y f) :
      M.mem x y := (d.member_l ((spec.2 i x).mp ix).2 ((spec.2 j y).mp jy).2).mp ij
  exact nm_no_drop_l I Z oα ff inc a b ((spec.2 a b).mpr ⟨aα, ab⟩)

/-- 源截口的序数共尾性使局部图覆盖整个 L(X)。像序数的共尾性通过实际 Jensen
    层的像提升为隶属共尾性。截口上实际图的序数不降性质提供像序数的共尾性。
    在此基础上，Gaifman 定理给出全公式初等性。 -/
theorem sharp_lx_class_shift_l (Z : M.Models ZF) {ω S : M.Domain}
    (hw : M.IsOmega ω) (ts : M.TransitiveSet S)
    {ι : Type v} (C X β g : ι → M.Domain)
    (stage : ∀ i, SharpSeedLayerMap_d Z S (C i) (X i) (β i) (g i))
    (compatible : ∀ i j a b c, Rd_entry_d a b (g i) → Rd_entry_d a c (g j) → b = c)
    (domainCofinal : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (C i))
    (moved : ∃ i a b, M.IsOrdinal a ∧ Rd_entry_d a b (g i) ∧ b ≠ a) :
    let L := la_model_l S (ZF.models_kpi_l Z)
    ∃ j : L.Domain → L.Domain, Pe_d j ∧
      (∀ x y : L.Domain, j x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      (∀ x : L.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  dsimp only
  let K := ZF.models_kpi_l Z
  let L := la_model_l S K
  let r (x y : L.Domain) := ∃ i, Rd_entry_d x.val y.val (g i)
  obtain ⟨i₀, _⟩ := domainCofinal ω (hw.isOrdinal (ZF.modelsKP Z))
  have layers (i : ι) :=
    er_relative_levels_l Z (stage i).source_transitive (stage i).target_transitive
      (stage i).source_zf (stage i).target_zf (stage i).graph (stage i).elementary
      (stage i).seed (stage i).height (stage i).cut (stage i).level
  have cover {n : Nat} (w : Fin n → L.Domain) : ∃ i, ∀ j, M.mem (w j).val (C i) := by
    obtain ⟨a, P, ⟨oa, p⟩, hp⟩ :=
      la_finite_bound_l S K (fun j => (w j).val) (fun j => (w j).property)
    obtain ⟨i, ai⟩ := domainCofinal a oa
    obtain ⟨_, _, cut, layer, _⟩ := layers i
    have pC := ja_mem_l S K ((cut a).mpr ⟨ai, oa⟩) p layer
    exact ⟨i, fun j => (stage i).source_transitive P pC (w j).val (hp j)⟩
  have total (x : L.Domain) : ∃ y, r x y := by
    obtain ⟨i, inside⟩ := cover (fun _ : Fin 1 => x)
    obtain ⟨y, yX, xy⟩ := (stage i).graph.2.2 x.val (inside 0)
    exact ⟨⟨y, β i, X i, ⟨(stage i).height, (stage i).level⟩, yX⟩, i, xy⟩
  have unique {x y z : L.Domain} (xy : r x y) (xz : r x z) : y = z := by
    obtain ⟨i, hi⟩ := xy
    obtain ⟨j, hj⟩ := xz
    exact Subtype.ext (compatible i j x.val y.val z.val hi hj)
  have memberCofinal (y : L.Domain) : ∃ p q, r p q ∧ L.mem y q := by
    obtain ⟨a, Y, ⟨oa, hY⟩, hy⟩ := y.property
    obtain ⟨b, ob, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
    obtain ⟨i, bi⟩ := domainCofinal b ob
    obtain ⟨c, _, bc⟩ := (stage i).graph.2.2 b bi
    obtain ⟨_, oα, cut, _, lower⟩ := layers i
    obtain ⟨oc, P, Q, hp, hq, pq⟩ := lower b c ob bc
    have nodrop := (stage i).ordinal_no_drop_l oα cut ob bc
    have ab : M.mem a b := next.predecessor_mem
    have ac : M.mem a c := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ob oc with eq | bc | cb
      · exact eq ▸ ab
      · exact oc.transitive b bc a ab
      · exact (nodrop cb).elim
    have yq : M.mem y.val Q := ja_mono_l S K (oc.transitive a ac) hY hq y.val hy
    let p : L.Domain := ⟨P, la_layer_l S K ⟨ob, hp⟩⟩
    let q : L.Domain := ⟨Q, la_layer_l S K ⟨oc, hq⟩⟩
    exact ⟨p, q, ⟨i, pq⟩, yq⟩
  have gf : Gf_map_d (M := L) (N := L) r := by
    refine ⟨total, memberCofinal, ?_⟩
    intro n φ delta closed ρ τ par
    obtain ⟨i, inside⟩ := cover ρ.bound
    apply (stage i).delta_l ts delta closed ρ τ
    intro l
    obtain ⟨j, hj⟩ := par l
    obtain ⟨y, _, hy⟩ := (stage i).graph.2.2 (ρ.bound l).val (inside l)
    have eq : y = (τ.bound l).val := compatible i j (ρ.bound l).val y (τ.bound l).val hy hj
    exact eq ▸ hy
  let j (x : L.Domain) : L.Domain := Classical.choose (total x)
  have edge (x : L.Domain) : r x (j x) := Classical.choose_spec (total x)
  have read (x y : L.Domain) : j x = y ↔ r x y :=
    ⟨fun h => h ▸ edge x, fun h => unique (edge x) h⟩
  refine ⟨j, ?_, read, ?_, ?_⟩
  · intro n φ closed ρ
    exact gf.elementary_l (la_model_zf_l S Z ts) (la_omega_l S Z ts hw) φ closed ρ
      (image_env_l j ρ) (fun i => edge (ρ.bound i))
  · intro x hx
    apply (read x x).mpr
    refine ⟨i₀, ?_⟩
    rcases hx with eq | inSeed
    · rw [eq]
      exact (stage i₀).seed
    · exact (stage i₀).seed_members x.val inSeed
  · obtain ⟨i, a, b, oa, ab, notFixed⟩ := moved
    let x : L.Domain := ⟨a, la_ordinal_l S K ts oa⟩
    let y : L.Domain := ⟨b, β i, X i, ⟨(stage i).height, (stage i).level⟩,
      (stage i).graph.output_mem_of_pairMember ab⟩
    have xy : j x = y := (read x y).mpr ⟨i, ab⟩
    exact ⟨x, oa, fun fixed =>
      notFixed (congrArg (fun t : L.Domain => t.val) (xy.symm.trans fixed))⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
