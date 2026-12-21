import YesMetaZFC.Model.SetTheory.LevyReflection.Relativization
import YesMetaZFC.Model.SetTheory.ProjectTarski
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedDelta0ClassTruth

/-! # 由点态固定源层的实际像回拉全类见证 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 若全类中的每个候选见证落在一个初等像中，沿固定源参数的映射回拉见证。 -/
private theorem sharp_named_elementary_of_cover_l {a X : M.Domain} (layer : Ja_member_d a X)
    {nx : Nonempty {x // M.mem x X}}
    (cover : ∀ y : (ja_model_l Z a).Domain,
      ∃ e : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain,
        Pe_d e ∧ (∀ x : (ja_model_l Z a).Domain, M.mem x.val X → e x = x) ∧
        M.mem y.val (e ⟨X, layer⟩).val) :
    Pe_d (sharp_named_layer_class_map_l Z layer (nx := nx)) := by
  let S := rt_model_l X nx
  let L := ja_model_l Z a
  let f : S.Domain → L.Domain := sharp_named_layer_class_map_l Z layer
  let R (x : S.Domain) (y : L.Domain) := x.val = y.val
  let X₀ : L.Domain := ⟨X, layer⟩
  have total (x : S.Domain) : ∃ y, R x y := ⟨f x, rfl⟩
  have mem {x y : S.Domain} {u v : L.Domain} (hx : R x u) (hy : R y v) :
      S.mem x y ↔ L.mem u v := by
    change M.mem x.val y.val ↔ M.mem u.val v.val
    rw [show x.val = u.val from hx, show y.val = v.val from hy]
  have witness {n : Nat} (ψ : UnarySchema n) (ρ : Env S n) (τ : Env L n)
      (param : ∀ i, R (ρ.bound i) (τ.bound i)) (yes : ∃ y, ψ.denote τ y) :
      ∃ x y, R x y ∧ ψ.denote τ y := by
    obtain ⟨y, hy⟩ := yes
    obtain ⟨e, elementary, fixed, inside⟩ := cover y
    let slots : Fin (n + 1) → Fin (n + 2) := Fin.cases 0 (fun i => i.succ.succ)
    let φ : Formula 1 (n + 1) := Formula.existsMem .newest (ψ.code.erase.rename slots)
    have closed : φ.FreeClosed :=
      (Formula.existsMem_freeClosed _ _).mpr
        ⟨rfl, (Definitional.Formula.freeClosed_rename slots _).mpr ψ.code.closed⟩
    have body (σ : Env L n) (B x : L.Domain) :
        Formula.satisfies ((σ.push B).push x) (ψ.code.erase.rename slots) ↔ ψ.denote σ x := by
      have same : (((σ.push B).push x).reindex slots).bound = (σ.push x).bound :=
        funext (Fin.cases rfl (fun _ => rfl))
      exact (Formula.satisfies_rename ((σ.push B).push x) slots ψ.code.erase).trans
        ((Formula.closed_env_l ψ.code.erase ψ.code.closed
          (ρ := ((σ.push B).push x).reindex slots) (η := σ.push x) same).trans
          (ψ.denote_iff σ x).symm)
    have read (σ : Env L n) (B : L.Domain) : Formula.satisfies (σ.push B) φ ↔
        ∃ x, L.mem x B ∧ ψ.denote σ x := by
      simp only [φ, Formula.satisfies_existsMem_iff, Definitional.Term.eval_newest, body]
    have agree : (image_env_l e (τ.push X₀)).bound = (τ.push (e X₀)).bound := by
      apply funext
      refine Fin.cases rfl (fun i => ?_)
      have inX : M.mem (τ.bound i).val X :=
        (show (ρ.bound i).val = (τ.bound i).val from param i) ▸ (ρ.bound i).property
      exact fixed (τ.bound i) inX
    have high := (read τ (e X₀)).mpr ⟨y, inside, hy⟩
    have image : Formula.satisfies (image_env_l e (τ.push X₀)) φ :=
      (Formula.closed_env_l φ closed agree).mpr high
    obtain ⟨v, hv, yes⟩ := (read τ X₀).mp ((elementary φ closed (τ.push X₀)).mpr image)
    exact ⟨⟨v.val, hv⟩, v, rfl, yes⟩
  intro n φ closed ρ
  exact pc_tarski_l R total mem witness φ closed ρ (image_env_l f ρ) (fun _ => rfl)

private theorem sharp_named_class_ordinal_l {a : M.Domain} (x : (ja_model_l Z a).Domain) :
    (ja_model_l Z a).IsOrdinal x ↔ M.IsOrdinal x.val :=
  KP.kp_ord_image_l (M := ja_model_l Z a) (N := M)
    (ZF.modelsKP (ja_model_zf_l Z a)) (ZF.modelsKP Z) Subtype.val
    (fun _ _ eq => Subtype.ext eq) (ja_full_l Z a) (a := x)

private theorem sharp_named_class_image_ordinal_l {a : M.Domain}
    {e : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain}
    (elementary : Pe_d (M := ja_model_l Z a) (N := ja_model_l Z a) e)
    (x : (ja_model_l Z a).Domain) (ordinal : (ja_model_l Z a).IsOrdinal x) :
    M.IsOrdinal (e x).val := by
  let L := ja_model_l Z a
  let k := ZF.modelsKP (ja_model_zf_l Z a)
  let ρ : Env L 1 := ⟨fun _ => x, fun _ => x⟩
  let φ : Formula 1 1 := KP.ord0_m .newest
  have closed : φ.FreeClosed := KP.ord0_m_freeClosed _ rfl
  have source : Formula.satisfies ρ φ := (KP.ord0_sat_l k ρ .newest).mpr ordinal
  have target : L.IsOrdinal (e x) :=
    (KP.ord0_sat_l k (image_env_l e ρ) .newest).mp ((elementary φ closed ρ).mp source)
  exact (sharp_named_class_ordinal_l Z (e x)).mp target

private theorem sharp_named_class_layer_value_l {a : M.Domain}
    (A i X : (ja_model_l Z a).Domain) (level : Ja_value_d (M := M) A.val i.val X.val) :
    Ja_value_d (M := ja_model_l Z a) A i X := by
  let L := ja_model_l Z a
  obtain ⟨Y, found⟩ := ja_value_exists_l (M := L) (ZF.models_kpi_l (ja_model_zf_l Z a)) A i
  have projected : Ja_value_d (M := M) A.val i.val Y.val :=
    Ja_value_d.image_l (M := L) (N := M) Subtype.val
      (fun _ _ eq => Subtype.ext eq) (ja_full_l Z a) found
  have same : Y = X := Subtype.ext (ja_value_unique_l (M := M) (ZF.models_kpi_l Z) projected level)
  exact Eq.mp (congrArg (fun B : L.Domain => Ja_value_d (M := L) A i B) same) found

private theorem sharp_named_class_image_layer_l {a : M.Domain}
    {e : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain}
    (elementary : Pe_d (M := ja_model_l Z a) (N := ja_model_l Z a) e)
    (A i X : (ja_model_l Z a).Domain) (level : Ja_value_d (M := ja_model_l Z a) A i X)
    (fixed : (e A).val = A.val) : Ja_value_d (M := M) A.val (e i).val (e X).val := by
  let L := ja_model_l Z a
  let ρ : Env L 3 := ⟨Fin.cases A (Fin.cases i (fun _ => X)), fun _ => A⟩
  let η : Env L 3 := image_env_l e ρ
  let φ : Formula 1 3 := ja_value_m .newest (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := ja_value_m_freeClosed
    (.newest : Term 3) (.bound 1) (.bound 2) rfl rfl rfl
  have source : Formula.satisfies ρ φ :=
    (ja_value_sat_l (M := L) ρ .newest (.bound 1) (.bound 2)).mpr level
  have target : Ja_value_d (M := L) (e A) (e i) (e X) :=
    (ja_value_sat_l (M := L) η .newest (.bound 1) (.bound 2)).mp
      ((elementary φ closed ρ).mp source)
  have projected : Ja_value_d (M := M) (e A).val (e i).val (e X).val :=
    Ja_value_d.image_l (M := L) (N := M) Subtype.val
      (fun _ _ eq => Subtype.ext eq) (ja_full_l Z a) target
  exact Eq.mp
    (congrArg (fun B : M.Domain => Ja_value_d (M := M) B (e i).val (e X).val) fixed)
    projected

private theorem sharp_named_class_image_height_l {a : M.Domain}
    {e : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain}
    (elementary : Pe_d (M := ja_model_l Z a) (N := ja_model_l Z a) e)
    (δ X : (ja_model_l Z a).Domain) (height : Ra_height_d (M := ja_model_l Z a) δ X) :
    Ra_height_d (M := ja_model_l Z a) (e δ) (e X) := by
  let L := ja_model_l Z a
  let k := ZF.modelsKP (ja_model_zf_l Z a)
  let ρ : Env L 2 := ⟨Fin.cases δ (fun _ => X), fun _ => δ⟩
  let η : Env L 2 := image_env_l e ρ
  let φ : Formula 1 2 := ra_height_m .newest (.bound 1)
  have closed : φ.FreeClosed := ra_height_m_freeClosed (.newest : Term 2) (.bound 1) rfl rfl
  have source : Formula.satisfies ρ φ := (ra_height_sat_l k ρ .newest (.bound 1)).mpr height
  exact (ra_height_sat_l k η .newest (.bound 1)).mp ((elementary φ closed ρ).mp source)

private theorem sharp_named_layer_missing_ordinal_l (Z : M.Models ZF) {ω a γ Y : M.Domain}
    (omega : M.IsOmega ω) (ordinal : M.IsOrdinal γ) (level : Ja_value_d (M := M) a γ Y) :
    ∃ β, M.IsOrdinal β ∧ ¬ M.mem β Y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain ⟨β, product, _⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ordinal
  have oβ : M.IsOrdinal β := ZF.ordinalMultiplication_isOrdinal Z I (omega.isOrdinal k) ordinal product
  have height : Ra_height_d (M := M) β Y := ja_height_l Z omega ordinal product level
  exact ⟨β, oβ, fun inside => KP.mem_irrefl_d k β ((height β).mpr ⟨inside, oβ⟩)⟩

private theorem sharp_named_layer_mem_of_missing_ordinal_l (Z : M.Models ZF)
    {a γ η Y X β y : M.Domain}
    (oγ : M.IsOrdinal γ) (oη : M.IsOrdinal η)
    (yLayer : Ja_value_d (M := M) a γ Y) (xLayer : Ja_value_d (M := M) a η X)
    (outside : ¬ M.mem β Y) (betaIn : M.mem β X) (yIn : M.mem y Y) : M.mem y X := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have before : M.mem γ η := by
    rcases KP.ordinal_trichotomy_l k oγ oη with same | lt | gt
    · have equalIndex : Ja_value_d (M := M) a η Y :=
        Eq.mp (congrArg (fun i : M.Domain => Ja_value_d (M := M) a i Y) same) yLayer
      have equalLayer : Y = X := ja_value_unique_l (M := M) K equalIndex xLayer
      exact (outside (Eq.mp (congrArg (M.mem β) equalLayer.symm) betaIn)).elim
    · exact lt
    · have sub : M.MemberSubset η γ := oγ.transitive η gt
      exact (outside (ja_value_mono_l (M := M) K sub xLayer yLayer β betaIn)).elim
  exact ja_value_mono_l (M := M) K (oη.transitive γ before) yLayer xLayer y yIn

/-- 只需同一源的像高度共尾。由相对层的实际高度，把每个全类候选见证放入一个像。 -/
theoremₛ Sharp_relative_measured_source_m.elementary_of_cofinal_images_l
    {ω κ U a : M.Domain} (source : Sharp_relative_measured_source_m Z ω κ U a)
    {nx : Nonempty {x // M.mem x source.X}}
    (unbounded : ∀ β, M.IsOrdinal β →
      ∃ e : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain,
        Pe_d e ∧ (∀ x : (ja_model_l Z a).Domain, M.mem x.val source.X → e x = x) ∧
        M.mem β (e ⟨κ, ja_member_ordinal_l Z a source.limit.1⟩).val) :
    Pe_d (sharp_named_layer_class_map_l Z (source.in_class_l Z) (nx := nx)) := by
  let L := ja_model_l Z a
  let A : L.Domain := ⟨a, (source.in_class_l Z).transitive_l Z source.name_mem⟩
  let α : L.Domain := ⟨source.α, ja_member_ordinal_l Z a source.index_ordinal⟩
  let X : L.Domain := ⟨source.X, source.in_class_l Z⟩
  let crit : L.Domain := ⟨κ, ja_member_ordinal_l Z a source.limit.1⟩
  have ordinal : L.IsOrdinal α := (sharp_named_class_ordinal_l Z α).mpr source.index_ordinal
  have level : Ja_value_d (M := L) A α X := sharp_named_class_layer_value_l Z A α X source.layer
  have height : Ra_height_d (M := L) crit X := by
    intro x
    change M.mem x.val κ ↔ M.mem x.val source.X ∧ L.IsOrdinal x
    exact (source.height x.val).trans (and_congr_right fun _ =>
      (sharp_named_class_ordinal_l Z x).symm)
  intro n φ closed ρ
  refine sharp_named_elementary_of_cover_l Z (source.in_class_l Z) (nx := nx) ?_
    φ closed ρ
  intro y
  obtain ⟨γ, Y, oγ, yLayer, yIn⟩ := y.property
  obtain ⟨β, oβ, outside⟩ := sharp_named_layer_missing_ordinal_l Z source.omega oγ yLayer
  obtain ⟨e, elementary, fixed, moved⟩ := unbounded β oβ
  have index : M.IsOrdinal (e α).val := sharp_named_class_image_ordinal_l Z elementary α ordinal
  have named : (e A).val = a := congrArg (fun x : L.Domain => x.val) (fixed A source.name_mem)
  have targetLayer : Ja_value_d (M := M) a (e α).val (e X).val :=
    sharp_named_class_image_layer_l Z elementary A α X level named
  have targetHeight : Ra_height_d (M := L) (e crit) (e X) :=
    sharp_named_class_image_height_l Z elementary crit X height
  let β₀ : L.Domain := ⟨β, ja_member_ordinal_l Z a oβ⟩
  have betaIn : M.mem β (e X).val := ((targetHeight β₀).mp moved).1
  exact ⟨e, elementary, fixed,
    sharp_named_layer_mem_of_missing_ordinal_l Z oγ index yLayer targetLayer outside betaIn yIn⟩

/-- 全类初等包含保持任意命名公式的实参和名称。 -/
theoremₛ sharp_named_elementary_layer_class_l {a X : M.Domain}
    (layer : Ja_member_d a X) (tr : M.TransitiveSet X)
    {nx : Nonempty {x // M.mem x X}} (name_mem : M.mem a X)
    (elementary : Pe_d (sharp_named_layer_class_map_l Z layer (nx := nx)))
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) (ρ : Env (rt_model_l X nx) n) :
    lp_expanded_satisfies_l (fun x : (rt_model_l X nx).Domain => M.mem x.val a) ρ p ↔
    lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val a)
      (image_env_l (sharp_named_layer_class_map_l Z layer) ρ) p := by
  let S := rt_model_l X nx
  let L := ja_model_l Z a
  let f : S.Domain → L.Domain := sharp_named_layer_class_map_l Z layer
  let name : S.Domain := ⟨a, name_mem⟩
  let t : Term (n + 1) := .newest
  let v (i : Fin n) : Term (n + 1) := .bound i.succ
  let φ := sharp_named_formula_m p t v
  have cφ := sharp_named_formula_closed_l p closed t v rfl (fun _ => rfl)
  have below := sharp_named_formula_sat_l
    (rt_model_ext_l Z.1 tr nx)
    p closed name t v (ρ.push name) ρ rfl (fun _ => rfl)
  have above := sharp_named_formula_sat_l (ja_model_zf_l Z a).1 p closed (f name) t v
    (image_env_l f (ρ.push name)) (image_env_l f ρ) rfl (fun _ => rfl)
  exact below.symm.trans ((elementary φ cφ (ρ.push name)).trans above)

/-- 全类初等映射将原集合层的见证闭性传递给其实际像。 -/
theoremₛ sharp_named_elementary_target_l {a X Y : M.Domain}
    (sourceMember : Ja_member_d a X) (targetMember : Ja_member_d a Y)
    (targetTransitive : M.TransitiveSet Y) (nameMem : M.mem a X)
    {nx : Nonempty {x // M.mem x X}} {ny : Nonempty {x // M.mem x Y}}
    (e : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain) (elementary : Pe_d e)
    (image : (e ⟨X, sourceMember⟩).val = Y)
    (sourceElementary : Pe_d (sharp_named_layer_class_map_l Z sourceMember (nx := nx))) :
    Pe_d (sharp_named_layer_class_map_l Z targetMember (nx := ny)) := by
  let S := rt_model_l X nx
  let T := rt_model_l Y ny
  let L := ja_model_l Z a
  let f : S.Domain → L.Domain := sharp_named_layer_class_map_l Z sourceMember
  let g : T.Domain → L.Domain := sharp_named_layer_class_map_l Z targetMember
  let X₀ : L.Domain := ⟨X, sourceMember⟩
  let Y₀ : L.Domain := ⟨Y, targetMember⟩
  have moved : e X₀ = Y₀ := Subtype.ext image
  have inSource {n : Nat} (ψ : UnarySchema n) : Lr_bound_d (M := L) ψ X₀ X₀ := by
    intro τ inX yes
    obtain ⟨y, hy⟩ := yes
    let ρ : Env S n := ⟨fun i => ⟨(τ.bound i).val, inX i⟩, fun _ => ⟨a, nameMem⟩⟩
    let φ : Formula 1 n := .existsE ψ.code.erase
    have closed : φ.FreeClosed := ψ.code.closed
    have align : (image_env_l f ρ).bound = τ.bound := funext fun _ => Subtype.ext rfl
    have fullTruth : Formula.satisfies τ φ :=
      (Formula.satisfies_exists_iff τ ψ.code.erase).mpr ⟨y, (ψ.denote_iff τ y).mp hy⟩
    have localTruth : Formula.satisfies ρ φ := (sourceElementary φ closed ρ).mpr
      ((Formula.closed_env_l φ closed align).mpr fullTruth)
    obtain ⟨x, hx⟩ := (Formula.satisfies_exists_iff ρ ψ.code.erase).mp localTruth
    have compatible : (image_env_l f (ρ.push x)).bound = (τ.push (f x)).bound :=
      funext (Fin.cases rfl (fun i => congrFun align i))
    have read := (Formula.closed_env_l ψ.code.erase ψ.code.closed compatible).mp
      ((sourceElementary ψ.code.erase ψ.code.closed (ρ.push x)).mp hx)
    exact ⟨f x, x.property, (ψ.denote_iff τ (f x)).mpr read⟩
  intro n φ closed ρ
  let queries := lr_queries_l φ closed
  let test : Formula 1 1 := lr_step_m queries .newest .newest
  let σ : Env L 1 := ⟨fun _ => X₀, fun _ => X₀⟩
  have low : Lr_step_d (M := L) queries X₀ X₀ := fun q _ => inSource q.2
  have tested := (lr_step_sat_l queries σ .newest .newest).mpr low
  have shifted := (elementary test (lr_step_closed_l queries _ _ rfl rfl) σ).mp tested
  have targetClosed : Lr_step_d (M := L) queries Y₀ Y₀ := by
    have step : Lr_step_d (M := L) queries (e X₀) (e X₀) :=
      (lr_step_sat_l queries (image_env_l e σ) .newest .newest).mp shifted
    simpa only [moved] using step
  let τ := image_env_l g ρ
  let η := τ.push Y₀
  let cap : Term (n + 1) := .newest
  let tags (i : Fin n) : Term (n + 1) := .bound i.succ
  let relativized : Formula 1 (n + 1) := lr_rel_m φ cap tags
  let ambient : Env M (n + 1) := image_env_l (M := L) (N := M) Subtype.val η
  have readClass : Formula.satisfies τ φ ↔ Formula.satisfies η relativized :=
    lr_reflect_core_l φ closed targetClosed τ η cap tags rfl (fun _ => rfl)
      (fun i => (ρ.bound i).property)
  have outward : Formula.satisfies η relativized ↔ Formula.satisfies ambient relativized :=
    delta0_image_l (M := L) (N := M) Subtype.val (fun _ _ same => Subtype.ext same)
      (ja_full_l Z a) (φ := relativized) (lr_rel_delta_l φ cap tags) η
  have readLocal : Formula.satisfies ambient relativized ↔ Formula.satisfies ρ φ :=
    sc_relative_sat_l targetTransitive
      ny φ closed ρ ambient cap tags rfl (fun _ => rfl)
  exact readLocal.symm.trans (outward.symm.trans readClass.symm)

namespace Sharp_relative_measured_window_m

variable {Z} {ω κ U a : M.Domain} {source : Sharp_relative_measured_source_m Z ω κ U a}
  (window : Sharp_relative_measured_window_m Z source)

/-- 把原层的见证闭性写成全类公式。沿同一正规移位传递它，覆盖目标层的全部实参。 -/
theoremₛ target_elementary_of_source_l
    {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}}
    (sourceElementary : Pe_d (sharp_named_layer_class_map_l Z (source.in_class_l Z) (nx := nx))) :
    Pe_d (sharp_named_layer_class_map_l Z window.target_in_class_l (nx := ny)) :=
  sharp_named_elementary_target_l Z (source.in_class_l Z) window.target_in_class_l
    (ja_value_trans_l (ZF.models_kpi_l Z) window.layer) source.name_mem
    (nx := nx) (ny := ny) window.shift window.elementary
    (window.action ⟨source.X, source.in_class_l Z⟩) sourceElementary

end Sharp_relative_measured_window_m

end YesMetaZFC.SetTheory.InnerModel
