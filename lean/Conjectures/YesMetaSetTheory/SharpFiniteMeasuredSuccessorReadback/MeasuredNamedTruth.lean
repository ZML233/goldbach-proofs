import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.FiniteRelativeMeasuredEmbedding
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.MeasuredNamedWindow
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.NamedWindowBit

/-! # 原测度实数码在实际目标层与全类移位下的读回 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在全类中读取一个原层时，命名参数与层分别占最后压入的两个槽。 -/
noncomputable def sharp_named_layer_query_m {n : Nat} (p : LpExpandedFormula n) :
    Formula 1 (n + 2) :=
  lr_rel_m (sharp_named_formula_m p .newest (fun i => .bound i.succ))
    .newest (fun i => .bound i.succ)

theorem sharp_named_layer_query_closed_l {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    (sharp_named_layer_query_m p).FreeClosed :=
  lr_rel_closed_l _ (sharp_named_formula_closed_l p closed _ _ rfl (fun _ => rfl))
    _ _ rfl (fun _ => rfl)

include Z in
private theorem sharp_ja_value_in_class_l {a α X : M.Domain} (ord : M.IsOrdinal α)
    (level : Ja_value_d a α X) : Ja_member_d a X := by
  obtain ⟨β, oβ, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ord
  obtain ⟨Y, hY⟩ := ja_value_exists_l (ZF.models_kpi_l Z) a β
  exact ⟨β, Y, oβ, hY, ja_value_mem_l (ZF.models_kpi_l Z) next.predecessor_mem level hY⟩

theoremₛ Sharp_relative_measured_source_m.in_class_l {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m Z ω κ U a) : Ja_member_d a source.X :=
  sharp_ja_value_in_class_l Z source.index_ordinal source.layer

private def sharp_named_layer_inclusion_l {a X : M.Domain} (layer : Ja_member_d a X)
    {nx : Nonempty {x // M.mem x X}} (x : (rt_model_l X nx).Domain) : (ja_model_l Z a).Domain :=
  ⟨x.val, layer.transitive_l Z x.property⟩

noncomputable def sharp_named_layer_env_l {a X : M.Domain} (layer : Ja_member_d a X)
    {nx : Nonempty {x // M.mem x X}} (ha : M.mem a X) {n : Nat}
    (ρ : Env (rt_model_l X nx) n) : Env (ja_model_l Z a) (n + 2) :=
  let inclusion := sharp_named_layer_inclusion_l Z layer (nx := nx)
  ((image_env_l inclusion ρ).push (inclusion ⟨a, ha⟩)).push ⟨X, layer⟩

/-- 在整个命名并类上相对于实际层解释原公式，量词恰好读取实际层元素。 -/
theoremₛ sharp_named_layer_query_sat_l {a X : M.Domain} (layer : Ja_member_d a X)
    (tr : M.TransitiveSet X) {nx : Nonempty {x // M.mem x X}} (ha : M.mem a X)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) (ρ : Env (rt_model_l X nx) n) :
    Formula.satisfies (sharp_named_layer_env_l Z layer ha ρ) (sharp_named_layer_query_m p) ↔
      lp_expanded_satisfies_l (fun x : (rt_model_l X nx).Domain => M.mem x.val a) ρ p := by
  let N := rt_model_l X nx
  let L := ja_model_l Z a
  let name : N.Domain := ⟨a, ha⟩
  let inclusion : N.Domain → L.Domain := sharp_named_layer_inclusion_l Z layer (nx := nx)
  let η := sharp_named_layer_env_l Z layer (nx := nx) ha ρ
  let e : L.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  let φ : Formula 1 (n + 1) := sharp_named_formula_m p .newest (fun i => .bound i.succ)
  have cφ : φ.FreeClosed := sharp_named_formula_closed_l p closed _ _ rfl (fun _ => rfl)
  have bounded : (sharp_named_layer_query_m p).IsDelta0 := lr_rel_delta_l φ _ _
  have outward := delta0_image_l e inj (ja_full_l Z a) bounded η
  have slots (i : Fin (n + 1)) :
      (.bound i.succ : Term (n + 2)).eval (image_env_l e η) = ((ρ.push name).bound i).val := by
    change e (((image_env_l inclusion ρ).push (inclusion name)).bound i) = ((ρ.push name).bound i).val
    exact congrArg (fun σ : Env L (n + 1) => e (σ.bound i))
      (image_env_push_l (M := N) (N := L) inclusion ρ name).symm
  have relative := sc_relative_sat_l tr nx φ cφ (ρ.push name) (image_env_l e η)
    .newest (fun i => .bound i.succ) rfl slots
  have named := sharp_named_formula_sat_l (rt_model_ext_l Z.1 tr nx) p closed name
    .newest (fun i => .bound i.succ) (ρ.push name) ρ rfl (fun _ => rfl)
  exact outward.trans (relative.trans named)

namespace Sharp_relative_measured_window_m

variable {Z} {ω κ U a : M.Domain} {source : Sharp_relative_measured_source_m Z ω κ U a}
  (window : Sharp_relative_measured_window_m Z source)

theoremₛ target_in_class_l : Ja_member_d a (window.image source.X) :=
  sharp_ja_value_in_class_l Z window.index window.layer

/-- 两层的实参逐点使用构造全类移位的同一个对角值。 -/
def local_map_l {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}} (x : (rt_model_l source.X nx).Domain) :
    (rt_model_l (window.image source.X) ny).Domain :=
  ⟨window.image x.val, (window.member_image_l x.val source.X).mp x.property⟩

theoremₛ layer_env_shift_l {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}} {n : Nat}
    (ρ : Env (rt_model_l source.X nx) n) :
    image_env_l window.shift (sharp_named_layer_env_l Z (source.in_class_l Z) source.name_mem ρ) =
      sharp_named_layer_env_l Z window.target_in_class_l window.name_mem
        (image_env_l (window.local_map_l (ny := ny)) ρ) := by
  let A := rt_model_l source.X nx
  let B := rt_model_l (window.image source.X) ny
  let L := ja_model_l Z a
  let left : A.Domain → L.Domain := sharp_named_layer_inclusion_l Z (source.in_class_l Z) (nx := nx)
  let right : B.Domain → L.Domain := sharp_named_layer_inclusion_l Z window.target_in_class_l (nx := ny)
  let map : A.Domain → B.Domain := window.local_map_l (nx := nx) (ny := ny)
  have move (x : A.Domain) : window.shift (left x) = right (map x) :=
    Subtype.ext (window.action (left x))
  let sourceArgs : Env L n := image_env_l left ρ
  let targetArgs : Env L n := image_env_l right (image_env_l map ρ)
  have args : image_env_l window.shift sourceArgs = targetArgs := by
    change (⟨fun k => window.shift (left (ρ.bound k)), fun k => window.shift (left (ρ.free k))⟩ : Env L n) =
      ⟨fun k => right (map (ρ.bound k)), fun k => right (map (ρ.free k))⟩
    rw [Env.mk.injEq]
    exact ⟨funext (fun k => move (ρ.bound k)), funext (fun k => move (ρ.free k))⟩
  let sourceName : L.Domain := left (⟨a, source.name_mem⟩ : A.Domain)
  let targetName : L.Domain := right (⟨a, window.name_mem⟩ : B.Domain)
  let sourceLayer : L.Domain := ⟨source.X, source.in_class_l Z⟩
  let targetLayer : L.Domain := ⟨window.image source.X, window.target_in_class_l⟩
  have named : window.shift sourceName = targetName :=
    Subtype.ext ((window.action _).trans window.fixed_name)
  have layer : window.shift sourceLayer = targetLayer := Subtype.ext (window.action _)
  have namedEnv : image_env_l window.shift (sourceArgs.push sourceName) = targetArgs.push targetName :=
    (image_env_push_l (M := L) (N := L) window.shift sourceArgs sourceName).trans
      (congr (congrArg (@Env.push L n) args) named)
  exact (image_env_push_l (M := L) (N := L) window.shift (sourceArgs.push sourceName) sourceLayer).trans
    (congr (congrArg (@Env.push L (n + 1)) namedEnv) layer)

/-- 原公式的编号和元数只在源中编译一次。同一个码位读取实际目标层中的所有尾元组。 -/
theoremₛ read_expanded_l {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}} {n : Nat}
    (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      Sharp_named_window_bit_d (nx := nx) source.H a source.D bit source.name_mem p ∧
      Sharp_named_window_bit_d (nx := ny) (window.image source.H) a source.D bit window.name_mem p := by
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, read⟩ :=
    source.read_expanded_l Z (nx := nx) p closed
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) source.layer
  have tr' := ja_value_trans_l (ZF.models_kpi_l Z) window.layer
  have cap := source.measure.ultra.1.1 source.H source.large
  have sub : M.MemberSubset source.H source.X := fun x hx => ((source.height x).mp (cap x hx)).1
  have nameImage : M.mem (window.image a) (window.image source.X) :=
    window.fixed_name.symm ▸ window.name_mem
  have transported := Sharp_named_window_bit_d.image_l Z.1 Z.1 window.image
    (fun φ cφ dφ ρ => window.delta φ cφ dφ ρ) tr tr'
    sub window.inside (nx := nx) (ny := ny) source.name_mem nameImage p closed read
  refine ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, read, ?_⟩
  intro g inH ordered
  let N := rt_model_l (window.image source.X) ny
  have named : (⟨window.image a, nameImage⟩ : N.Domain) = ⟨a, window.name_mem⟩ :=
    Subtype.ext window.fixed_name
  have pred : (fun x : N.Domain => M.mem x.val (window.image a)) =
      (fun x : N.Domain => M.mem x.val a) :=
    funext (fun x => congrArg (M.mem x.val) window.fixed_name)
  have query := transported g inH ordered
  rw [named, pred, window.fixed_code, window.fixed_natural bit nat] at query
  exact query

/-- 同一码位读出实际目标尾列上的原公式，也读出全类中沿任意有限次移位的同一相对化查询。 -/
theoremₛ read_orbit_l {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}} {n : Nat}
    (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      Sharp_named_window_bit_d (nx := ny) (window.image source.H) a source.D bit window.name_mem p ∧
      ∀ g : Fin n → (rt_model_l source.X nx).Domain, (∀ i, M.mem (g i).val source.H) →
        (∀ i j, i < j → M.mem (g i).val (g j).val) →
        let ρ : Env (rt_model_l source.X nx) n := ⟨g, fun _ => ⟨a, source.name_mem⟩⟩
        let η := sharp_named_layer_env_l Z (source.in_class_l Z) source.name_mem ρ
        (∀ k : Nat, M.mem bit source.D ↔ Formula.satisfies
          (Nat.rec η (fun _ τ => image_env_l window.shift τ) k) (sharp_named_layer_query_m p)) ∧
        (M.mem bit source.D ↔ Formula.satisfies
          (sharp_named_layer_env_l Z window.target_in_class_l window.name_mem
            (image_env_l (window.local_map_l (ny := ny)) ρ)) (sharp_named_layer_query_m p)) := by
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, read, targetRead⟩ :=
    window.read_expanded_l (nx := nx) (ny := ny) p closed
  refine ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, targetRead, ?_⟩
  intro g inH ordered
  dsimp only
  let ρ : Env (rt_model_l source.X nx) n := ⟨g, fun _ => ⟨a, source.name_mem⟩⟩
  let η := sharp_named_layer_env_l Z (source.in_class_l Z) source.name_mem ρ
  let φ := sharp_named_layer_query_m p
  have cφ := sharp_named_layer_query_closed_l p closed
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) source.layer
  have start : M.mem bit source.D ↔ Formula.satisfies η φ :=
    (read g inH ordered).trans
      (sharp_named_layer_query_sat_l Z (source.in_class_l Z) tr source.name_mem p closed ρ).symm
  have orbit (k : Nat) : M.mem bit source.D ↔ Formula.satisfies
      (Nat.rec η (fun _ τ => image_env_l window.shift τ) k) φ := by
    induction k with
    | zero => exact start
    | succ k ih => exact ih.trans (window.elementary φ cφ _)
  refine ⟨orbit, ?_⟩
  have successor : M.mem bit source.D ↔ Formula.satisfies (image_env_l window.shift η) φ := orbit 1
  change M.mem bit source.D ↔ Formula.satisfies (sharp_named_layer_env_l Z window.target_in_class_l
    window.name_mem (image_env_l (window.local_map_l (ny := ny)) ρ)) φ
  rw [← window.layer_env_shift_l (ny := ny) ρ]
  exact successor

include window in
/-- 将上述同一张全类移位交给已有的有限后继嵌入接口。 -/
theoremₛ embedding_l : Sharp_measured_real_embedding_d Z κ a := by
  let L := ja_model_l Z a
  let b : L.Domain := ⟨κ, ja_member_ordinal_l Z a source.limit.1⟩
  let name : L.Domain := ⟨a, sharp_relative_em_real_in_l Z source.omega source.real⟩
  have named : window.shift name = name := Subtype.ext ((window.action name).trans window.fixed_name)
  refine ⟨window.shift, b, name, rfl, rfl, window.elementary, ?_, ?_, named, ?_⟩
  · exact Eq.mpr (congrArg (M.mem κ) (window.action b)) window.critical_move
  · intro x hx
    exact Subtype.ext ((window.action x).trans (window.fixed_below x.val hx))
  · intro n p closed ρ
    let t : Term (n + 1) := .newest
    let w (i : Fin n) : Term (n + 1) := .bound i.succ
    let φ := sharp_named_formula_m p t w
    have cφ := sharp_named_formula_closed_l p closed t w rfl (fun _ => rfl)
    have ext := (ja_model_zf_l Z a).1
    have left := sharp_named_formula_sat_l ext p closed name t w (ρ.push name) ρ rfl (fun _ => rfl)
    have right := sharp_named_formula_sat_l ext p closed name t w
      (image_env_l window.shift (ρ.push name)) (image_env_l window.shift ρ) named (fun _ => rfl)
    exact left.symm.trans ((window.elementary φ cφ (ρ.push name)).trans right)

end Sharp_relative_measured_window_m

end YesMetaZFC.SetTheory.InnerModel
