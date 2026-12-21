import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.SetTheory.InnerModel.HOD.Models
import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.CriticalCode

/-! # 一条实际图的参数反射

在背景集合层中，只要求与原背景比较空集和图值作为参数的公式。
层内的 HOD 由外部背景分离成实际集合，再用原图读取同一轨道。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原纯语言只在空集和实际函数图的值上要求初等性。 -/
noncomputable def HodGraphParameterReflects_d {W : M.Domain}
    (ne : Nonempty {x : M.Domain // M.mem x W}) (G : M.Domain) : Prop :=
  ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env (rt_model_l W ne) n,
    (∀ i, (∀ a, ¬ M.mem a (ρ.bound i).val) ∨ ∃ a, Rd_entry_d a (ρ.bound i).val G) →
      (Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (N := M) Subtype.val ρ) φ)

theorem HodGraphParameterReflects_d.of_elementary_l {W G : M.Domain}
    {ne : Nonempty {x : M.Domain // M.mem x W}}
    (elem : Pe_d (M := rt_model_l W ne) (N := M) Subtype.val) :
    HodGraphParameterReflects_d ne G := by
  intro n φ closed ρ _
  exact elem φ closed ρ

/-- 较大背景中的实际初等集合给出反射截段。较小背景可以是外部可数的初等子模型。 -/
theorem HodGraphParameterReflects_d.of_elementary_image_l {N : Structure.{v}}
    {W G : M.Domain}
    (trans : M.TransitiveSet W) (ne : Nonempty {x : M.Domain // M.mem x W})
    (e : M.Domain → N.Domain) (elem : Pe_d e)
    (trans' : N.TransitiveSet (e W)) (ne' : Nonempty {x : N.Domain // N.mem x (e W)})
    (reflect : Pe_d (M := rt_model_l (e W) ne') (N := N) Subtype.val) :
    HodGraphParameterReflects_d ne G := by
  apply HodGraphParameterReflects_d.of_elementary_l
  let L := rt_model_l W ne
  let L' := rt_model_l (e W) ne'
  have member (x : L.Domain) : N.mem (e x.val) (e W) := by
    let φ : Formula 1 2 := .mem .newest (.bound 1)
    let ρ : Env M 2 := ⟨Fin.cases x.val (fun _ => W), fun _ => W⟩
    exact (Formula.satisfies_mem_iff (image_env_l e ρ) .newest (.bound 1)).mp
      ((elem φ (show φ.FreeClosed from ⟨rfl, rfl⟩) ρ).mp
        ((Formula.satisfies_mem_iff ρ .newest (.bound 1)).mpr x.property))
  let lift (x : L.Domain) : L'.Domain := ⟨e x.val, member x⟩
  intro n φ closed ρ
  let σ : Env M n := image_env_l (N := M) Subtype.val ρ
  let η : Env L' n := ⟨fun i => lift (ρ.bound i), fun i => lift (ρ.free i)⟩
  let coords (i : Fin n) : Term (n + 1) := .bound i.succ
  have localRead := sc_relative_sat_l trans ne φ closed ρ (σ.push W) .newest coords
    rfl (fun _ => rfl)
  have liftedRead := sc_relative_sat_l trans' ne' φ closed η (image_env_l e (σ.push W))
    .newest coords rfl (fun _ => rfl)
  have compare := elem (lr_rel_m φ .newest coords)
    (lr_rel_closed_l φ closed .newest coords rfl (fun _ => rfl)) (σ.push W)
  exact localRead.symm.trans (compare.trans (liftedRead.trans
    ((reflect φ closed η).trans (elem φ closed σ).symm)))

include Z in
/-- 宿主枚举了整个模型时，宿主序数序列的统一严格上界会使某个序数属于自身。 -/
theorem hod_no_countable_ordinal_bound_l (enumerate : Nat → M.Domain)
    (surj : Function.Surjective enumerate) :
    ¬ (∀ a : Nat → M.Domain, (∀ n, M.IsOrdinal (a n)) →
      ∃ δ, M.IsOrdinal δ ∧ ∀ n, M.mem (a n) δ) := by
  classical
  intro bounded
  obtain ⟨z, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have oz : M.IsOrdinal z := Structure.IsOrdinal.of_no_members empty
  let a (n : Nat) := if M.IsOrdinal (enumerate n) then enumerate n else z
  have ordinal (n : Nat) : M.IsOrdinal (a n) := by
    by_cases hn : M.IsOrdinal (enumerate n)
    · simpa only [a, ite_eq_left hn] using hn
    · simpa only [a, ite_eq_right hn] using oz
  obtain ⟨δ, oδ, below⟩ := bounded a ordinal
  obtain ⟨n, eq⟩ := surj δ
  have hit : a n = δ := by simp only [a, eq, ite_eq_left oδ]
  have self := below n
  rw [hit] at self
  exact KP.mem_irrefl_d (ZF.modelsKP Z) δ self

include Z in
/-- 参数反射包含无参数句子的反射，因而实际传递层满足背景的 ZF。 -/
private theorem hod_graph_parameter_models_l {W G : M.Domain} (trans : M.TransitiveSet W)
    {ne : Nonempty {x : M.Domain // M.mem x W}} (reflect : HodGraphParameterReflects_d ne G) :
    (rt_model_l W ne).Models ZF := by
  refine ⟨rt_model_ext_l Z.1 trans ne, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro v
  let ρ : Env (rt_model_l W ne) 0 := ⟨Fin.elim0, v⟩
  let σ : Env M 0 := ⟨Fin.elim0, fun i => (v i).val⟩
  have truth : Formula.satisfies σ s.formula :=
    (Structure.satisfiesSentence_iff M s).mp (Z.2 s hs) σ.free
  have agree := lr_env_congr_l s.formula s.freeClosed σ
    (image_env_l (N := M) Subtype.val ρ) (fun i => i.elim0)
  exact (reflect s.formula s.freeClosed ρ (fun i => i.elim0)).mpr
    (agree.mp truth)

include Z in
private theorem hod_graph_parameter_cut_l {W : M.Domain}
    (trans : M.TransitiveSet W) (ne : Nonempty {x : M.Domain // M.mem x W})
    (ext : Extensional (rt_model_l W ne)) (z : (rt_model_l W ne).Domain) :
    ∃ Y, M.MemberSubset Y W ∧ ∀ x : (rt_model_l W ne).Domain,
      M.mem x.val Y ↔ Hb_d (M := rt_model_l W ne) z x := by
  let φ : Formula 1 2 := ha_m false (.bound 1) .newest
  have cl : φ.FreeClosed := ha_closed_l false _ _ rfl rfl
  let coords : Fin 2 → Term 3 := Fin.cases .newest (fun _ => .bound 1)
  let body : Formula 1 3 := lr_rel_m φ (.bound 2) coords
  have closed : body.FreeClosed :=
    lr_rel_closed_l φ cl (.bound 2) coords rfl (Fin.cases rfl (fun _ => rfl))
  let ψ : UnarySchema 2 := ⟨closedₛ[closed] body⟩
  let ξ : Env M 2 := ⟨Fin.cases z.val (fun _ => W), fun _ => z.val⟩
  obtain ⟨Y, spec⟩ := ZF.separation_exists_d Z ψ ξ W
  refine ⟨Y, fun x hx => ((spec x).mp hx).1, fun x => ?_⟩
  let ρ : Env (rt_model_l W ne) 2 := ⟨Fin.cases x (fun _ => z), fun _ => z⟩
  have read : ψ.denote ξ x.val ↔ Formula.satisfies (ξ.push x.val) body :=
    UnarySchema.read_open body closed ξ x.val
  have rel : Formula.satisfies (ξ.push x.val) body ↔ Formula.satisfies ρ φ :=
    sc_relative_sat_l trans ne φ cl ρ (ξ.push x.val) (.bound 2) coords
      rfl (Fin.cases rfl (fun _ => rfl))
  have hered : Formula.satisfies ρ φ ↔ Hb_d (M := rt_model_l W ne) z x :=
    ha_sat_l ext ρ false (.bound 1) .newest
  exact (spec x.val).trans ((and_iff_right x.property).trans
    (read.trans (rel.trans hered)))

private theorem hod_graph_parameter_hb_l {W G : M.Domain}
    {ne : Nonempty {x : M.Domain // M.mem x W}}
    (ext : Extensional M) (ext' : Extensional (rt_model_l W ne))
    (reflect : HodGraphParameterReflects_d ne G) {z x : (rt_model_l W ne).Domain}
    (empty : ∀ a, ¬ M.mem a z.val) (row : ∃ a, Rd_entry_d a x.val G) :
    Hb_d (M := rt_model_l W ne) z x ↔ Hb_d (M := M) z.val x.val := by
  let φ : Formula 1 2 := ha_m false (.bound 1) .newest
  have closed : φ.FreeClosed := ha_closed_l false _ _ rfl rfl
  let ρ : Env (rt_model_l W ne) 2 := ⟨Fin.cases x (fun _ => z), fun _ => z⟩
  let σ : Env M 2 := image_env_l (N := M) Subtype.val ρ
  have parameters (i : Fin 2) :
      (∀ a, ¬ M.mem a (ρ.bound i).val) ∨ ∃ a, Rd_entry_d a (ρ.bound i).val G :=
    Fin.cases (Or.inr row) (fun _ => Or.inl empty) i
  have left : Formula.satisfies ρ φ ↔ Hb_d (M := rt_model_l W ne) z x :=
    ha_sat_l ext' ρ false (.bound 1) .newest
  have right : Formula.satisfies σ φ ↔ Hb_d (M := M) z.val x.val :=
    ha_sat_l ext σ false (.bound 1) .newest
  exact left.symm.trans ((reflect φ closed ρ parameters).trans right)

private theorem hod_graph_parameter_rel_l {W G : M.Domain}
    {ne : Nonempty {x : M.Domain // M.mem x W}}
    (ZN : (rt_model_l W ne).Models ZF) (reflect : HodGraphParameterReflects_d ne G)
    {z : (rt_model_l W ne).Domain} (empty : ∀ x, ¬ M.mem x z.val)
    {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (τ : Env (hb_model_l ZN z) n) (η : Env ((hod_model_l Z)) n)
    (same : ∀ i, (τ.bound i).val.val = (η.bound i).val)
    (row : ∀ i, ∃ x, Rd_entry_d x (η.bound i).val G) :
    Formula.satisfies τ φ ↔ Formula.satisfies η φ := by
  let N := rt_model_l W ne
  let C := hb_model_l Z z.val
  have oz : M.IsOrdinal z.val := Structure.IsOrdinal.of_no_members empty
  let e (x : ((hod_model_l Z)).Domain) : C.Domain := ⟨x.val, (hb_ordinal_parameter_l Z oz).mpr x.property⟩
  have ontoE : Function.Surjective e := by
    intro x
    exact ⟨⟨x.val, (hb_ordinal_parameter_l Z oz).mp x.property⟩, Subtype.ext rfl⟩
  let σ : Env N (n + 1) := (image_env_l (N := N) Subtype.val τ).push z
  let ξ : Env M (n + 1) := image_env_l (N := M) Subtype.val σ
  let a (i : Fin n) : Term (n + 1) := .bound i.succ
  let body : Formula 1 (n + 1) := ha_rel_m false φ .newest a
  have parameters (i : Fin (n + 1)) :
      (∀ x, ¬ M.mem x (σ.bound i).val) ∨ ∃ x, Rd_entry_d x (σ.bound i).val G := by
    refine Fin.cases (Or.inl empty) (fun j => Or.inr ?_) i
    change ∃ x, Rd_entry_d x (τ.bound j).val.val G
    rw [same j]
    exact row j
  have left : Formula.satisfies σ body ↔ Formula.satisfies τ φ :=
    ha_rel_sat_l ZN false z φ closed τ σ .newest a rfl (fun _ => rfl)
  have right : Formula.satisfies ξ body ↔ Formula.satisfies (image_env_l e η) φ :=
    ha_rel_sat_l Z false z.val φ closed (image_env_l e η) ξ .newest a rfl same
  have compare : Formula.satisfies σ body ↔ Formula.satisfies ξ body :=
    reflect body (ha_rel_closed_l false φ closed .newest a rfl (fun _ => rfl)) σ parameters
  have original : Formula.satisfies η φ ↔ Formula.satisfies (image_env_l e η) φ :=
    formula_image_l e ontoE (fun _ _ => Iff.rfl) φ η
  exact left.symm.trans (compare.trans (right.trans original.symm))

/-- 实际背景层中的遗传可定义类可在原背景分离，并在图的全部轨道坐标上读取全 HOD。
    层内 HOD 的构造只用一个固定的遗传可定义公式。 -/
theorem hod_graph_parameter_reflection_l {ω A G W : M.Domain} (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) (s : Nat → ((hod_model_l Z)).Domain)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω A)
    (orbit : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G)
    (trans : M.TransitiveSet W) (gW : M.mem G W)
    {ne : Nonempty {x : M.Domain // M.mem x W}} (reflect : HodGraphParameterReflects_d ne G) :
    ∃ Y, M.TransitiveSet Y ∧ M.MemberSubset Y W ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y ∧
      ∃ inside : ∀ n, M.mem (s n).val Y,
        ∀ q : HodCriticalQuery,
          let L := rt_model_l Y ⟨⟨(s 0).val, inside 0⟩⟩
          let t (n : Nat) : L.Domain := ⟨(s n).val, inside n⟩
          q.truth t 0 ↔ q.truth s 0 := by
  let N := rt_model_l W ne
  let ZN : N.Models ZF := hod_graph_parameter_models_l Z trans reflect
  obtain ⟨z, empty⟩ := KP.exists_empty (ZF.modelsKP ZN)
  have emptyM (x : M.Domain) : ¬ M.mem x z.val :=
    fun h => empty ⟨x, trans z.val z.property x h⟩ h
  have oz : M.IsOrdinal z.val := Structure.IsOrdinal.of_no_members emptyM
  obtain ⟨Y, sub, read⟩ := hod_graph_parameter_cut_l Z trans ne ZN.1 z
  have transY : M.TransitiveSet Y := by
    intro x xY a ax
    let x' : N.Domain := ⟨x, sub x xY⟩
    let a' : N.Domain := ⟨a, trans x x'.property a ax⟩
    exact (read a').mpr (ha_trans_l ((read x').mp xY) ax)
  have row (n : Nat) : ∃ a, Rd_entry_d a (s n).val G := by
    obtain ⟨a, na⟩ := num_exists_l (ZF.modelsKP Z) n
    exact ⟨a, orbit n a na⟩
  have bound (n : Nat) : M.mem (s n).val W := by
    obtain ⟨a, entry⟩ := row n
    exact (rd_entry_transitive_l trans gW entry).2
  let tN (n : Nat) : N.Domain := ⟨(s n).val, bound n⟩
  have inside (n : Nat) : M.mem (s n).val Y := by
    have whole : Hb_d z.val (s n).val := (hb_ordinal_parameter_l Z oz).mpr (s n).property
    have agree := hod_graph_parameter_hb_l Z.1 ZN.1 reflect
      (z := z) (x := tN n) emptyM (row n)
    exact (read (tN n)).mpr (agree.mpr whole)
  have newGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω Y := by
    refine ⟨graph.1, graph.2.1, fun a aw => ?_⟩
    obtain ⟨n, na⟩ := std_of_acc_l (ZF.modelsKP Z) hw (wf.apply a) aw
    exact ⟨(s n).val, inside n, orbit n a na⟩
  refine ⟨Y, transY, sub, newGraph, inside, ?_⟩
  intro q
  let L := rt_model_l Y ⟨⟨(s 0).val, inside 0⟩⟩
  let B := hb_model_l ZN z
  let t (n : Nat) : L.Domain := ⟨(s n).val, inside n⟩
  let k (x : L.Domain) : B.Domain :=
    ⟨⟨x.val, sub _ x.property⟩, (read ⟨x.val, sub _ x.property⟩).mp x.property⟩
  have ontoK : Function.Surjective k := by
    intro x
    exact ⟨⟨x.val.val, (read x.val).mpr x.property⟩, Subtype.ext (Subtype.ext rfl)⟩
  let ρ : Env L q.indices.length := ⟨fun i => t (q.indices.get i + 0), fun _ => t 0⟩
  let η : Env ((hod_model_l Z)) q.indices.length := ⟨fun i => s (q.indices.get i + 0), fun _ => s 0⟩
  let τ : Env B q.indices.length := image_env_l k ρ
  have localRead : q.truth t 0 ↔ Formula.satisfies τ q.formula :=
    formula_image_l k ontoK (fun _ _ => Iff.rfl) q.formula ρ
  exact localRead.trans (hod_graph_parameter_rel_l Z ZN reflect emptyM q.formula q.closed τ η
    (fun _ => rfl) (fun i => row (q.indices.get i + 0)))

end YesMetaZFC.SetTheory.InnerModel
