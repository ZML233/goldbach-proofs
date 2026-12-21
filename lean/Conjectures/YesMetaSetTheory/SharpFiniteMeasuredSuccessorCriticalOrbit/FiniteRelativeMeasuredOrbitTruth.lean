import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorCriticalOrbit.FiniteRelativeMeasuredOrbit
import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.MeasuredNamedCofinalInclusion

/-! # 同一原码位在各次实际尾窗中的全类真值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}}

private theorem sharp_orbit_window_bit_retarget_l {X H a b D E v w : M.Domain}
    {nx : Nonempty {x // M.mem x X}} {ha : M.mem a X} {hb : M.mem b X}
    {n : Nat} {p : LpExpandedFormula n} (name : a = b) (code : D = E) (index : v = w)
    (read : Sharp_named_window_bit_d (nx := nx) H a D v ha p) :
    Sharp_named_window_bit_d (nx := nx) H b E w hb p := by
  cases name
  cases code
  cases index
  exact read

namespace Sharp_relative_measured_window_m

variable {Z : M.Models ZF} {ω κ U a : M.Domain}
  {source : Sharp_relative_measured_source_m Z ω κ U a}
  (window : Sharp_relative_measured_window_m Z source)

private theoremₛ transitive_image_l {X : M.Domain} (tr : M.TransitiveSet X) :
    M.TransitiveSet (window.image X) := by
  let ρ : Env M 1 := ⟨fun _ => X, fun _ => X⟩
  let t : Term 1 := .newest
  exact (Formula.satisfies_isTransitive_iff (image_env_l window.image ρ) t).mp
    ((window.delta (Formula.isTransitive t) (Formula.isTransitive_freeClosed t rfl)
      (Formula.isTransitive_delta0 t) ρ).mp ((Formula.satisfies_isTransitive_iff ρ t).mpr tr))

/-- 同一个原公式位解释任一次尾窗中的任意递增元组。每个目标集合仍是整个命名
    类的初等子结构，故读回允许原命名语言中的无界量词。 -/
theoremₛ read_iterated_tail_l
    (sourceElementary : Pe_d (sharp_named_layer_class_map_l Z (source.in_class_l Z)
      (nx := ⟨⟨a, source.name_mem⟩⟩)))
    {D bit : M.Domain} (fixedD : window.image D = D) (nat : M.mem bit ω)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (read : Sharp_named_window_bit_d (nx := ⟨⟨a, source.name_mem⟩⟩) source.H a D bit source.name_mem p) :
    ∀ (k : Nat) (g : Fin n → (ja_model_l Z a).Domain),
      (∀ i, M.mem (g i).val (window.image_iterate_l source.H k)) →
      (∀ i j, i < j → M.mem (g i).val (g j).val) →
      (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val a)
        ⟨g, fun _ => ⟨a, sharp_relative_em_real_in_l Z source.omega source.real⟩⟩ p) := by
  let L := ja_model_l Z a
  let X (k : Nat) := window.image_iterate_l source.X k
  let H (k : Nat) := window.image_iterate_l source.H k
  let A : L.Domain := ⟨a, sharp_relative_em_real_in_l Z source.omega source.real⟩
  let layer : Nat → L.Domain := fun k =>
    Nat.rec ⟨source.X, source.in_class_l Z⟩ (fun _ x => window.shift x) k
  have layerValue (k : Nat) : (layer k).val = X k := by
    induction k with
    | zero => rfl
    | succ k ih => exact (window.action (layer k)).trans (congrArg window.image ih)
  have tr (k : Nat) : M.TransitiveSet (X k) := by
    induction k with
    | zero => exact ja_value_trans_l (ZF.models_kpi_l Z) source.layer
    | succ k ih => exact window.transitive_image_l ih
  have sub (k : Nat) : M.MemberSubset (H k) (X k) := by
    induction k with
    | zero => exact fun x hx => ((source.height x).mp ((source.cofinal_l Z).2.1 x hx)).1
    | succ k ih => exact window.subset_image_l ih
  have name (k : Nat) : M.mem a (X k) := by
    induction k with
    | zero => exact source.name_mem
    | succ k ih =>
      have moved := (window.member_image_l a (X k)).mp ih
      change M.mem a (window.image (X k))
      simpa only [window.fixed_name] using moved
  let member (k : Nat) : Ja_member_d a (X k) :=
    Eq.mp (congrArg (fun Y : M.Domain => Ja_member_d a Y) (layerValue k)) (layer k).property
  let nx (k : Nat) : Nonempty {x // M.mem x (X k)} := ⟨⟨a, name k⟩⟩
  have elementary (k : Nat) : Pe_d (sharp_named_layer_class_map_l Z (member k) (nx := nx k)) := by
    induction k with
    | zero => exact sourceElementary
    | succ k ih =>
      have same : (⟨X k, member k⟩ : L.Domain) = layer k := Subtype.ext (layerValue k).symm
      have image : (window.shift ⟨X k, member k⟩).val = X (k + 1) :=
        (congrArg (fun x : L.Domain => (window.shift x).val) same).trans (layerValue (k + 1))
      intro arity φ formulaClosed ρ
      exact sharp_named_elementary_target_l Z (member k) (member (k + 1))
        (tr (k + 1)) (name k) (nx := nx k) (ny := nx (k + 1))
        window.shift window.elementary image ih (n := arity) φ formulaClosed ρ
  have localRead (k : Nat) : Sharp_named_window_bit_d (nx := nx k) (H k) a D bit (name k) p := by
    induction k with
    | zero => exact read
    | succ k ih =>
      have imageName : M.mem (window.image a) (X (k + 1)) :=
        (window.member_image_l a (X k)).mp (name k)
      have moved := Sharp_named_window_bit_d.image_l Z.1 Z.1 window.image window.delta
        (tr k) (tr (k + 1)) (sub k) (sub (k + 1))
        (nx := nx k) (ny := nx (k + 1)) (name k) imageName p closed ih
      exact sharp_orbit_window_bit_retarget_l window.fixed_name fixedD (window.fixed_natural bit nat) moved
  intro k g inH ordered
  let S := rt_model_l (X k) (nx k)
  let t (i : Fin n) : S.Domain := ⟨(g i).val, sub k _ (inH i)⟩
  let ρ : Env S n := ⟨t, fun _ => ⟨a, name k⟩⟩
  let f : S.Domain → L.Domain := sharp_named_layer_class_map_l Z (member k)
  have env : image_env_l f ρ = (⟨g, fun _ => A⟩ : Env L n) := by
    change (⟨fun i => f (t i), fun _ => f ⟨a, name k⟩⟩ : Env L n) = ⟨g, fun _ => A⟩
    rw [Env.mk.injEq]
    exact ⟨funext (fun _ => Subtype.ext rfl), funext (fun _ => Subtype.ext rfl)⟩
  have lift := sharp_named_elementary_layer_class_l Z (member k) (tr k) (name k)
    (elementary k) p closed ρ
  rw [env] at lift
  exact (localRead k t inH ordered).trans lift

end Sharp_relative_measured_window_m
end YesMetaZFC.SetTheory.InnerModel
