import YesMetaZFC.Model.Forcing.Embedding.Rank

/-! # 小力迫下的支撑子结构

当条件域的每个成员都在支撑子模型的像中时，原泛型可拉回支撑子模型。
商模型的实际初等提升，其值域正好由来自支撑子模型的名称求值构成。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 只要求条件域满射。子模型的内部稠密性由条件原像延到原模型。 -/
private theorem prikry_support_pull_generic_l (Z : M.Models ZF) (W : N.Models ZF)
    (j : M.Domain → N.Domain) (elementary : Pe_d j) {P R z : M.Domain} {H : N.Domain → Prop}
    (generic : Generic_d N (j P) (j R) (j z) H)
    (conditions : ∀ q, N.mem q (j P) → ∃ p, M.mem p P ∧ j p = q) :
    Generic_d M P R z (fun p => H (j p)) := by
  have member := em_member_l j elementary
  have edge := em_entry_l Z.1 W.1 j elementary
  have below := em_below_l Z.1 W.1 j elementary P R z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨inP, nonzero⟩ := generic.proper (j p) hp
    exact ⟨(member p P).mpr inP, fun eq => nonzero (congrArg j eq)⟩
  · obtain ⟨q, hq⟩ := generic.inhabited
    obtain ⟨p, _, rfl⟩ := conditions q (generic.proper q hq).1
    exact ⟨p, hq⟩
  · intro p q hp hq pq
    exact generic.upward (j p) (j q) hp ((member q P).mp hq) ((edge p q R).mp pq)
  · intro p q hp hq
    obtain ⟨r, hr, rp, rq⟩ := generic.directed (j p) (j q) hp hq
    obtain ⟨s, _, rfl⟩ := conditions r (generic.proper r hr).1
    exact ⟨s, hr, (edge s p R).mpr rp, (edge s q R).mpr rq⟩
  · intro p hp D dense
    have imageDense : Dense_d N (j P) (j R) (j z) (fun q => N.mem q (j D)) (j p) := by
      intro q hq
      obtain ⟨a, _, rfl⟩ := conditions q hq.1
      obtain ⟨b, ba, inD⟩ := dense a ((below a p).mpr hq)
      exact ⟨j b, (below b a).mp ba, (member b D).mp inD⟩
    obtain ⟨q, hq, inD⟩ := generic.meets (j p) hp (j D) imageDense
    obtain ⟨a, _, rfl⟩ := conditions q (generic.proper q hq).1
    exact ⟨a, hq, (member a D).mpr inD⟩

/-- 4.4.10 的力迫部分。支撑子模型的泛型扩张以实际名称商嵌入原扩张。 -/
theorem prikry_support_lift_l (Z : M.Models ZF) (W : N.Models ZF)
    (j : M.Domain → N.Domain) (elementary : Pe_d j) {P R z : M.Domain} {H : N.Domain → Prop}
    (order : Cond_order_d M P R z) (generic : Generic_d N (j P) (j R) (j z) H)
    (conditions : ∀ q, N.mem q (j P) → ∃ p, M.mem p P ∧ j p = q) :
    let U : M.Domain → Prop := fun p => H (j p)
    Generic_d M P R z U ∧
    ∃ f : Name_quot_l M P R z U → Name_quot_l N (j P) (j R) (j z) H,
      Pe_d (M := extension_l M Z P R z U) (N := extension_l N W (j P) (j R) (j z) H) f ∧
      (∀ t x, Qval_d M P R z U t x → Qval_d N (j P) (j R) (j z) H (j t) (f x)) ∧
      ∀ y, (∃ x, f x = y) ↔ ∃ t, Qval_d N (j P) (j R) (j z) H (j t) y := by
  let U : M.Domain → Prop := fun p => H (j p)
  have hU : Generic_d M P R z U := prikry_support_pull_generic_l Z W j elementary generic conditions
  have accepted (p : M.Domain) (hp : U p) : H (j p) := hp
  let f : Name_quot_l M P R z U → Name_quot_l N (j P) (j R) (j z) H :=
    em_lift_l Z.1 W.1 j elementary accepted
  have read (t : M.Domain) (x : Name_quot_l M P R z U) (value : Qval_d M P R z U t x) :
      Qval_d N (j P) (j R) (j z) H (j t) (f x) := em_lift_value_l Z.1 W.1 j elementary accepted value
  refine ⟨hU, f, em_lift_elementary_l Z W j elementary accepted order hU generic, read, ?_⟩
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, _, value⟩ := value_name_l x
    exact ⟨t, read t x value⟩
  · rintro ⟨t, value⟩
    have name := (em_name_l Z.1 W.1 j elementary).mpr (qval_name_l value)
    obtain ⟨x, hx⟩ := name_value_l (R := R) (z := z) (U := U) name
    exact ⟨x, qval_unique_l (read t x hx) value⟩

end YesMetaZFC.SetTheory.LargeCardinal
