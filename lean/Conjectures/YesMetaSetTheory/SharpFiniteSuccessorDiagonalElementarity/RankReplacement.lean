import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.RankSeparation

/-! # 类谓词秩切片上的一阶替代

量词和公式参数都在同一个带谓词秩切片中解释。切片内的全定义与单值性给出
Jensen 并类中的实际函数图及其精确值域。若要用于全类替代，还需证明全类
公式在所取切片上给出同一值关系，并为所有全类输出提供共同的秩界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一次固定秩切片与它的谓词关系码。对该切片中任意有限参数的二元公式，
    若它在源集上全定义且单值，就在并类中构造实际函数图和精确像集。 -/
theoremₛ lp_rank_predicate_replacement_l {n : Nat} (P : UnarySchema n) (π : Env M n)
    {r V : M.Domain} (rank : V_d (kp_pair_l (ZF.modelsKP Z)) r V)
    (D : (lp_model_l Z P π).Domain) (dV : M.mem D.val V) :
    let N := lp_model_l Z P π
    let I := kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π)))
    ∃ (U T c R : N.Domain) (spec : Spred_d I c U T R),
      (∀ x : N.Domain, N.mem x U ↔ M.mem x.val V) ∧
      (∀ x : N.Domain, N.mem x T ↔ N.mem x U ∧ P.denote π x.val) ∧
      ∀ {m} (p : BinarySchema m) (η : Env (smdl_structure_l I (R := R) spec.1.2.1) m),
        (∀ x : {a // N.mem a U}, N.mem x.val D → ∃ y, p.denote η x y) →
        (∀ x : {a // N.mem a U}, N.mem x.val D → ∀ y z,
          p.denote η x y → p.denote η x z → y = z) →
        ∃ f B : N.Domain, N.IsSetFunctionFromTo I f D U ∧ N.IsRangeOf I B f ∧
          (∀ x y : N.Domain, N.PairMember I x y f ↔
            N.mem x D ∧ ∃ (hx : N.mem x U) (hy : N.mem y U), p.denote η ⟨x, hx⟩ ⟨y, hy⟩) ∧
          ∀ y : N.Domain, N.mem y B ↔
            ∃ x : {a // N.mem a U}, N.mem x.val D ∧ ∃ hy : N.mem y U, p.denote η x ⟨y, hy⟩ := by
  let N := lp_model_l Z P π
  let zf : N.Models ZF := lp_model_zf_l Z (φ := P) (ρ := π)
  let I := kp_pair_l (ZF.modelsKP zf)
  obtain_dep ⟨U, T, c, R, spec, cutU, cutT, _⟩ := lp_rank_predicate_separation_l Z P π rank D dV
  refine ⟨U, T, c, R, spec, cutU, cutT, ?_⟩
  intro m p η total unique
  let S := smdl_structure_l I (R := R) spec.1.2.1
  let ρ : Env N (m + 2) := ((image_env_l (M := S) (N := N) Subtype.val η).push R).push U
  let slots : Fin (m + 2) → Term (m + 4) :=
    Fin.cases .newest (Fin.cases (.bound 1) (fun i => .bound ⟨i.val + 4, by omega⟩))
  let q := rr_rel_m kpair_convention_l p.code.erase (.bound 2) (.bound 3) slots
  have cq : q.FreeClosed := rr_rel_closed_l kpair_convention_l p.code.erase p.code.closed
    (.bound 2) (.bound 3) slots rfl rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  let body : Formula 1 (m + 4) :=
    .conj (.mem (.bound 1) (.bound 2)) (.conj (.mem .newest (.bound 2)) q)
  have closed : body.FreeClosed := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, cq⟩
  let ψ : BinarySchema (m + 2) := ⟨closedₛ[closed] body⟩
  have sat (x y : N.Domain) : ψ.denote ρ x y ↔
      ∃ (hx : N.mem x U) (hy : N.mem y U), p.denote η ⟨x, hx⟩ ⟨y, hy⟩ := by
    have read (hx : N.mem x U) (hy : N.mem y U) :
        Formula.satisfies ((ρ.push x).push y) q ↔ p.denote η ⟨x, hx⟩ ⟨y, hy⟩ :=
      (rr_rel_sat_l I spec.1.2.1 p.code.erase p.code.closed
        ((η.push ⟨x, hx⟩).push ⟨y, hy⟩) ((ρ.push x).push y)
        (.bound 2) (.bound 3) slots rfl rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))).trans
        (BinarySchema.denote_iff p η ⟨x, hx⟩ ⟨y, hy⟩).symm
    simp only [ψ, body, schema_read, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff]
    change (N.mem x U ∧ N.mem y U ∧ Formula.satisfies ((ρ.push x).push y) q) ↔ _
    exact ⟨fun ⟨hx, hy, h⟩ => ⟨hx, hy, (read hx hy).mp h⟩,
      fun ⟨hx, hy, h⟩ => ⟨hx, hy, (read hx hy).mpr h⟩⟩
  have source (x : N.Domain) (xd : N.mem x D) : N.mem x U :=
    (cutU x).mpr (v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank D.val dV x.val xd)
  have whole (x : N.Domain) (xd : N.mem x D) : ∃ y, ψ.denote ρ x y := by
    have hx := source x xd
    obtain ⟨y, h⟩ := total ⟨x, hx⟩ xd
    exact ⟨y.val, (sat x y.val).mpr ⟨hx, y.property, h⟩⟩
  have single (x : N.Domain) (xd : N.mem x D) (y z : N.Domain)
      (hy : ψ.denote ρ x y) (hz : ψ.denote ρ x z) : y = z := by
    obtain ⟨hx, yU, fy⟩ := (sat x y).mp hy
    obtain ⟨_, zU, fz⟩ := (sat x z).mp hz
    exact congrArg (fun a : S.Domain => a.val) (unique ⟨x, hx⟩ xd ⟨y, yU⟩ ⟨z, zU⟩ fy fz)
  have target (x y : N.Domain) (_ : N.mem x D) (h : ψ.denote ρ x y) : N.mem y U := by
    obtain ⟨_, hy, _⟩ := (sat x y).mp h
    exact hy
  obtain_dep ⟨f, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote zf I ψ ρ whole single target
  obtain ⟨B, range⟩ := ZF.exists_range_of_setFunction zf I fn.1 fn.2.1
  have graphRead (x y : N.Domain) : N.PairMember I x y f ↔
      N.mem x D ∧ ∃ (hx : N.mem x U) (hy : N.mem y U), p.denote η ⟨x, hx⟩ ⟨y, hy⟩ :=
    (graph x y).trans (and_congr_right fun _ => sat x y)
  refine ⟨f, B, fn, range, graphRead, ?_⟩
  intro y
  refine (range y).trans ?_
  constructor
  · rintro ⟨x, xy⟩
    obtain ⟨xd, hx, hy, sat⟩ := (graphRead x y).mp xy
    exact ⟨⟨x, hx⟩, xd, hy, sat⟩
  · rintro ⟨x, xd, hy, sat⟩
    exact ⟨x.val, (graphRead x.val y).mpr ⟨xd, x.property, hy, sat⟩⟩

end YesMetaZFC.SetTheory.InnerModel
