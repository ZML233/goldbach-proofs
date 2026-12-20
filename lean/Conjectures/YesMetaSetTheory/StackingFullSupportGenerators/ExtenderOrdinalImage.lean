import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderOrdinals

/-! # Jensen 扩张子中序数代表的读回

全长坍塌中在坐标 ξ 求出的序数，可以由原层的 κ 到 κ 的实际函数在同一
坐标表示。把给出相等性的原层矩阵逐行总化，有界初等性将其单值延伸搬到目标。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
/-- Jensen 的单坐标表示。函数属于原层，求值在其像图中进行。 -/
set_predicate Je_ordinal_image_d / je_ordinal_image_m (κ X j ξ η) in M using ext :=
  ⟪∃ f ∈ X, Fn0_d(κ, κ, f) ∧ ∃ g, rd_entry0_sat_l(f, g, j) ∧ rd_entry0_sat_l(ξ, η, g)⟫

namespace Dj_frame_d

variable (Z : M.Models ZF) {κ X lam Y j : M.Domain}
variable (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
include s

/-- 复合两个原层函数的像，保留原层函数的成员证书。 -/
theoremₛ ordinal_image_trans_l {ξ η ζ : M.Domain}
    (first : Je_ordinal_image_d κ X j ξ η)
    (second : Je_ordinal_image_d κ X j η ζ) :
    Je_ordinal_image_d κ X j ξ ζ := by
  obtain_dep ⟨p, _, fp, P, pp, xy⟩ := first
  obtain_dep ⟨q, _, fq, Q, qq, yz⟩ := second
  obtain_dep ⟨r, proj, _⟩ := s.comp_l Z (ξ := ξ) (η := η) (ζ := ζ)
    (p := p) (q := q) ⟨fp, P, pp, xy⟩ ⟨fq, Q, qq, yz⟩
  obtain_dep ⟨fr, R, rr, xz⟩ := proj
  exact ⟨r, s.inject.1.input_mem_of_pairMember rr, fr, R, rr, xz⟩

/-- 把原层中在临界点方块上单值的关系逐行延伸为原层总函数，
    并在目标的整个坐标方块上保留原关系的边。 -/
theoremₛ ordinal_image_of_functional_matrix_l {R S ξ η : M.Domain}
    (rs : Rd_entry_d R S j) (ξlam : M.mem ξ lam) (ηlam : M.mem η lam)
    (hit : Rd_entry_d ξ η S)
    (functional : ∀ i v w, M.mem i κ → M.mem v κ → M.mem w κ →
      Rd_entry_d i v R → Rd_entry_d i w R → v = w) :
    Je_ordinal_image_d κ X j ξ η := by
  obtain_dep ⟨d, dk⟩ := s.witness_l Z (s.principal_l Z ξlam)
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .imp
      (Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 4)))
      (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .imp (.existsMem _ (rd_entry0_delta_l ..)) (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => R), fun _ => κ⟩
  have sat i v : φ.denote ρ v i ↔
      ((∃ w, M.mem w κ ∧ Rd_entry_d i w R) → Rd_entry_d i v R) := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨f, fX, ff, selected⟩ := s.select φ ρ
    (Fin.cases (s.inject.1.input_mem_of_pairMember s.move)
      (fun _ => s.inject.1.input_mem_of_pairMember rs)) (by
      intro i _
      by_cases h : ∃ w, M.mem w κ ∧ Rd_entry_d i w R
      · obtain ⟨v, vk, iv⟩ := h
        exact ⟨v, vk, (sat i v).mpr fun _ => iv⟩
      · exact ⟨d, dk, (sat i d).mpr fun yes => (h yes).elim⟩)
  have agrees i v (ik : M.mem i κ) (vk : M.mem v κ) (iv : Rd_entry_d i v R) :
      Rd_entry_d i v f := by
    obtain_dep ⟨w, wk, iw⟩ := ff.2.1 i ik
    have row := (sat i w).mp (selected i w iw) ⟨v, vk, iv⟩
    exact functional i w v ik wk vk row iv ▸ iw
  obtain_dep ⟨g, _, fg⟩ := s.inject.1.2.2 f fX
  let ψ : Formula 1 3 := Formula.forallMem (.bound 0) (Formula.forallMem (.bound 1)
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 3))
      (rd_entry0_m (.bound 1) .newest (.bound 4))))
  let τ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (τ a b c) ψ ↔
      ∀ i, M.mem i a → ∀ v, M.mem v a → Rd_entry_d i v b → Rd_entry_d i v c := by
    simp only [ψ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l Z.1]
    rfl
  have abs := s.delta (p := ψ) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
    (by simp -implicitDefEqProofs [ψ, Definitional.Formula.FreeClosed])
    (τ κ R f) (τ lam S g) (Fin.cases s.move (Fin.cases rs (fun _ => fg)))
  have source := (read κ R f).mpr fun i ik v vk iv => agrees i v ik vk iv
  exact ⟨f, fX, ff, g, fg, (read lam S g).mp (abs.mp source) ξ ξlam η ηlam hit⟩

end Dj_frame_d

namespace Dj_real_d

/-- 对序数 κ 的像以下，实际全长坍塌的单坐标代表和原层函数表示等价。 -/
theoremₛ ordinal_image_iff_realize_l (Z : M.Models ZF)
    {κ X lam Y j A G T F d ξ η : M.Domain}
    (s : Dj_real_d (ZF.modelsKP Z) κ X lam lam Y j A G T F)
    (dg : M.mem d G) (identity : ∀ i v, Rd_entry_d i v d → i = v)
    (coordinates : ∀ i, M.mem i lam → Dj_realize_d F d i i)
    (represented : ∀ f, M.mem f X → Fn0_d κ κ f → M.mem f G)
    (ξlam : M.mem ξ lam) (ηlam : M.mem η lam) :
    Je_ordinal_image_d κ X j ξ η ↔ ∃ f, M.mem f G ∧ Dj_realize_d F f ξ η := by
  let target : Dj_term_m G lam := ⟨d, η, dg, ηlam⟩
  constructor
  · rintro ⟨f, fX, fn, g, fg, hit⟩
    have fG := represented f fX fn
    let term : Dj_term_m G lam := ⟨f, ξ, fG, ξlam⟩
    obtain_dep ⟨x, _, value⟩ := s.value_l Z term
    have same : term.test target κ j Eq := by
      refine ⟨f, g, fg, hit, fun i _ v vk iv => ?_⟩
      obtain_dep ⟨w, _, vw⟩ := (s.functions _ dg).2.1 v vk
      exact ⟨v, w, iv, vw, identity v w vw⟩
    have eq := (s.eq_l Z (x := term) (y := target) value (coordinates η ηlam)).mpr same
    exact ⟨f, fG, eq ▸ value⟩
  · rintro ⟨f, fG, value⟩
    let term : Dj_term_m G lam := ⟨f, ξ, fG, ξlam⟩
    obtain_dep ⟨R, S, rs, hit, rows⟩ :=
      (s.eq_l Z (x := term) (y := target) value (coordinates η ηlam)).mp rfl
    have agreement i v (ik : M.mem i κ) (vk : M.mem v κ) (iv : Rd_entry_d i v R) :
        Rd_entry_d i v f := by
      obtain_dep ⟨a, b, ia, vb, ab⟩ := rows i ik v vk iv
      have av := ab.trans (identity v b vb).symm
      exact av ▸ ia
    exact s.toDj_ext_d.toDj_frame_d.ordinal_image_of_functional_matrix_l Z rs ξlam ηlam hit
      (fun i v w ik vk wk iv iw => (fn0_function_l (ZF.modelsKP Z) (s.functions _ fG)).1.2
        i v w (agreement i v ik vk iv) (agreement i w ik wk iw))

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
