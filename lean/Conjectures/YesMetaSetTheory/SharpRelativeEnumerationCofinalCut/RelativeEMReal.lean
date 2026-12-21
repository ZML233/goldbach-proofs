import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeEMShift

/-! # 用实际实数命名全类相对 EM 移位 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

variable {M : Structure.{u}}

/-- 谓词在一层中截取实际的 ω，该截迹就是原实数。 -/
theorem sharp_relative_em_real_in_l (Z : M.Models ZF) {ω A : M.Domain}
    (hw : M.IsOmega ω) (real : M.MemberSubset A ω) : Ja_member_d A A := by
  let K := ZF.models_kpi_l Z
  obtain ⟨s, os, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z))
  obtain ⟨X, lev⟩ := ja_value_exists_l K A s
  have ωX := ja_value_ordinals_l K os lev ω next.predecessor_mem
  exact ⟨s, X, os, lev, sharp_predicate_real_mem_l Z os lev ωX real⟩

/-- 当实际相对 Jensen 并类由命名 EM 项覆盖时，同一后继移位初等地嵌入整个 L[A]，
    固定其中的原实数，且可读回每个原项、临界点以及命名谓词语言的全部公式。 -/
theorem sharp4LA_real_em_shift_l
    {P : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation P)
    (Z : M.Models ZF) (wf : WellFounded M.mem)
    {ω A : M.Domain} (hw : M.IsOmega ω) (real : M.MemberSubset A ω)
    {ωP T θ : P.Domain} (limit : P.IsLimitOrdinal θ) (indexKP : P.Models KP)
    {B : Type u} :
    let L := ja_model_l Z A
    let a : L.Domain := ⟨A, sharp_relative_em_real_in_l Z hw real⟩
    ∀ (base : B → L.Domain) (g : {i // P.mem i θ} → L.Domain),
    SharpRelativeIndiscernibles_d a base g →
    (∀ x : L.Domain, ∃ t : Wt_term_m (B ⊕ {i // P.mem i θ}) (St_label_m I ωP T),
      St_term_native_d I (Sum.elim base g) a t x) →
    (∀ i, M.IsOrdinal (g i).val) →
    (∀ i j, P.mem i.val j.val → M.mem (g i).val (g j).val) →
    (∀ x, M.IsOrdinal x → ∃ i, M.mem x (g i).val) →
    (∃ b, base b = a) →
    (∀ x : L.Domain, x.val = ω ∨ M.mem x.val ω → ∃ b, base b = x) →
    ∃ (j : L.Domain → L.Domain) (κ : L.Domain) (h : {i // P.mem i θ} → {i // P.mem i θ}),
      Pe_d j ∧ M.IsOrdinal κ.val ∧ M.mem ω κ.val ∧ M.mem κ.val (j κ).val ∧
      (∀ x : L.Domain, M.mem x.val κ.val → j x = x) ∧ j a = a ∧
      (∀ i, P.SuccessorOf (h i).val i.val ∧ j (g i) = g (h i)) ∧
      (∀ x, M.IsOrdinal x → ∃ i, M.mem x (j (g i)).val) ∧
      (∀ (t : Wt_term_m (B ⊕ {i // P.mem i θ}) (St_label_m I ωP T)) {x y},
        St_term_native_d I (Sum.elim base g) a t x →
        St_term_native_d I (Sum.elim base (g ∘ h)) a t y → j x = y) ∧
      ∀ {n} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env L n,
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) ρ p ↔
          lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) (image_env_l j ρ) p := by
  dsimp only
  intro base g ind cover coords increasing cofinal containsA containsNat
  let L := ja_model_l Z A
  let a : L.Domain := ⟨A, sharp_relative_em_real_in_l Z hw real⟩
  let ZL := ja_model_zf_l Z A
  let K := ZF.modelsKP Z
  let KL := ZF.modelsKP ZL
  let e : L.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := ja_full_l Z A
  have ord {x : L.Domain} := KP.kp_ord_image_l KL K e inj full (a := x)
  let w : L.Domain := ⟨ω, ja_member_ordinal_l Z A (hw.isOrdinal K)⟩
  obtain ⟨w', hw', _⟩ := KPi.exists_omega_l (ZF.models_kpi_l ZL)
  have same : w' = w := Subtype.ext (KP.kp_omega_image_eq_l KL K e inj full hw' hw)
  have omegaL : L.IsOmega w := same ▸ hw'
  have cof (x : L.Domain) (ox : L.IsOrdinal x) : ∃ i, L.mem x (g i) :=
    cofinal x.val (ord.mp ox)
  obtain ⟨j, κ, h, elem, oκ, wκ, moved, low, fixBase, points, cofImg, read⟩ :=
    sharp_relative_em_successor_l I indexKP.1 ZL (InvImage.wf e wf) omegaL limit indexKP
      a base g ind cover (fun i => ord.mpr (coords i)) increasing cof
      (containsNat w (Or.inl rfl)) (fun x hx => containsNat x (Or.inr hx))
  have fixedA : j a = a := by
    obtain ⟨b, eq⟩ := containsA
    change base b = a at eq
    exact eq ▸ fixBase b
  have range (x : M.Domain) (ox : M.IsOrdinal x) : ∃ i, M.mem x (j (g i)).val := by
    let t : L.Domain := ⟨x, ja_member_ordinal_l Z A ox⟩
    exact cofImg t (ord.mpr ox)
  refine ⟨j, κ, h, elem, ord.mp oκ, wκ, moved, low, fixedA, points, range, read, ?_⟩
  intro n p cp ρ
  let t : Term (n + 1) := .newest
  let v (i : Fin n) : Term (n + 1) := .bound i.succ
  let q := sharp_named_formula_m p t v
  have cq : q.FreeClosed := sharp_named_formula_closed_l p cp t v rfl (fun _ => rfl)
  have lhs := sharp_named_formula_sat_l ZL.1 p cp a t v (ρ.push a) ρ rfl (fun _ => rfl)
  have rhs := sharp_named_formula_sat_l ZL.1 p cp a t v (image_env_l j (ρ.push a))
    (image_env_l j ρ) fixedA (fun _ => rfl)
  exact lhs.symm.trans ((elem q cq (ρ.push a)).trans rhs)

end YesMetaZFC.SetTheory.InnerModel
