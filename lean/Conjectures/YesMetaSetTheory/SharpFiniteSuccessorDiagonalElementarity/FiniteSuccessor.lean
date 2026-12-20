import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.CofinalTarget
import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.RelativeRealStep

/-! # 前一层锐锋实数所命名的全类自嵌入

给定带序数临界点的背景嵌入及其成员满、序数共尾的目标回嵌，
前一层的纯公式实数在同一个目标内保持。Jensen 层的像和原像
把复合映射限制在整个相对并类上。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private theorem sharp_successor_real_fixed_l (Z : M.Models ZF)
    (f : M.Domain → N.Domain) (elem : Pe_d f)
    (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y)
    {ω A : M.Domain} (real : M.MemberSubset A ω)
    (fixω : i (f ω) = ω) (fix : ∀ x, M.mem x ω → i (f x) = x) :
    i (f A) = A := by
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => ω), fun _ => A⟩
  let p : Formula 1 2 := Formula.subset .newest (.bound 1)
  have cp : p.FreeClosed := (Formula.subset_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩
  have sub : N.MemberSubset (f A) (f ω) :=
    (Formula.satisfies_subset_iff (image_env_l f ρ) .newest (.bound 1)).mp
      ((elem p cp ρ).mp ((Formula.satisfies_subset_iff ρ .newest (.bound 1)).mpr real))
  have top : M.MemberSubset (i (f A)) ω := by
    have h : M.MemberSubset (i (f A)) (i (f ω)) := KP.kp_sub_image_l i full sub
    simpa only [fixω] using h
  have entry (x : M.Domain) : M.mem x A ↔ M.mem (i (f x)) (i (f A)) := by
    let τ : Env M 2 := ⟨Fin.cases x (fun _ => A), fun _ => x⟩
    let q : Formula 1 2 := .mem .newest (.bound 1)
    have cq : q.FreeClosed := ⟨rfl, rfl⟩
    have moved : M.mem x A ↔ N.mem (f x) (f A) :=
      (Formula.satisfies_mem_iff τ .newest (.bound 1)).symm.trans
        ((elem q cq τ).trans (Formula.satisfies_mem_iff (image_env_l f τ) .newest (.bound 1)))
    exact moved.trans (KP.kp_mem_image_l i inj full).symm
  apply Z.1.eq_of_same_members
  intro x
  exact ⟨fun hx => (entry x).mpr (by simpa only [fix x (top x hx)] using hx),
    fun hx => by simpa only [fix x (real x hx)] using (entry x).mp hx⟩

private theorem sharp_successor_real_in_class_l (Z : M.Models ZF) {ω A : M.Domain}
    (hw : M.IsOmega ω) (real : M.MemberSubset A ω) :
    Ja_member_d A A := by
  let K := ZF.models_kpi_l Z
  obtain ⟨s, os, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z))
  obtain ⟨X, lev⟩ := ja_value_exists_l K A s
  have wX := ja_value_ordinals_l K os lev ω next.predecessor_mem
  exact ⟨s, X, os, lev, sharp_predicate_real_mem_l Z os lev wX real⟩

/-- 以上一步锐锋实数为命名谓词，把给定的背景移位限制到整个相对内模型。
    原临界点和原实数码都在同一相对模型中读回。 -/
theoremₛ Sharp_pure_real_d.successor_embedding_l (Z : M.Models ZF)
    {ω C R H A κ : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω C R H A)
    (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (wκ : M.mem ω κ)
    (f : M.Domain → N.Domain) (W : N.Models ZF) (elem : Pe_d f)
    (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ b, M.mem a (i b))
    (move : M.mem κ (i (f κ))) (fixed : ∀ x, M.mem x κ → i (f x) = x) :
    ∃ (j : (ja_model_l Z A).Domain → (ja_model_l Z A).Domain)
      (γ a : (ja_model_l Z A).Domain),
      Pe_d j ∧ (∀ x, (j x).val = i (f x.val)) ∧
      γ.val = κ ∧ M.mem γ.val (j γ).val ∧ j γ ≠ γ ∧
      (∀ x, M.mem x.val γ.val → j x = x) ∧
      a.val = A ∧ j a = a ∧
      (∀ x : (ja_model_l Z A).Domain, M.mem x.val a.val ↔ M.mem x.val ω ∧
        Sharp_pure_bit_d (kp_pair_l (ZF.modelsKP Z)) ω C R H x.val) ∧
      ∀ {n} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env (ja_model_l Z A) n,
        lp_expanded_satisfies_l (fun x : (ja_model_l Z A).Domain => M.mem x.val A) ρ p ↔
          lp_expanded_satisfies_l (fun x : (ja_model_l Z A).Domain => M.mem x.val A) (image_env_l j ρ) p := by
  let L := ja_model_l Z A
  have real : M.MemberSubset A ω := fun x h => ((code x).mp h).1
  have fixA := sharp_successor_real_fixed_l Z f elem i inj full real (fixed ω wκ)
    (fun x hx => fixed x (ok.transitive ω wκ x hx))
  obtain ⟨g, eg, readG⟩ := sharp_ja_elementary_l Z W f elem A
  obtain ⟨k, ek, _, readK⟩ :=
    sharp_ja_cofinal_inclusion_l Z W i inj full cofinal (A := f A) (B := A) fixA
  let j (x : L.Domain) : L.Domain := k (g x)
  have ej : Pe_d j := by
    intro n p cp ρ
    exact (eg p cp ρ).trans (ek p cp (image_env_l g ρ))
  have read (x : L.Domain) : (j x).val = i (f x.val) :=
    (readK (g x)).trans (congrArg i (readG x))
  let γ : L.Domain := ⟨κ, ja_member_ordinal_l Z A ok⟩
  let a : L.Domain := ⟨A, sharp_successor_real_in_class_l Z hw real⟩
  have shift : M.mem γ.val (j γ).val := by
    rw [read γ]
    exact move
  have ne : j γ ≠ γ := by
    intro same
    exact KP.mem_irrefl_d (ZF.modelsKP Z) γ.val (by simpa only [same] using shift)
  have keep (x : L.Domain) (hx : M.mem x.val γ.val) : j x = x :=
    Subtype.ext ((read x).trans (fixed x.val hx))
  have keepA : j a = a := Subtype.ext ((read a).trans fixA)
  refine ⟨j, γ, a, ej, read, rfl, shift, ne, keep, rfl, keepA, fun x => code x.val, ?_⟩
  intro n p cp ρ
  let t : Term (n + 1) := .newest
  let w (i : Fin n) : Term (n + 1) := .bound i.succ
  let q := sharp_named_formula_m p t w
  have cq : q.FreeClosed := sharp_named_formula_closed_l p cp t w rfl (fun _ => rfl)
  have ext : Extensional L := (ja_model_zf_l Z A).1
  have source := sharp_named_formula_sat_l ext p cp a t w (ρ.push a) ρ rfl (fun _ => rfl)
  have target := sharp_named_formula_sat_l ext p cp a t w (image_env_l j (ρ.push a))
    (image_env_l j ρ) keepA (fun _ => rfl)
  exact source.symm.trans ((ej q cq (ρ.push a)).trans target)

end YesMetaZFC.SetTheory.InnerModel
