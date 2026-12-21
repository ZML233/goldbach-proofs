import Conjectures.YesMetaSetTheory.StackingFullSupportDelta0Los.FullSupportChoice
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderClosure
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPrincipal

/-! # 全长超幂图与实际求值的有界真值

把源栈中界住有限赋值的传递集合和公式的真值迹一同搬到栈像。
在共同坐标命中真值迹时，用同一坍塌的 Łoś 定理拉回真值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_full_support_seed_delta_l
    {κ lam A B j a E G T F : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A))
    (real : Dj_real_d (ZF.modelsKP Z) κ A lam lam B j A G T F)
    {n : Nat} {φ : Formula 1 n} (dp : φ.IsDelta0) (cp : φ.FreeClosed)
    {ξ : M.Domain} (ξlam : M.mem ξ lam) (f g : Fin n → M.Domain)
    (fg : ∀ r, M.mem (f r) G) (images : ∀ r, Rd_entry_d (f r) (g r) j)
    (ρ σ : Env M n) (collapsed : ∀ r, Dj_realize_d F (f r) ξ (ρ.bound r))
    (evaluated : ∀ r, Rd_entry_d ξ (σ.bound r) (g r)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  have frame := map.frame_l Z oa lev
  have choice := stacking_jensen_representative_choice_l Z oa lev pool
  obtain_dep ⟨C, cA, trC, _, contained, bound⟩ :=
    dj_coord_enclosure_l Z oa lev pool.index f (fun r => ((pool.read _).mp (fg r)).2)
  obtain_dep ⟨C', _, cc'⟩ := map.inject.1.2.2 C cA
  have trC' : M.TransitiveSet C' := by
    let env (X : M.Domain) : Env M 1 := ⟨fun _ => X, fun _ => X⟩
    have h := map.delta (φ := Formula.isTransitive (.newest : Term 1))
      (Formula.isTransitive_delta0 _) (Formula.isTransitive_freeClosed _ rfl)
      (env C) (env C') (fun _ => .inl cc')
    exact (Formula.satisfies_isTransitive_iff ..).mp
      (h.mp ((Formula.satisfies_isTransitive_iff ..).mpr trC))
  have contained' (r : Fin n) : M.mem (g r) C' := by
    let env (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
    have h := map.delta (φ := .mem .newest (.bound 1)) (.mem ..)
      (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed])
      (env (f r) C) (env (g r) C') (Fin.cases (.inl (images r)) (fun _ => .inl cc'))
    exact (Formula.satisfies_mem_iff ..).mp (h.mp ((Formula.satisfies_mem_iff ..).mpr (contained r)))
  let η : Env M (n+1) := ⟨Fin.cases C f, fun _ => κ⟩
  let η' : Env M (n+1) := ⟨Fin.cases C' g, fun _ => lam⟩
  have reflect {ψ : Formula 1 n} (d : ψ.IsDelta0) (c : ψ.FreeClosed)
      (truth : Formula.satisfies σ ψ) : Formula.satisfies ρ ψ := by
    obtain_dep ⟨schema, read⟩ := dj_point_schema_l (ZF.modelsKP Z) ψ d c
    obtain_dep ⟨U, U', uu', source, target⟩ :=
      frame.separate_l Z map.move schema η η' (Fin.cases cc' images)
    have point : Dj_point_d g ψ ξ :=
      ⟨σ.bound, evaluated, (Formula.closed_env_l ψ c
        (ρ := σ) (η := (⟨σ.bound, fun _ => ξ⟩ : Env M n)) rfl).mp truth⟩
    have ix : M.mem ξ U' := (target ξ).mpr ⟨ξlam,
      (read η' ξ (fun r v hv => (rd_entry_transitive_l trC' (contained' r) hv).2)).mpr point⟩
    have hit : Dj_at_seed_d j ξ (Dj_point_d f ψ) :=
      ⟨U, U', uu', ix, fun i hi => (read η i (fun r v hv => bound i v r hv)).mp ((source i).mp hi).2⟩
    have agreement := real.los_l Z choice d c ξ ξlam f fg ρ collapsed
    obtain_dep ⟨i, sat, agree⟩ := frame.realize_l Z hit agreement
    obtain_dep ⟨w, rows, yes⟩ := sat
    exact (agree w rows).mp yes
  refine ⟨?_, reflect dp cp⟩
  intro sat
  apply Classical.byContradiction
  intro no
  exact ((Formula.satisfies_neg_iff ..).mp (reflect (.neg dp) cp
    ((Formula.satisfies_neg_iff ..).mpr no))) sat

/-- 对构造全长超幂时取得的 p 与 h，源栈、坍塌和栈像两条腿均保持并反映
    纯隶属语言的有界真值。h 上的任意有限赋值由原坍塌收集到同一坐标。 -/
theoremₛ stacking_full_support_elementary_l
    {κ lam A B j a E G D V R T F p h : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A))
    (real : Dj_real_d (ZF.modelsKP Z) κ A lam lam B j A G T F) (collapse : Wc_map_d D R T F)
    (main : Dj_principal_d κ lam A G T F p)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h T B)
    (factor : ∀ x y, Rd_entry_d x y h ↔ ∃ t, M.mem t D ∧ Rd_entry_d t x F ∧ Rd_entry_d t y V)
    (eval : ∀ t x, Rd_entry_d t x V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧ KPair_d M t f ξ ∧
      ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ x g) :
    (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
      (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) p) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) ∧
    (∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
      (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) h) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) := by
  constructor
  · intro n φ dp cp ρ σ rows
    exact real.principal_delta_l Z main (stacking_jensen_representative_choice_l Z oa lev pool) dp cp ρ σ rows
  · intro n φ dp cp ρ σ rows
    obtain_dep ⟨ξ, ξlam, f, fg, collapsed⟩ :=
      real.common_l Z ρ.bound (fun i => inj.1.input_mem_of_pairMember (rows i))
    have image (i : Fin n) : ∃ g, Rd_entry_d (f i) g j ∧ Rd_entry_d ξ (σ.bound i) g := by
      obtain_dep ⟨t, tag, tx⟩ := collapsed i
      obtain ⟨fFn, fA⟩ := (pool.read (f i)).mp (fg i)
      obtain_dep ⟨g, _, jg⟩ := map.inject.1.2.2 (f i) fA
      obtain_dep ⟨y, _, gy⟩ := (map.function_image_l Z jg fFn).2.1 ξ ξlam
      have ty := (eval t y).mpr ⟨f i, fg i, ξ, ξlam, tag, g, jg, gy⟩
      have edge := (factor (ρ.bound i) y).mpr ⟨t, (collapse.function.bound_l tx).1, tx, ty⟩
      have eq := inj.1.1.2 (ρ.bound i) y (σ.bound i) edge (rows i)
      exact ⟨g, jg, eq ▸ gy⟩
    obtain_dep ⟨g, rep⟩ := Classical.axiomOfChoice image
    exact stacking_full_support_seed_delta_l Z map oa lev pool real dp cp ξlam f g fg
      (fun i => (rep i).1) ρ σ collapsed (fun i => (rep i).2)

end YesMetaZFC.SetTheory.InnerModel.Stacking
