import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.ClassShift

/-! # 原实数种子上的全类移位 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal Descriptive
universe u v
variable {M : Structure.{u}}

/-- 每张实际局部图固定原实数种子，并且源在序数上共尾时，它们的并图定义在
    整个规范 L(ℝ) 上。局部的序数移动在同一张全类图中保留。 -/
theorem sharp_lr_class_shift_l (Z : M.Models ZF) {ω B S : M.Domain}
    (seed : Lr_seed_d Z ω B S)
    {ι : Type v} (C X β g : ι → M.Domain)
    (stage : ∀ i, SharpSeedLayerMap_d Z S (C i) (X i) (β i) (g i))
    (compatible : ∀ i j a b c, Rd_entry_d a b (g i) → Rd_entry_d a c (g j) → b = c)
    (domainCofinal : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (C i))
    (moved : ∃ i a b, M.IsOrdinal a ∧ Rd_entry_d a b (g i) ∧ b ≠ a) :
    let R := lr_model_l Z
    ∃ j : R.Domain → R.Domain, Pe_d j ∧
      (∀ x y : R.Domain, j x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      (∀ x : R.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      (∀ x : R.Domain, M.mem x.val B → j x = x) ∧
      ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  dsimp only
  let L := la_model_l S (ZF.models_kpi_l Z)
  let R := lr_model_l Z
  let l (x : R.Domain) : L.Domain := ⟨x.val, (lr_iff_l Z seed x.val).mp x.property⟩
  let r (x : L.Domain) : R.Domain := ⟨x.val, (lr_iff_l Z seed x.val).mpr x.property⟩
  have el : Pe_d l := by
    have onto : Function.Surjective l := fun x => ⟨r x, Subtype.ext rfl⟩
    intro n φ _ ρ
    exact formula_image_l l onto (fun _ _ => Iff.rfl) φ ρ
  have er : Pe_d r := by
    have onto : Function.Surjective r := fun x => ⟨l x, Subtype.ext rfl⟩
    intro n φ _ ρ
    exact formula_image_l r onto (fun _ _ => Iff.rfl) φ ρ
  obtain ⟨j, ej, read, fixed, a, oa, ha⟩ :=
    sharp_lx_class_shift_l Z seed.1.1 seed.2.1 C X β g stage compatible domainCofinal moved
  let k (x : R.Domain) : R.Domain := r (j (l x))
  have chart (x y : R.Domain) : k x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i) := by
    have eq : k x = y ↔ j (l x) = l y :=
      ⟨fun h => Subtype.ext (congrArg (fun z : R.Domain => z.val) h),
        fun h => Subtype.ext (congrArg (fun z : L.Domain => z.val) h)⟩
    exact eq.trans (read (l x) (l y))
  have fix (x : R.Domain) (h : x.val = S ∨ M.mem x.val S) : k x = x := by
    apply (chart x x).mpr
    exact (read (l x) (l x)).mp (fixed (l x) h)
  refine ⟨k, ?_, chart, fix, fun x hx => fix x (Or.inr (seed.2.1 B seed.2.2.1 x.val hx)), r a, oa, ?_⟩
  · intro n φ closed ρ
    exact (el φ closed ρ).trans ((ej φ closed (image_env_l l ρ)).trans
      (er φ closed (image_env_l j (image_env_l l ρ))))
  · intro same
    have e : l (r a) = a := Subtype.ext rfl
    have h := congrArg (fun z : R.Domain => z.val) same
    change (j (l (r a))).val = a.val at h
    exact ha (Subtype.ext (e ▸ h))

end YesMetaZFC.SetTheory.InnerModel.Relative
