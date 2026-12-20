import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryHullSource

/-! # 严格下降时图 15 的两组源映射

代表先沿 `k⁻¹ ∘ π` 进入坍塌壳，再沿 `τ ∘ k` 进入复制前驱。
低段固定性使这两张图分别与扩张子所属模型的两条映射相容。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 将严格下降处的原源、坍塌壳与复制源接成可直接搬运代表的两条箭头。 -/
theoremₛ it_intermediary_drop_maps_l
    {ω κ κ' κ'' K K' X R Y S N P α β V W
      a b c d π k τ direct σ₀ σ₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hull : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' K' Y S)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a c X N π) (uncollapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b c Y N k)
    (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d N P τ) (range : ∀ x y, Rd_entry_d x y π → ∃ v, Rd_entry_d v y k)
    (hV : M.mem V X) (rank : Vr_d X α V) (limit : M.IsLimitOrdinal α) (κV : M.mem κ V)
    (hW : M.mem W Y) (rankHull : Vr_d Y β W) (limitHull : M.IsLimitOrdinal β) (κ'W : M.mem κ' W)
    (fixed : ∀ x y, M.mem x V → Rd_entry_d x y π → Rd_entry_d y y k)
    (agree : ∀ x y, M.mem x V → Rd_entry_d x y π → Rd_entry_d x y σ₀)
    (fixedHull : ∀ x, M.mem x W → Rd_entry_d x x k)
    (agreeHull : ∀ x y, M.mem x W → Rd_entry_d x y τ → Rd_entry_d x y σ₁)
    (zero : Rd_entry_d κ κ' π) (one : Rd_entry_d κ' κ'' τ)
    (original : It_comp_d π τ direct) :
    ∃ φ ψ, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b X Y φ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d Y P ψ ∧
      It_comp_d φ k π ∧ It_comp_d k τ ψ ∧ It_comp_d φ ψ direct ∧
      Rd_entry_d κ κ' φ ∧ Rd_entry_d κ' κ'' ψ ∧
      Ea_maps_d ω κ X φ σ₀ ∧ Ea_maps_d ω κ' Y ψ σ₁ := by
  obtain ⟨φ, hφ, read, comp, tests⟩ :=
    it_intermediary_hull_source_l Z source left uncollapse range hV rank limit κV fixed agree
  obtain ⟨ψ, hψ, next⟩ := it_comp_elementary_l Z uncollapse right
  refine ⟨φ, ψ, hφ, hψ, comp, next, ?_, (read κ κ').mpr ⟨κ', zero, fixed κ κ' κV zero⟩,
    (next.2 κ' κ'').mpr ⟨κ', fixedHull κ' κ'W, one⟩, tests, ?_⟩
  · refine ⟨original.1, fun x y => (original.2 x y).trans ⟨?_, ?_⟩⟩
    · rintro ⟨z, xz, zy⟩
      obtain ⟨v, xv, vz⟩ := (comp.2 x z).mp xz
      exact ⟨v, xv, (next.2 v y).mpr ⟨z, vz, zy⟩⟩
    · rintro ⟨v, xv, vy⟩
      obtain ⟨z, vz, zy⟩ := (next.2 v y).mp vy
      exact ⟨z, (comp.2 x z).mpr ⟨v, xv, vz⟩, zy⟩
  · intro n D A B hn space hA sub AB
    have low := (hull.rank_agree_l Z hW rankHull limitHull κ'W n D A hn space sub).mpr hA
    obtain ⟨v, Av, vB⟩ := (next.2 A B).mp AB
    have eq := uncollapse.1.1.1.2 A v A Av (fixedHull A low)
    exact agreeHull A B low (eq ▸ vB)

end YesMetaZFC.SetTheory.LargeCardinal
