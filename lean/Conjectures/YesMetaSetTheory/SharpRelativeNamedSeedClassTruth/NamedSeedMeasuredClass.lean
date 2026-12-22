import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedClassTruth.NamedSeedCriticalOrbit
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedMeasuredStages.NamedSeedMeasuredStages

/-! # 原测度的命名码与全类临界序列 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原输入测度直接产生同一窗口的短商和较长商。每个有限命名参数列
    只有一份码集。只要该窗口反射且原短图接入全类移位，码位即可逐行读回。 -/
theorem sharp_lx_named_measured_layer_class_read_l
    {ω B S u₀ κ U μ c X R : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ωX : M.mem ω X)
    (lim : M.IsLimitOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (base : M.MemberSubset B X) (point : M.mem u₀ B)
    (ts : M.TransitiveSet S) (names : ∀ x, x = S ∨ M.mem x S → M.mem x B)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (level : Ja_value_d S κ X) (cut : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    (measure : Nm_measure_d κ U) (below : M.mem μ κ)
    (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω μ) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B μ) :
    let H := la_model_l S (ZF.models_kpi_l Z)
    ∃ (W : SharpSeedMeasuredWindow_m Z ω B S u₀) (D : M.Domain),
      W.height = κ ∧ W.measureSet = U ∧ W.target = X ∧ W.code = c ∧ W.relation = R ∧
      SharpSeedMeasuredBlueprint_d Z W D ∧
      ∀ {m : Nat} (r : Fin m → M.Domain), (∀ i, M.mem (r i) B) →
        ∃ p V, Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) r p ∧ Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p V ∧
          ∀ δ γ, M.IsLimitOrdinal δ → M.mem δ κ → M.IsLimitOrdinal γ → M.mem γ κ →
            M.MemberSubset δ γ →
            ∃ C k E L C' k' E' L', SharpSeedMeasuredStage_d Z W δ C k E L ∧
              SharpSeedMeasuredStage_d Z W γ C' k' E' L' ∧
              (Pe_d (W.toClass_m Z) →
              ∀ (j : H.Domain → H.Domain), Pe_d j →
                (∀ x y : H.Domain, Rd_entry_d x.val y.val k → j x = y) →
                ∀ {n : Nat} (φ : Formula 1 (n + m + 1)), φ.FreeClosed →
                  ∃ b, M.mem b ω ∧ SharpSeedClassBit_d Z W W E E' k k' V b j r φ) := by
  dsimp only
  obtain ⟨W, D, hκ, hU, hX, hc, hR, blueprint, stages⟩ :=
    sharp_seed_named_measured_stages_at_layer_l Z hw standard ωX lim source base point ts names
      native level cut measure below infinite small
  refine ⟨W, D, hκ, hU, hX, hc, hR, blueprint, ?_⟩
  intro m r rb
  obtain ⟨p, params⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) r
  obtain ⟨V, code⟩ := sharp_seed_code_exists_l Z ω D p
  refine ⟨p, V, params, code, fun δ γ oδ δκ oγ γκ sub => ?_⟩
  obtain ⟨C, k, E, L, left⟩ := stages δ oδ δκ
  obtain ⟨C', k', E', L', right⟩ := stages γ oγ γκ
  refine ⟨C, k, E, L, C', k', E', L', left, right, ?_⟩
  intro reflect j elem graph n φ closed
  exact blueprint.read_full_class_l Z left right hw point sub (W.self_extension_l Z hw δ)
    reflect elem graph r rb params code φ closed

/-- 同一个原阶段族同时给出全类初等移位、实际临界轨道和逐位的原项读回。 -/
theorem sharp_lx_named_measured_critical_read_l {ω B S u₀ : M.Domain} {ι : Type v}
    (window : ι → SharpSeedMeasuredWindow_m Z ω B S u₀) (δ C k E L : ι → M.Domain)
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ts : M.TransitiveSet S) (point : M.mem u₀ B)
    (wf : WellFounded M.mem)
    (stage : ∀ i, SharpSeedMeasuredStage_d Z (window i) (δ i) (C i) (k i) (E i) (L i))
    (heightMono : ∀ i q, M.MemberSubset (δ i) (δ q) → M.MemberSubset (window i).height (window q).height)
    (reflects : ∀ i, Pe_d ((window i).toClass_m Z))
    (names : M.Domain → M.Domain)
    (read : ∀ i a x, Rd_entry_d a x (window i).enumeration → x = names a)
    (unbounded : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (δ i))
    (gap : ∃ i s b y, Rd_entry_d s b (E i) ∧ M.mem y b ∧ ¬ ∃ a, Rd_entry_d a y (k i)) :
    let H := la_model_l S (ZF.models_kpi_l Z)
    ∃ (j : H.Domain → H.Domain) (s : Nat → H.Domain), Pe_d j ∧
      (∀ x y : H.Domain, j x = y ↔ ∃ i, Rd_entry_d x.val y.val (k i)) ∧
      (∀ x : H.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      (∀ x : H.Domain, M.mem x.val (s 0).val → j x = x) ∧
      (∀ n, M.IsOrdinal (s n).val) ∧ (∀ n, s (n + 1) = j (s n)) ∧
      (∀ m n, m < n → M.mem (s m).val (s n).val) ∧
      ∀ i q, M.MemberSubset (δ i) (δ q) →
        ∀ D, SharpSeedMeasuredBlueprint_d Z (window i) D →
        ∀ {m : Nat} (r : Fin m → M.Domain), (∀ l, M.mem (r l) B) →
        ∃ p V, Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) r p ∧ Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p V ∧
          ∀ {n : Nat} (φ : Formula 1 (n + m + 1)), φ.FreeClosed →
            ∃ b, M.mem b ω ∧
              SharpSeedClassBit_d Z (window i) (window q) (E i) (E q) (k i) (k q) V b j r φ ∧
              SharpSeedCriticalOrbitTruth_d Z (E i) (k i) V b u₀ ts s r φ := by
  dsimp only
  obtain ⟨j, elem, graph, fixed, moved, bits⟩ := sharp_lx_named_blueprint_class_shift_l Z window
    δ C k E L hw standard ts point stage heightMono reflects names read unbounded gap
  obtain ⟨s, minimal, ord, next, increasing⟩ := sharp_lx_named_critical_sequence_l Z ts wf elem moved
  refine ⟨j, s, elem, graph, fixed, minimal, ord, next, increasing, ?_⟩
  intro i q sub D blue m r rb
  obtain ⟨p, V, params, code, query⟩ := bits i q sub D blue r rb
  refine ⟨p, V, params, code, ?_⟩
  intro n φ closed
  obtain ⟨b, hb, bit⟩ := query φ closed
  exact ⟨b, hb, bit, bit.read_critical_orbit_l Z (stage i) ts elem closed fixed s next⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
