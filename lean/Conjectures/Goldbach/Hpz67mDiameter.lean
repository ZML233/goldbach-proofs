import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma pos_div_of_mul_pos {a b : ℚ} (h : 0 < a * b) : 0 < b / a := by
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact lt_irrefl 0 h
  have heq : b / a = (a * b) / (a ^ 2) := by
    field_simp [ha]
  rw [heq]
  exact div_pos h (sq_pos_of_ne_zero ha)

private lemma exists_small_kernel (m : ℕ) (S : Finset ℚ) (F : Fin m → ℚ → ℚ) :
    ∀ t : ℕ, ∀ u : ℚ → ℚ,
      (S.filter (fun x => u x ≠ 0)).card = t →
      (S.filter (fun x => u x ≠ 0)).Nonempty →
      (∀ i, (∑ x ∈ S, u x * F i x) = 0) →
      ∃ v : ℚ → ℚ,
        (∀ i, (∑ x ∈ S, v x * F i x) = 0) ∧
        (∀ x ∈ S, v x ≠ 0 → 0 < v x * u x) ∧
        0 < (S.filter (fun x => v x ≠ 0)).card ∧
        (S.filter (fun x => v x ≠ 0)).card ≤ m + 1 := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro u ht hUne hu_ker
    set U : Finset ℚ := S.filter (fun x => u x ≠ 0)
    by_cases hle : U.card ≤ m + 1
    · refine ⟨u, hu_ker, ?_, Finset.card_pos.mpr hUne, hle⟩
      intro x _ hne
      exact mul_self_pos.mpr hne
    have hgt : m + 1 < U.card := Nat.lt_of_not_ge hle
    obtain ⟨x₀, hx₀U⟩ := hUne
    set U' : Finset ℚ := U.erase x₀
    have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem hx₀U
    have hU'gt : m < U'.card := by omega
    have hU'subU : U' ⊆ U := Finset.erase_subset x₀ U
    have hUsubS : U ⊆ S := Finset.filter_subset _ S
    have hU'subS : U' ⊆ S := Finset.Subset.trans hU'subU hUsubS
    let L : ({x : ℚ // x ∈ U'} → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
      { toFun := fun d i => ∑ x ∈ U'.attach, d x * F i x.1
        map_add' := fun d₁ d₂ => by
          ext i
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r d => by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hker0 : Module.finrank ℚ (LinearMap.ker L) = 0 := by rw [hbot]; simp
      have hrange_le : Module.finrank ℚ (LinearMap.range L) ≤
          Module.finrank ℚ (Fin m → ℚ) := Submodule.finrank_le _
      have hfU' : Module.finrank ℚ ({x : ℚ // x ∈ U'} → ℚ) = U'.card := by
        rw [Module.finrank_pi, Fintype.card_coe]
      have hfm : Module.finrank ℚ (Fin m → ℚ) = m := by
        rw [Module.finrank_pi, Fintype.card_fin]
      omega
    obtain ⟨d₀, hd₀_ker, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let d1 : ℚ → ℚ := fun x => if h : x ∈ U' then d₀ ⟨x, h⟩ else 0
    have hd1_ker : ∀ i, (∑ x ∈ S, d1 x * F i x) = 0 := by
      intro i
      have h1 : (∑ x ∈ S, d1 x * F i x) = ∑ x ∈ U', d1 x * F i x := by
        symm
        apply Finset.sum_subset hU'subS
        intro x _ hxnot
        dsimp only [d1]
        simp only [hxnot, ↓reduceDIte, zero_mul]
      rw [h1]
      have h2 : (∑ x ∈ U', d1 x * F i x) = ∑ x ∈ U'.attach, d₀ x * F i x.1 := by
        rw [← Finset.sum_attach U' (fun x => d1 x * F i x)]
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [d1]
        simp only [x.2, ↓reduceDIte]
      rw [h2]
      have hL0 : L d₀ = 0 := LinearMap.mem_ker.mp hd₀_ker
      exact congrFun hL0 i
    have hd1_nz : ∃ x₁ ∈ U', d1 x₁ ≠ 0 := by
      by_contra hall
      apply hd₀_ne
      funext x
      by_contra hne
      apply hall
      refine ⟨x.1, x.2, ?_⟩
      dsimp only [d1]
      simp only [x.2, ↓reduceDIte]
      exact hne
    obtain ⟨x₁, hx₁U', hd1_x₁_ne⟩ := hd1_nz
    have hu_x₁_ne : u x₁ ≠ 0 := (Finset.mem_filter.mp (hU'subU hx₁U')).2
    let d : ℚ → ℚ := if 0 < d1 x₁ * u x₁ then d1 else fun x => -d1 x
    have hd_ker : ∀ i, (∑ x ∈ S, d x * F i x) = 0 := by
      intro i
      dsimp only [d]
      split_ifs
      · exact hd1_ker i
      · simp_rw [neg_mul, Finset.sum_neg_distrib, hd1_ker i, neg_zero]
    have hd_out : ∀ x, x ∉ U' → d x = 0 := by
      intro x hxnot
      have h0 : d1 x = 0 := by dsimp only [d1]; simp only [hxnot, ↓reduceDIte]
      dsimp only [d]
      split_ifs
      · exact h0
      · simp [h0]
    have hd_x₁_pos : 0 < d x₁ * u x₁ := by
      dsimp only [d]
      split_ifs with hpos
      · exact hpos
      · have hne : d1 x₁ * u x₁ ≠ 0 := mul_ne_zero hd1_x₁_ne hu_x₁_ne
        have hlt : d1 x₁ * u x₁ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
        linarith
    set P : Finset ℚ := U'.filter (fun x => 0 < d x * u x)
    have hPne : P.Nonempty := ⟨x₁, Finset.mem_filter.mpr ⟨hx₁U', hd_x₁_pos⟩⟩
    obtain ⟨xstar, hxstarP, hxstar_min⟩ := Finset.exists_min_image P (fun x => u x / d x) hPne
    have hxstar_pos : 0 < d xstar * u xstar := (Finset.mem_filter.mp hxstarP).2
    have hdxstar_ne : d xstar ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hxstar_pos
      exact lt_irrefl 0 hxstar_pos
    set c : ℚ := u xstar / d xstar
    have hc_pos : 0 < c := pos_div_of_mul_pos hxstar_pos
    let u' : ℚ → ℚ := fun x => u x - c * d x
    have hu'_ker : ∀ i, (∑ x ∈ S, u' x * F i x) = 0 := by
      intro i
      dsimp only [u']
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hu_ker i, hd_ker i]
      ring
    have hu'_sign : ∀ x ∈ S, u' x ≠ 0 → 0 < u' x * u x := by
      intro x hxS hne'
      by_cases hxU : x ∈ U
      · have hux_ne : u x ≠ 0 := (Finset.mem_filter.mp hxU).2
        by_cases hxU' : x ∈ U'
        · by_cases hxP : x ∈ P
          · have hpos : 0 < d x * u x := (Finset.mem_filter.mp hxP).2
            have hdx_ne : d x ≠ 0 := by
              intro h0
              rw [h0, zero_mul] at hpos
              exact lt_irrefl 0 hpos
            have hcle : c ≤ u x / d x := hxstar_min x hxP
            have hnn : 0 ≤ u' x * u x := by
              have hid : u' x * u x = (d x * u x) * (u x / d x - c) := by
                dsimp only [u']
                field_simp [hdx_ne]
              rw [hid]
              exact mul_nonneg hpos.le (by linarith)
            exact lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero hne' hux_ne))
          · have hle0 : d x * u x ≤ 0 := by
              by_contra hgt0
              exact hxP (Finset.mem_filter.mpr ⟨hxU', lt_of_not_ge hgt0⟩)
            have h1 : 0 < u x * u x := mul_self_pos.mpr hux_ne
            have h2 : c * (d x * u x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le hle0
            have hid : u' x * u x = u x * u x - c * (d x * u x) := by dsimp only [u']; ring
            linarith
        · have hd0 : d x = 0 := hd_out x hxU'
          have heq : u' x = u x := by dsimp only [u']; rw [hd0]; ring
          rw [heq]
          exact mul_self_pos.mpr hux_ne
      · have hu0 : u x = 0 := by
          by_contra hne
          exact hxU (Finset.mem_filter.mpr ⟨hxS, hne⟩)
        have hxnotU' : x ∉ U' := fun h => hxU (hU'subU h)
        have hd0 : d x = 0 := hd_out x hxnotU'
        have heq : u' x = 0 := by dsimp only [u']; rw [hu0, hd0]; ring
        exact False.elim (hne' heq)
    have hu'_xstar : u' xstar = 0 := by
      dsimp only [u', c]
      rw [div_mul_cancel₀ _ hdxstar_ne, sub_self]
    have hxstarU : xstar ∈ U := hU'subU (Finset.mem_filter.mp hxstarP).1
    have hsub_erase : S.filter (fun x => u' x ≠ 0) ⊆ U.erase xstar := by
      intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hne' : u' x ≠ 0 := (Finset.mem_filter.mp hx).2
      have hpos : 0 < u' x * u x := hu'_sign x hxS hne'
      have hux_ne : u x ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hne_star : x ≠ xstar := by
        intro heq
        rw [heq] at hne'
        exact hne' hu'_xstar
      exact Finset.mem_erase.mpr ⟨hne_star, Finset.mem_filter.mpr ⟨hxS, hux_ne⟩⟩
    have hcard_lt : (S.filter (fun x => u' x ≠ 0)).card < t := by
      have h1 : (S.filter (fun x => u' x ≠ 0)).card ≤ (U.erase xstar).card :=
        Finset.card_le_card hsub_erase
      have h2 : (U.erase xstar).card = U.card - 1 := Finset.card_erase_of_mem hxstarU
      omega
    have hu'_ne : (S.filter (fun x => u' x ≠ 0)).Nonempty := by
      refine ⟨x₀, Finset.mem_filter.mpr ⟨hUsubS hx₀U, ?_⟩⟩
      have hd0 : d x₀ = 0 := hd_out x₀ (Finset.notMem_erase x₀ U)
      have heq : u' x₀ = u x₀ := by dsimp only [u']; rw [hd0]; ring
      rw [heq]
      exact (Finset.mem_filter.mp hx₀U).2
    obtain ⟨v, hv_ker, hv_sign, hv_pos, hv_le⟩ :=
      ih (S.filter (fun x => u' x ≠ 0)).card hcard_lt u' rfl hu'_ne hu'_ker
    refine ⟨v, hv_ker, ?_, hv_pos, hv_le⟩
    intro x hxS hvx_ne
    have h1 : 0 < v x * u' x := hv_sign x hxS hvx_ne
    have hu'x_ne : u' x ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact lt_irrefl 0 h1
    have h2 : 0 < u' x * u x := hu'_sign x hxS hu'x_ne
    have hprod : 0 < (v x * u x) * (u' x ^ 2) := by
      have hid : (v x * u x) * (u' x ^ 2) = (v x * u' x) * (u' x * u x) := by ring
      rw [hid]
      exact mul_pos h1 h2
    exact pos_of_mul_pos_left hprod (sq_nonneg (u' x))

private lemma decompose_aux (m : ℕ) (S : Finset ℚ) (F : Fin m → ℚ → ℚ) :
    ∀ t : ℕ, ∀ w : ℚ → ℚ,
      (S.filter (fun x => w x ≠ 0)).card = t →
      (∀ i, (∑ x ∈ S, w x * F i x) = 0) →
      ∃ (k : ℕ) (v : Fin k → ℚ → ℚ), k ≤ t ∧
        (∀ x ∈ S, (∑ j, v j x) = w x) ∧
        ∀ j, (∀ i, (∑ x ∈ S, v j x * F i x) = 0) ∧
          (∀ x ∈ S, v j x ≠ 0 → 0 < v j x * w x) ∧
          0 < (S.filter (fun x => v j x ≠ 0)).card ∧
          (S.filter (fun x => v j x ≠ 0)).card ≤ m + 1 := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro w ht hw_ker
    set W : Finset ℚ := S.filter (fun x => w x ≠ 0)
    by_cases hW0 : W.card = 0
    · refine ⟨0, Fin.elim0, by omega, ?_, fun j => Fin.elim0 j⟩
      intro x hxS
      have hwx0 : w x = 0 := by
        by_contra hne
        have hmem : x ∈ W := Finset.mem_filter.mpr ⟨hxS, hne⟩
        have hpos : 0 < W.card := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      simp [hwx0]
    have hWne : W.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hW0)
    obtain ⟨v₀, hv₀_ker, hv₀_sign, hv₀_pos, hv₀_le⟩ :=
      exists_small_kernel m S F W.card w rfl hWne hw_ker
    set U0 : Finset ℚ := S.filter (fun x => v₀ x ≠ 0)
    have hU0ne : U0.Nonempty := Finset.card_pos.mp hv₀_pos
    obtain ⟨xstar, hxstarU0, hxstar_min⟩ := Finset.exists_min_image U0 (fun x => w x / v₀ x) hU0ne
    have hxstarS : xstar ∈ S := (Finset.mem_filter.mp hxstarU0).1
    have hv₀_star_ne : v₀ xstar ≠ 0 := (Finset.mem_filter.mp hxstarU0).2
    have hstar_pos : 0 < v₀ xstar * w xstar := hv₀_sign xstar hxstarS hv₀_star_ne
    set c : ℚ := w xstar / v₀ xstar
    have hc_pos : 0 < c := pos_div_of_mul_pos hstar_pos
    let v₁ : ℚ → ℚ := fun x => c * v₀ x
    let w' : ℚ → ℚ := fun x => w x - v₁ x
    have hv₁_ker : ∀ i, (∑ x ∈ S, v₁ x * F i x) = 0 := by
      intro i
      dsimp only [v₁]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hv₀_ker i, mul_zero]
    have hv₁_supp : S.filter (fun x => v₁ x ≠ 0) = U0 := by
      ext x
      simp only [Finset.mem_filter, U0, v₁]
      constructor
      · rintro ⟨hxS, hne⟩
        exact ⟨hxS, right_ne_zero_of_mul hne⟩
      · rintro ⟨hxS, hne⟩
        exact ⟨hxS, mul_ne_zero hc_pos.ne' hne⟩
    have hv₁_sign : ∀ x ∈ S, v₁ x ≠ 0 → 0 < v₁ x * w x := by
      intro x hxS hne
      have hv₀ne : v₀ x ≠ 0 := right_ne_zero_of_mul hne
      have hpos : 0 < v₀ x * w x := hv₀_sign x hxS hv₀ne
      dsimp only [v₁]
      rw [mul_assoc]
      exact mul_pos hc_pos hpos
    have hw'_ker : ∀ i, (∑ x ∈ S, w' x * F i x) = 0 := by
      intro i
      dsimp only [w']
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hw_ker i, hv₁_ker i, sub_self]
    have hw'_sign : ∀ x ∈ S, w' x ≠ 0 → 0 < w' x * w x := by
      intro x hxS hne'
      by_cases hxU0 : x ∈ U0
      · have hv₀ne : v₀ x ≠ 0 := (Finset.mem_filter.mp hxU0).2
        have hpos : 0 < v₀ x * w x := hv₀_sign x hxS hv₀ne
        have hwx_ne : w x ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        have hcle : c ≤ w x / v₀ x := hxstar_min x hxU0
        have hnn : 0 ≤ w' x * w x := by
          have hid : w' x * w x = (v₀ x * w x) * (w x / v₀ x - c) := by
            dsimp only [w', v₁]
            field_simp [hv₀ne]
          rw [hid]
          exact mul_nonneg hpos.le (by linarith)
        exact lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero hne' hwx_ne))
      · have hv₀0 : v₀ x = 0 := by
          by_contra hne
          exact hxU0 (Finset.mem_filter.mpr ⟨hxS, hne⟩)
        have heq : w' x = w x := by dsimp only [w', v₁]; rw [hv₀0]; ring
        rw [heq]
        rw [heq] at hne'
        exact mul_self_pos.mpr hne'
    have hw'_star : w' xstar = 0 := by
      dsimp only [w', v₁, c]
      rw [div_mul_cancel₀ _ hv₀_star_ne, sub_self]
    have hxstarW : xstar ∈ W := by
      refine Finset.mem_filter.mpr ⟨hxstarS, ?_⟩
      intro h0
      rw [h0, mul_zero] at hstar_pos
      exact lt_irrefl 0 hstar_pos
    have hsub_erase : S.filter (fun x => w' x ≠ 0) ⊆ W.erase xstar := by
      intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hne' : w' x ≠ 0 := (Finset.mem_filter.mp hx).2
      have hpos : 0 < w' x * w x := hw'_sign x hxS hne'
      have hwx_ne : w x ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hne_star : x ≠ xstar := by
        intro heq
        rw [heq] at hne'
        exact hne' hw'_star
      exact Finset.mem_erase.mpr ⟨hne_star, Finset.mem_filter.mpr ⟨hxS, hwx_ne⟩⟩
    have hcard_lt : (S.filter (fun x => w' x ≠ 0)).card < t := by
      have h1 : (S.filter (fun x => w' x ≠ 0)).card ≤ (W.erase xstar).card :=
        Finset.card_le_card hsub_erase
      have h2 : (W.erase xstar).card = W.card - 1 := Finset.card_erase_of_mem hxstarW
      omega
    obtain ⟨k', v', hk'_le, hv'_sum, hv'_props⟩ :=
      ih (S.filter (fun x => w' x ≠ 0)).card hcard_lt w' rfl hw'_ker
    refine ⟨k' + 1, Fin.cons v₁ v', by omega, ?_, ?_⟩
    · intro x hxS
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hv'_sum x hxS]
      dsimp only [w']
      ring
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cons_zero]
        refine ⟨hv₁_ker, hv₁_sign, ?_, ?_⟩
        · rw [hv₁_supp]; exact hv₀_pos
        · rw [hv₁_supp]; exact hv₀_le
      · intro j'
        simp only [Fin.cons_succ]
        rcases hv'_props j' with ⟨hker', hsign', hpos', hle'⟩
        refine ⟨hker', ?_, hpos', hle'⟩
        intro x hxS hne
        have h1 : 0 < v' j' x * w' x := hsign' x hxS hne
        have hw'x_ne : w' x ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at h1
          exact lt_irrefl 0 h1
        have h2 : 0 < w' x * w x := hw'_sign x hxS hw'x_ne
        have hprod : 0 < (v' j' x * w x) * (w' x ^ 2) := by
          have hid : (v' j' x * w x) * (w' x ^ 2) = (v' j' x * w' x) * (w' x * w x) := by ring
          rw [hid]
          exact mul_pos h1 h2
        exact pos_of_mul_pos_left hprod (sq_nonneg (w' x))

private lemma prod_sub_ne_zero (U : Finset ℚ) (x : ℚ) (hx : x ∉ U) :
    (∏ y ∈ U, (x - y)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro y hy
  exact sub_ne_zero.mpr (fun heq => hx (heq ▸ hy))

private lemma lagrange_sum_one_zero :
    ∀ k : ℕ, ∀ T : Finset ℚ, T.card = k → 2 ≤ k →
      (∑ x ∈ T, (1 : ℚ) / (∏ y ∈ T.erase x, (x - y))) = 0 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hTk hk2
    by_cases hk2_eq : k = 2
    · have h2 : T.card = 2 := by omega
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      have hba : b ≠ a := hab.symm
      have he1 : ({a, b} : Finset ℚ).erase a = {b} := by
        ext y; simp [hab]
      have he2 : ({a, b} : Finset ℚ).erase b = {a} := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hnb, rfl | rfl⟩
          · rfl
          · exact False.elim (hnb rfl)
        · rintro rfl
          exact ⟨hab, Or.inl rfl⟩
      rw [Finset.sum_pair hab, he1, he2, Finset.prod_singleton, Finset.prod_singleton]
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hne' : b - a ≠ 0 := sub_ne_zero.mpr hba
      field_simp [hne, hne']
      ring
    have hk3 : 3 ≤ k := by omega
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haT⟩ := hTne
    have hTa_ne : (T.erase a).Nonempty := by
      have hc : (T.erase a).card = T.card - 1 := Finset.card_erase_of_mem haT
      exact Finset.card_pos.mp (by omega)
    obtain ⟨b, hbTa⟩ := hTa_ne
    have hab : a ≠ b := (Finset.mem_erase.mp hbTa).1.symm
    have hbT : b ∈ T := Finset.mem_of_mem_erase hbTa
    set Ta := T.erase a
    set Tb := T.erase b
    have hTa_card : Ta.card = T.card - 1 := Finset.card_erase_of_mem haT
    have hTb_card : Tb.card = T.card - 1 := Finset.card_erase_of_mem hbT
    have hTa_zero : (∑ x ∈ Ta, (1 : ℚ) / (∏ y ∈ Ta.erase x, (x - y))) = 0 := by
      apply ih Ta.card (by omega) Ta rfl (by omega)
    have hTb_zero : (∑ x ∈ Tb, (1 : ℚ) / (∏ y ∈ Tb.erase x, (x - y))) = 0 := by
      apply ih Tb.card (by omega) Tb rfl (by omega)
    have hscale :
        (a - b) * (∑ x ∈ T, (1 : ℚ) / (∏ y ∈ T.erase x, (x - y))) =
          (∑ x ∈ Tb, (1 : ℚ) / (∏ y ∈ Tb.erase x, (x - y))) -
          (∑ x ∈ Ta, (1 : ℚ) / (∏ y ∈ Ta.erase x, (x - y))) := by
      set R := Ta.erase b
      have haTb : a ∈ Tb := Finset.mem_erase.mpr ⟨hab, haT⟩
      have hTb_erase_a : Tb.erase a = R := Finset.erase_right_comm
      have hTa_erase_b : Ta.erase b = R := rfl
      have hsumT :
          (∑ x ∈ T, (1 : ℚ) / (∏ y ∈ T.erase x, (x - y))) =
            (1 : ℚ) / (∏ y ∈ T.erase a, (a - y)) +
            (1 : ℚ) / (∏ y ∈ T.erase b, (b - y)) +
            ∑ x ∈ R, (1 : ℚ) / (∏ y ∈ T.erase x, (x - y)) := by
        rw [← Finset.add_sum_erase T _ haT, ← Finset.add_sum_erase Ta _ hbTa]
        ring
      have hsumTb :
          (∑ x ∈ Tb, (1 : ℚ) / (∏ y ∈ Tb.erase x, (x - y))) =
            (1 : ℚ) / (∏ y ∈ R, (a - y)) +
            ∑ x ∈ R, (1 : ℚ) / (∏ y ∈ Tb.erase x, (x - y)) := by
        rw [← Finset.add_sum_erase Tb _ haTb, hTb_erase_a]
      have hsumTa :
          (∑ x ∈ Ta, (1 : ℚ) / (∏ y ∈ Ta.erase x, (x - y))) =
            (1 : ℚ) / (∏ y ∈ R, (b - y)) +
            ∑ x ∈ R, (1 : ℚ) / (∏ y ∈ Ta.erase x, (x - y)) := by
        rw [← Finset.add_sum_erase Ta _ hbTa, hTa_erase_b]
      have hterm_a : (a - b) * ((1 : ℚ) / (∏ y ∈ T.erase a, (a - y))) =
          (1 : ℚ) / (∏ y ∈ R, (a - y)) := by
        have hprod : (∏ y ∈ T.erase a, (a - y)) = (a - b) * ∏ y ∈ R, (a - y) := by
          exact (Finset.mul_prod_erase Ta (fun y => a - y) hbTa).symm
        rw [hprod]
        have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
        have h2 : (∏ y ∈ R, (a - y)) ≠ 0 :=
          prod_sub_ne_zero R a (fun h => (Finset.notMem_erase a T) (Finset.mem_of_mem_erase h))
        field_simp [h1, h2]
      have hterm_b : (a - b) * ((1 : ℚ) / (∏ y ∈ T.erase b, (b - y))) =
          -((1 : ℚ) / (∏ y ∈ R, (b - y))) := by
        have hprod : (∏ y ∈ T.erase b, (b - y)) = (b - a) * ∏ y ∈ R, (b - y) := by
          have h := (Finset.mul_prod_erase Tb (fun y => b - y) haTb).symm
          rw [hTb_erase_a] at h
          exact h
        rw [hprod]
        have h1 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        have h2 : (∏ y ∈ R, (b - y)) ≠ 0 :=
          prod_sub_ne_zero R b (Finset.notMem_erase b Ta)
        field_simp [h1, h2]
        ring
      have hterm_R :
          (a - b) * (∑ x ∈ R, (1 : ℚ) / (∏ y ∈ T.erase x, (x - y))) =
            (∑ x ∈ R, (1 : ℚ) / (∏ y ∈ Tb.erase x, (x - y))) -
            (∑ x ∈ R, (1 : ℚ) / (∏ y ∈ Ta.erase x, (x - y))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x hxR
        have hxTa : x ∈ Ta := Finset.mem_of_mem_erase hxR
        have hxb : x ≠ b := (Finset.mem_erase.mp hxR).1
        have hxa : x ≠ a := (Finset.mem_erase.mp hxTa).1
        have haTx : a ∈ T.erase x := Finset.mem_erase.mpr ⟨hxa.symm, haT⟩
        have hbTx : b ∈ T.erase x := Finset.mem_erase.mpr ⟨hxb.symm, hbT⟩
        have hbTxa : b ∈ (T.erase x).erase a := Finset.mem_erase.mpr ⟨hab.symm, hbTx⟩
        have hcomm_a : (T.erase x).erase a = Ta.erase x := Finset.erase_right_comm
        have hcomm_b : (T.erase x).erase b = Tb.erase x := Finset.erase_right_comm
        have haTxb : a ∈ Tb.erase x := by
          rw [← hcomm_b]
          exact Finset.mem_erase.mpr ⟨hab, haTx⟩
        set Q := (Ta.erase x).erase b
        have hQ_eq : (Tb.erase x).erase a = Q := by
          dsimp only [Q]
          rw [← hcomm_a, ← hcomm_b]
          exact Finset.erase_right_comm
        have hp_Ta : (∏ y ∈ Ta.erase x, (x - y)) = (x - b) * ∏ y ∈ Q, (x - y) := by
          have hb_mem : b ∈ Ta.erase x := by rw [← hcomm_a]; exact hbTxa
          exact (Finset.mul_prod_erase (Ta.erase x) (fun y => x - y) hb_mem).symm
        have hp_Tb : (∏ y ∈ Tb.erase x, (x - y)) = (x - a) * ∏ y ∈ Q, (x - y) := by
          have h := (Finset.mul_prod_erase (Tb.erase x) (fun y => x - y) haTxb).symm
          rw [hQ_eq] at h
          exact h
        have hp_T : (∏ y ∈ T.erase x, (x - y)) = (x - a) * (x - b) * ∏ y ∈ Q, (x - y) := by
          have h1 := (Finset.mul_prod_erase (T.erase x) (fun y => x - y) haTx).symm
          rw [hcomm_a, hp_Ta] at h1
          rw [h1]; ring
        have hxan : x - a ≠ 0 := sub_ne_zero.mpr hxa
        have hxbn : x - b ≠ 0 := sub_ne_zero.mpr hxb
        have hQn : (∏ y ∈ Q, (x - y)) ≠ 0 :=
          prod_sub_ne_zero Q x (fun h => (Finset.notMem_erase x Ta) (Finset.mem_of_mem_erase h))
        rw [hp_T, hp_Ta, hp_Tb]
        field_simp [hxan, hxbn, hQn]
        ring
      rw [hsumT, hsumTb, hsumTa, mul_add, mul_add, hterm_a, hterm_b, hterm_R]
      ring
    rw [hTa_zero, hTb_zero, sub_self] at hscale
    exact (mul_eq_zero.mp hscale).resolve_left (sub_ne_zero.mpr hab)

private lemma lagrange_sum_pow_zero :
    ∀ j : ℕ, ∀ T : Finset ℚ, j + 2 ≤ T.card →
      (∑ x ∈ T, x ^ j / (∏ y ∈ T.erase x, (x - y))) = 0 := by
  classical
  intro j
  induction j with
  | zero =>
    intro T hT
    simp only [pow_zero]
    exact lagrange_sum_one_zero T.card T rfl hT
  | succ j ih =>
    intro T hT
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haT⟩ := hTne
    have hsplit :
        (∑ x ∈ T, x ^ (j + 1) / (∏ y ∈ T.erase x, (x - y))) =
          (∑ x ∈ T, ((x - a) * x ^ j) / (∏ y ∈ T.erase x, (x - y))) +
          a * (∑ x ∈ T, x ^ j / (∏ y ∈ T.erase x, (x - y))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have hx : x ^ (j + 1) = (x - a) * x ^ j + a * x ^ j := by ring
      rw [hx]
      ring
    have hterm1 :
        (∑ x ∈ T, ((x - a) * x ^ j) / (∏ y ∈ T.erase x, (x - y))) =
          ∑ x ∈ T.erase a, x ^ j / (∏ y ∈ (T.erase a).erase x, (x - y)) := by
      rw [← Finset.add_sum_erase T _ haT]
      simp only [sub_self, zero_mul, zero_div, zero_add]
      apply Finset.sum_congr rfl
      intro x hx
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      have haTx : a ∈ T.erase x := Finset.mem_erase.mpr ⟨hxa.symm, haT⟩
      have hp : (∏ y ∈ T.erase x, (x - y)) = (x - a) * ∏ y ∈ (T.erase a).erase x, (x - y) := by
        have h := (Finset.mul_prod_erase (T.erase x) (fun y => x - y) haTx).symm
        rw [Finset.erase_right_comm] at h
        exact h
      rw [hp]
      have hxan : x - a ≠ 0 := sub_ne_zero.mpr hxa
      have hpn : (∏ y ∈ (T.erase a).erase x, (x - y)) ≠ 0 :=
        prod_sub_ne_zero _ x (Finset.notMem_erase x (T.erase a))
      field_simp [hxan, hpn]
    rw [hsplit, hterm1]
    have h1 : (∑ x ∈ T.erase a, x ^ j / (∏ y ∈ (T.erase a).erase x, (x - y))) = 0 := by
      apply ih (T.erase a)
      have hc := Finset.card_erase_of_mem haT
      omega
    have h2 : (∑ x ∈ T, x ^ j / (∏ y ∈ T.erase x, (x - y))) = 0 := by
      apply ih T
      omega
    rw [h1, h2, mul_zero, add_zero]

private lemma moment_prod_zero (n : ℕ) (T : Finset ℚ) (u : ℚ → ℚ)
    (hu : ∀ j : ℕ, j ≤ n → (∑ x ∈ T, u x * x ^ j) = 0) :
    ∀ U : Finset ℚ, ∀ j : ℕ, U.card + j ≤ n →
      (∑ x ∈ T, u x * (x ^ j * ∏ y ∈ U, (x - y))) = 0 := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro j hj
    simp only [Finset.prod_empty, mul_one]
    exact hu j (by simpa using hj)
  | insert y₀ U' hy₀ ih =>
    intro j hj
    have hcard : (insert y₀ U').card = U'.card + 1 := Finset.card_insert_of_notMem hy₀
    have hsplit :
        (∑ x ∈ T, u x * (x ^ j * ∏ y ∈ insert y₀ U', (x - y))) =
          (∑ x ∈ T, u x * (x ^ (j + 1) * ∏ y ∈ U', (x - y))) -
          y₀ * (∑ x ∈ T, u x * (x ^ j * ∏ y ∈ U', (x - y))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.prod_insert hy₀]
      ring
    rw [hsplit, ih (j + 1) (by omega), ih j (by omega)]
    ring

private lemma moment_kernel_unique (n : ℕ) (T : Finset ℚ) (u : ℚ → ℚ)
    (hcard : T.card = n + 2)
    (hu : ∀ j : ℕ, j ≤ n → (∑ x ∈ T, u x * x ^ j) = 0) :
    ∃ c : ℚ, ∀ x ∈ T, u x = c * ((1 : ℚ) / (∏ y ∈ T.erase x, (x - y))) := by
  classical
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haT⟩ := hTne
  refine ⟨u a * ∏ y ∈ T.erase a, (a - y), ?_⟩
  intro b hbT
  have hpb : (∏ y ∈ T.erase b, (b - y)) ≠ 0 := prod_sub_ne_zero _ b (Finset.notMem_erase b T)
  by_cases hab : a = b
  · subst hab
    field_simp [hpb]
  have hbTa : b ∈ T.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hbT⟩
  have haTb : a ∈ T.erase b := Finset.mem_erase.mpr ⟨hab, haT⟩
  set U := (T.erase a).erase b
  have hUcard : U.card = n := by
    have h1 := Finset.card_erase_of_mem haT
    have h2 : U.card = (T.erase a).card - 1 := Finset.card_erase_of_mem hbTa
    omega
  have h0 := moment_prod_zero n T u hu U 0 (by omega)
  simp only [pow_zero, one_mul] at h0
  rw [← Finset.add_sum_erase T _ haT, ← Finset.add_sum_erase (T.erase a) _ hbTa] at h0
  have hrest : (∑ x ∈ U, u x * ∏ y ∈ U, (x - y)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hxU
    have hp0 : (∏ y ∈ U, (x - y)) = 0 := Finset.prod_eq_zero hxU (sub_self x)
    rw [hp0, mul_zero]
  rw [hrest, add_zero] at h0
  have hp_a : (∏ y ∈ T.erase a, (a - y)) = (a - b) * ∏ y ∈ U, (a - y) :=
    (Finset.mul_prod_erase (T.erase a) (fun y => a - y) hbTa).symm
  have hp_b : (∏ y ∈ T.erase b, (b - y)) = (b - a) * ∏ y ∈ U, (b - y) := by
    have h := (Finset.mul_prod_erase (T.erase b) (fun y => b - y) haTb).symm
    have hcomm : (T.erase b).erase a = U := Finset.erase_right_comm
    rw [hcomm] at h
    exact h
  have hmul : (a - b) * (u a * ∏ y ∈ U, (a - y) + u b * ∏ y ∈ U, (b - y)) = 0 := by
    rw [h0, mul_zero]
  have heq : u a * ∏ y ∈ T.erase a, (a - y) = u b * ∏ y ∈ T.erase b, (b - y) := by
    rw [hp_a, hp_b]
    linarith
  rw [heq]
  field_simp [hpb]

private lemma min_support_moment (n : ℕ) (S : Finset ℚ) (u : ℚ → ℚ)
    (hu : ∀ j : ℕ, j ≤ n → (∑ x ∈ S, u x * x ^ j) = 0)
    (hne : (S.filter (fun x => u x ≠ 0)).Nonempty) :
    n + 2 ≤ (S.filter (fun x => u x ≠ 0)).card := by
  classical
  by_contra hlt
  set U := S.filter (fun x => u x ≠ 0)
  have hUle : U.card ≤ n + 1 := by omega
  obtain ⟨x₀, hx₀U⟩ := hne
  set U' := U.erase x₀
  have hU'le : U'.card ≤ n := by
    have hc : U'.card = U.card - 1 := Finset.card_erase_of_mem hx₀U
    omega
  have huU : ∀ j : ℕ, j ≤ n → (∑ x ∈ U, u x * x ^ j) = 0 := by
    intro j hj
    have hsub : U ⊆ S := Finset.filter_subset _ S
    have heq : (∑ x ∈ U, u x * x ^ j) = ∑ x ∈ S, u x * x ^ j := by
      apply Finset.sum_subset hsub
      intro x hxS hxnot
      have hu0 : u x = 0 := by
        by_contra hne0
        exact hxnot (Finset.mem_filter.mpr ⟨hxS, hne0⟩)
      rw [hu0, zero_mul]
    rw [heq, hu j hj]
  have h0 := moment_prod_zero n U u huU U' 0 (by omega)
  simp only [pow_zero, one_mul] at h0
  rw [← Finset.add_sum_erase U _ hx₀U] at h0
  have hrest : (∑ x ∈ U', u x * ∏ y ∈ U', (x - y)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hxU'
    have hp0 : (∏ y ∈ U', (x - y)) = 0 := Finset.prod_eq_zero hxU' (sub_self x)
    rw [hp0, mul_zero]
  rw [hrest, add_zero] at h0
  have hprod_ne : (∏ y ∈ U', (x₀ - y)) ≠ 0 := prod_sub_ne_zero U' x₀ (Finset.notMem_erase x₀ U)
  have hux0 : u x₀ = 0 := (mul_eq_zero.mp h0).resolve_right hprod_ne
  exact (Finset.mem_filter.mp hx₀U).2 hux0

theorem Conjectures.Goldbach.Hpz67mDiameter : (by
  classical
  exact
    ∀ (n : ℕ) (S : Finset ℚ) (a : ℚ), n+2 ≤ S.card → 0 ∉ S → 0 ≤ a → a ≤ 1 →
      let ok := fun (p q : ℚ → ℚ) =>
        (∀ x ∈ S, 0 ≤ p x ∧ 0 ≤ q x) ∧ (∑ x ∈ S, p x) = 1-a ∧
        (∑ x ∈ S, q x) = 1-a ∧
        ∀ j : ℕ, j ≤ n → (∑ x ∈ S, p x * x^j) = ∑ x ∈ S, q x * x^j
      let gap := fun (p q : ℚ → ℚ) => |∑ x ∈ S, (p x - q x) * max 0 (-x)|
      ∃ T ⊆ S, T.card = n+2 ∧
        let w := fun x : ℚ => (1 : ℚ) / (∏ y ∈ T.erase x, (x-y))
        let D := 2*(1-a)*|∑ x ∈ T, w x * max 0 (-x)| / (∑ x ∈ T, |w x|)
        (∀ p q, ok p q → gap p q ≤ D) ∧ ∃ p q, ok p q ∧ gap p q = D) := by
  classical
  intro n S a hcard _h0S ha0 ha1 ok gap
  let wOf (T : Finset ℚ) (x : ℚ) : ℚ := (1 : ℚ) / (∏ y ∈ T.erase x, (x - y))
  let ratio (T : Finset ℚ) : ℚ :=
    |∑ x ∈ T, wOf T x * max 0 (-x)| / (∑ x ∈ T, |wOf T x|)
  have hw_ne : ∀ (T : Finset ℚ), ∀ x ∈ T, wOf T x ≠ 0 := by
    intro T x _
    dsimp only [wOf]
    exact one_div_ne_zero (prod_sub_ne_zero _ x (Finset.notMem_erase x T))
  have hden_pos : ∀ (T : Finset ℚ), T.Nonempty → 0 < ∑ x ∈ T, |wOf T x| := by
    intro T hTne
    obtain ⟨x₀, hx₀⟩ := hTne
    have h1 : 0 < |wOf T x₀| := abs_pos.mpr (hw_ne T x₀ hx₀)
    have h2 : |wOf T x₀| ≤ ∑ x ∈ T, |wOf T x| :=
      Finset.single_le_sum (fun x _ => abs_nonneg (wOf T x)) hx₀
    linarith
  set Psets : Finset (Finset ℚ) := S.powersetCard (n + 2)
  have hPsets_ne : Psets.Nonempty := by
    obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨T₀, Finset.mem_powersetCard.mpr ⟨hT₀sub, hT₀card⟩⟩
  obtain ⟨Tstar, hTstar_mem, hTstar_max⟩ := Finset.exists_max_image Psets ratio hPsets_ne
  have hTstar_sub : Tstar ⊆ S := (Finset.mem_powersetCard.mp hTstar_mem).1
  have hTstar_card : Tstar.card = n + 2 := (Finset.mem_powersetCard.mp hTstar_mem).2
  have hTstar_ne : Tstar.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨Tstar, hTstar_sub, hTstar_card, ?_, ?_⟩
  · -- Upper bound
    intro p q hok
    rcases hok with ⟨hnn, hp_sum, hq_sum, hmom⟩
    let u : ℚ → ℚ := fun x => p x - q x
    have hu_mom : ∀ j : ℕ, j ≤ n → (∑ x ∈ S, u x * x ^ j) = 0 := by
      intro j hj
      dsimp only [u]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hmom j hj, sub_self]
    have hu_L1 : (∑ x ∈ S, |u x|) ≤ 2 * (1 - a) := by
      have h1 : (∑ x ∈ S, |u x|) ≤ ∑ x ∈ S, (p x + q x) := by
        apply Finset.sum_le_sum
        intro x hxS
        have hp0 := (hnn x hxS).1
        have hq0 := (hnn x hxS).2
        dsimp only [u]
        rw [abs_le]
        constructor <;> linarith
      rw [Finset.sum_add_distrib, hp_sum, hq_sum] at h1
      linarith
    let F : Fin (n + 1) → ℚ → ℚ := fun i x => x ^ (i.val)
    have hu_ker : ∀ i : Fin (n + 1), (∑ x ∈ S, u x * F i x) = 0 := by
      intro i
      exact hu_mom i.val (by omega)
    obtain ⟨k, v, _, hv_sum, hv_props⟩ :=
      decompose_aux (n + 1) S F (S.filter (fun x => u x ≠ 0)).card u rfl hu_ker
    have hL1_cons : (∑ r : Fin k, ∑ x ∈ S, |v r x|) = ∑ x ∈ S, |u x| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hxS
      by_cases hu0 : u x = 0
      · have hall0 : ∀ r : Fin k, v r x = 0 := by
          intro r
          by_contra hne
          have hpos := (hv_props r).2.1 x hxS hne
          rw [hu0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        simp [hu0, hall0]
      · rcases lt_or_gt_of_ne hu0 with hlt | hgt
        · have hall_le : ∀ r : Fin k, v r x ≤ 0 := by
            intro r
            by_cases h0 : v r x = 0
            · linarith
            · have hpos := (hv_props r).2.1 x hxS h0
              by_contra hvr_pos
              have hvr : 0 < v r x := lt_of_not_ge hvr_pos
              have hneg : v r x * u x < 0 := mul_neg_of_pos_of_neg hvr hlt
              linarith
          have habs_v : (∑ r : Fin k, |v r x|) = ∑ r : Fin k, -(v r x) := by
            apply Finset.sum_congr rfl
            intro r _
            exact abs_of_nonpos (hall_le r)
          rw [habs_v, Finset.sum_neg_distrib, hv_sum x hxS, abs_of_neg hlt]
        · have hall_ge : ∀ r : Fin k, 0 ≤ v r x := by
            intro r
            by_cases h0 : v r x = 0
            · linarith
            · have hpos := (hv_props r).2.1 x hxS h0
              by_contra hvr_neg
              have hvr : v r x < 0 := lt_of_not_ge hvr_neg
              have hneg : v r x * u x < 0 := mul_neg_of_neg_of_pos hvr hgt
              linarith
          have habs_v : (∑ r : Fin k, |v r x|) = ∑ r : Fin k, v r x := by
            apply Finset.sum_congr rfl
            intro r _
            exact abs_of_nonneg (hall_ge r)
          rw [habs_v, hv_sum x hxS, abs_of_pos hgt]
    have hcomp_bound : ∀ r : Fin k,
        |∑ x ∈ S, v r x * max 0 (-x)| ≤ ratio Tstar * (∑ x ∈ S, |v r x|) := by
      intro r
      rcases hv_props r with ⟨hr_ker, _, hr_pos, hr_le⟩
      have hr_mom : ∀ j : ℕ, j ≤ n → (∑ x ∈ S, v r x * x ^ j) = 0 := by
        intro j hj
        exact hr_ker ⟨j, by omega⟩
      set Tr : Finset ℚ := S.filter (fun x => v r x ≠ 0)
      have hTr_sub : Tr ⊆ S := Finset.filter_subset _ S
      have hTr_ge : n + 2 ≤ Tr.card := min_support_moment n S (v r) hr_mom (Finset.card_pos.mp hr_pos)
      have hTr_card : Tr.card = n + 2 := by omega
      have hTr_mom : ∀ j : ℕ, j ≤ n → (∑ x ∈ Tr, v r x * x ^ j) = 0 := by
        intro j hj
        have heq : (∑ x ∈ Tr, v r x * x ^ j) = ∑ x ∈ S, v r x * x ^ j := by
          apply Finset.sum_subset hTr_sub
          intro x hxS hxnot
          have h0 : v r x = 0 := by
            by_contra hne
            exact hxnot (Finset.mem_filter.mpr ⟨hxS, hne⟩)
          rw [h0, zero_mul]
        rw [heq, hr_mom j hj]
      obtain ⟨cr, hcr⟩ := moment_kernel_unique n Tr (v r) hTr_card hTr_mom
      have hnum_eq : |∑ x ∈ S, v r x * max 0 (-x)| =
          |cr| * |∑ x ∈ Tr, wOf Tr x * max 0 (-x)| := by
        have h1 : (∑ x ∈ S, v r x * max 0 (-x)) = ∑ x ∈ Tr, v r x * max 0 (-x) := by
          symm
          apply Finset.sum_subset hTr_sub
          intro x hxS hxnot
          have h0 : v r x = 0 := by
            by_contra hne
            exact hxnot (Finset.mem_filter.mpr ⟨hxS, hne⟩)
          rw [h0, zero_mul]
        rw [h1]
        have h2 : (∑ x ∈ Tr, v r x * max 0 (-x)) =
            cr * (∑ x ∈ Tr, wOf Tr x * max 0 (-x)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hxTr
          rw [hcr x hxTr]
          dsimp only [wOf]
          ring
        rw [h2, abs_mul]
      have hden_eq : (∑ x ∈ S, |v r x|) = |cr| * (∑ x ∈ Tr, |wOf Tr x|) := by
        have h1 : (∑ x ∈ S, |v r x|) = ∑ x ∈ Tr, |v r x| := by
          symm
          apply Finset.sum_subset hTr_sub
          intro x hxS hxnot
          have h0 : v r x = 0 := by
            by_contra hne
            exact hxnot (Finset.mem_filter.mpr ⟨hxS, hne⟩)
          rw [h0, abs_zero]
        rw [h1, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hxTr
        rw [hcr x hxTr, abs_mul]
      have hTr_mem : Tr ∈ Psets := Finset.mem_powersetCard.mpr ⟨hTr_sub, hTr_card⟩
      have hrat_le : ratio Tr ≤ ratio Tstar := hTstar_max Tr hTr_mem
      have hTr_den_pos : 0 < ∑ x ∈ Tr, |wOf Tr x| := hden_pos Tr (Finset.card_pos.mp hr_pos)
      rw [hnum_eq, hden_eq]
      have hid : |cr| * |∑ x ∈ Tr, wOf Tr x * max 0 (-x)| =
          ratio Tr * (|cr| * (∑ x ∈ Tr, |wOf Tr x|)) := by
        dsimp only [ratio]
        field_simp [hTr_den_pos.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_right hrat_le
        (mul_nonneg (abs_nonneg cr) hTr_den_pos.le)
    have hgap_eq : gap p q = |∑ r : Fin k, ∑ x ∈ S, v r x * max 0 (-x)| := by
      dsimp only [gap]
      congr 1
      have h1 : (∑ x ∈ S, (p x - q x) * max 0 (-x)) =
          ∑ x ∈ S, ∑ r : Fin k, v r x * max 0 (-x) := by
        apply Finset.sum_congr rfl
        intro x hxS
        rw [← Finset.sum_mul, hv_sum x hxS]
      rw [h1, Finset.sum_comm]
    have hrat_nn : 0 ≤ ratio Tstar :=
      div_nonneg (abs_nonneg _) (hden_pos Tstar hTstar_ne).le
    have hstep1 : gap p q ≤ ∑ r : Fin k, |∑ x ∈ S, v r x * max 0 (-x)| := by
      rw [hgap_eq]
      exact Finset.abs_sum_le_sum_abs _ _
    have hstep2 : (∑ r : Fin k, |∑ x ∈ S, v r x * max 0 (-x)|) ≤
        ∑ r : Fin k, ratio Tstar * (∑ x ∈ S, |v r x|) :=
      Finset.sum_le_sum (fun r _ => hcomp_bound r)
    have hstep3 : (∑ r : Fin k, ratio Tstar * (∑ x ∈ S, |v r x|)) =
        ratio Tstar * (∑ x ∈ S, |u x|) := by
      rw [← Finset.mul_sum, hL1_cons]
    have hstep4 : ratio Tstar * (∑ x ∈ S, |u x|) ≤ ratio Tstar * (2 * (1 - a)) :=
      mul_le_mul_of_nonneg_left hu_L1 hrat_nn
    have hD_eq :
        2 * (1 - a) * |∑ x ∈ Tstar, ((1 : ℚ) / (∏ y ∈ Tstar.erase x, (x - y))) * max 0 (-x)| /
          (∑ x ∈ Tstar, |(1 : ℚ) / (∏ y ∈ Tstar.erase x, (x - y))|) =
        ratio Tstar * (2 * (1 - a)) := by
      dsimp only [ratio, wOf]
      ring
    linarith
  · -- Attainment
    set M : ℚ := ∑ x ∈ Tstar, |wOf Tstar x|
    have hMpos : 0 < M := hden_pos Tstar hTstar_ne
    let wpos : ℚ → ℚ := fun x => if x ∈ Tstar then max (wOf Tstar x) 0 else 0
    let wneg : ℚ → ℚ := fun x => if x ∈ Tstar then max (-(wOf Tstar x)) 0 else 0
    have hw_diff : ∀ x ∈ Tstar, wpos x - wneg x = wOf Tstar x := by
      intro x hx
      dsimp only [wpos, wneg]
      simp only [hx, ↓reduceIte]
      rcases le_total (wOf Tstar x) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
    have hw_add : ∀ x ∈ Tstar, wpos x + wneg x = |wOf Tstar x| := by
      intro x hx
      dsimp only [wpos, wneg]
      simp only [hx, ↓reduceIte]
      rcases le_total (wOf Tstar x) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (by linarith), abs_of_nonpos hle]; ring
      · rw [max_eq_left hge, max_eq_right (by linarith), abs_of_nonneg hge]; ring
    have hw_sum0 : (∑ x ∈ Tstar, wOf Tstar x) = 0 := by
      have h := lagrange_sum_one_zero Tstar.card Tstar rfl (by omega)
      exact h
    have hsum_diff : (∑ x ∈ Tstar, wpos x) - (∑ x ∈ Tstar, wneg x) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have heq : (∑ x ∈ Tstar, (wpos x - wneg x)) = ∑ x ∈ Tstar, wOf Tstar x :=
        Finset.sum_congr rfl (fun x hx => hw_diff x hx)
      rw [heq, hw_sum0]
    have hsum_add : (∑ x ∈ Tstar, wpos x) + (∑ x ∈ Tstar, wneg x) = M := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x hx => hw_add x hx)
    have hsum_pos : (∑ x ∈ Tstar, wpos x) = M / 2 := by linarith
    have hsum_neg : (∑ x ∈ Tstar, wneg x) = M / 2 := by linarith
    let lam : ℚ := 2 * (1 - a) / M
    have hlam_nn : 0 ≤ lam := div_nonneg (by linarith) hMpos.le
    let p : ℚ → ℚ := fun x => lam * wpos x
    let q : ℚ → ℚ := fun x => lam * wneg x
    refine ⟨p, q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x _
      have hp0 : 0 ≤ wpos x := by
        dsimp only [wpos]
        split_ifs
        · exact le_max_right _ _
        · exact le_rfl
      have hq0 : 0 ≤ wneg x := by
        dsimp only [wneg]
        split_ifs
        · exact le_max_right _ _
        · exact le_rfl
      exact ⟨mul_nonneg hlam_nn hp0, mul_nonneg hlam_nn hq0⟩
    · have h1 : (∑ x ∈ S, p x) = ∑ x ∈ Tstar, p x := by
        symm
        apply Finset.sum_subset hTstar_sub
        intro x _ hxnot
        dsimp only [p, wpos]
        simp only [hxnot, ↓reduceIte, mul_zero]
      rw [h1]
      dsimp only [p]
      rw [← Finset.mul_sum, hsum_pos]
      dsimp only [lam]
      field_simp [hMpos.ne']
    · have h1 : (∑ x ∈ S, q x) = ∑ x ∈ Tstar, q x := by
        symm
        apply Finset.sum_subset hTstar_sub
        intro x _ hxnot
        dsimp only [q, wneg]
        simp only [hxnot, ↓reduceIte, mul_zero]
      rw [h1]
      dsimp only [q]
      rw [← Finset.mul_sum, hsum_neg]
      dsimp only [lam]
      field_simp [hMpos.ne']
    · intro j hj
      have hdiff0 : (∑ x ∈ S, (p x - q x) * x ^ j) = 0 := by
        have h1 : (∑ x ∈ S, (p x - q x) * x ^ j) = ∑ x ∈ Tstar, (p x - q x) * x ^ j := by
          symm
          apply Finset.sum_subset hTstar_sub
          intro x _ hxnot
          dsimp only [p, q, wpos, wneg]
          simp only [hxnot, ↓reduceIte, mul_zero, sub_self, zero_mul]
        rw [h1]
        have h2 : (∑ x ∈ Tstar, (p x - q x) * x ^ j) =
            lam * (∑ x ∈ Tstar, x ^ j / (∏ y ∈ Tstar.erase x, (x - y))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          have hsub : p x - q x = lam * wOf Tstar x := by
            dsimp only [p, q]
            rw [← mul_sub, hw_diff x hx]
          rw [hsub]
          dsimp only [wOf]
          ring
        rw [h2, lagrange_sum_pow_zero j Tstar (by omega), mul_zero]
      simp_rw [sub_mul, Finset.sum_sub_distrib] at hdiff0
      linarith
    · dsimp only [gap]
      have h1 : (∑ x ∈ S, (p x - q x) * max 0 (-x)) =
          ∑ x ∈ Tstar, (p x - q x) * max 0 (-x) := by
        symm
        apply Finset.sum_subset hTstar_sub
        intro x _ hxnot
        dsimp only [p, q, wpos, wneg]
        simp only [hxnot, ↓reduceIte, mul_zero, sub_self, zero_mul]
      rw [h1]
      have h2 : (∑ x ∈ Tstar, (p x - q x) * max 0 (-x)) =
          lam * (∑ x ∈ Tstar, wOf Tstar x * max 0 (-x)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        have hsub : p x - q x = lam * wOf Tstar x := by
          dsimp only [p, q]
          rw [← mul_sub, hw_diff x hx]
        rw [hsub, mul_assoc]
      rw [h2, abs_mul, abs_of_nonneg hlam_nn]
      dsimp only [lam, M, wOf]
      ring
