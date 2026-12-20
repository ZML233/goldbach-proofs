import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma sum_cylinder_prod (n : ℕ) (S : Finset (Fin n)) (z : Fin n → Bool)
    (g : Fin n → Bool → ℚ) :
    (∑ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i ∈ S, x i = z i),
      ∏ i : Fin n, g i (x i)) =
      (∏ i ∈ S, g i (z i)) * ∏ i ∈ Sᶜ, (g i true + g i false) := by
  classical
  set C := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i ∈ S, x i = z i)
  have hbij :
      (∑ x ∈ C, ∏ i : Fin n, g i (x i)) =
        ∑ U ∈ Sᶜ.powerset,
          (∏ i ∈ S, g i (z i)) * ((∏ i ∈ U, g i true) * (∏ i ∈ Sᶜ \ U, g i false)) := by
    apply Finset.sum_bij (fun x _ => Sᶜ.filter (fun i => x i = true))
    · intro x _
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      funext i
      by_cases hiS : i ∈ S
      · rw [h1 i hiS, h2 i hiS]
      · have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
        have hiff : x₁ i = true ↔ x₂ i = true := by
          have hmem : i ∈ Sᶜ.filter (fun j => x₁ j = true) ↔
              i ∈ Sᶜ.filter (fun j => x₂ j = true) := by
            rw [heq]
          simpa [hiSc] using hmem
        cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
    · intro U hU
      have hUSc : U ⊆ Sᶜ := Finset.mem_powerset.mp hU
      refine ⟨fun i => if i ∈ S then z i else decide (i ∈ U), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro i hiS
        simp [hiS]
      · ext i
        simp only [Finset.mem_filter, Finset.mem_compl]
        constructor
        · rintro ⟨hiS, hdec⟩
          simp only [hiS, ↓reduceIte, decide_eq_true_eq] at hdec
          exact hdec
        · intro hiU
          have hiS : i ∉ S := Finset.mem_compl.mp (hUSc hiU)
          refine ⟨hiS, ?_⟩
          simp only [hiS, ↓reduceIte, decide_eq_true_eq]
          exact hiU
    · intro x hx
      have hxS := (Finset.mem_filter.mp hx).2
      have hunion : (Finset.univ : Finset (Fin n)) = S ∪ Sᶜ := (Finset.union_compl S).symm
      have hdisj : Disjoint S Sᶜ := disjoint_compl_right
      rw [hunion, Finset.prod_union hdisj]
      have hS_eq : (∏ i ∈ S, g i (x i)) = ∏ i ∈ S, g i (z i) :=
        Finset.prod_congr rfl (fun i hi => by rw [hxS i hi])
      set U := Sᶜ.filter (fun i => x i = true)
      have hUsub : U ⊆ Sᶜ := Finset.filter_subset _ _
      have hSc_eq : Sᶜ = U ∪ (Sᶜ \ U) := (Finset.union_sdiff_of_subset hUsub).symm
      have hSc_disj : Disjoint U (Sᶜ \ U) := Finset.disjoint_sdiff
      have hSc_prod : (∏ i ∈ Sᶜ, g i (x i)) =
          (∏ i ∈ U, g i true) * (∏ i ∈ Sᶜ \ U, g i false) := by
        conv_lhs => rw [hSc_eq]
        rw [Finset.prod_union hSc_disj]
        congr 1
        · apply Finset.prod_congr rfl
          intro i hiU
          rw [(Finset.mem_filter.mp hiU).2]
        · apply Finset.prod_congr rfl
          intro i hiD
          have hiSc : i ∈ Sᶜ := (Finset.mem_sdiff.mp hiD).1
          have hinot : i ∉ U := (Finset.mem_sdiff.mp hiD).2
          have hfalse : x i = false := by
            cases hxi : x i
            · rfl
            · exact False.elim (hinot (Finset.mem_filter.mpr ⟨hiSc, hxi⟩))
          rw [hfalse]
      rw [hS_eq, hSc_prod]
  rw [hbij, ← Finset.mul_sum, ← Finset.prod_add]

private lemma conditional_identity (n : ℕ) (q f : Fin n → ℚ) (S : Finset (Fin n))
    (z : Fin n → Bool) (c : ℚ) (hqf : ∀ i, 0 < q i ∧ q i < 1 ∧ 0 < f i) :
    let W := fun x : Fin n → Bool => ∏ i, if x i then q i else 1 - q i
    let Y := fun x : Fin n → Bool => ∏ i, if x i then f i else 1
    let A := fun i => 1 - q i + q i * f i
    let B := fun i => 1 - q i + q i * (f i) ^ 2
    let C := Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = z i)
    let μ := (∏ i ∈ S, if z i then f i else 1) * ∏ i ∈ Sᶜ, A i
    (∑ x ∈ C, W x * (Y x - c) ^ 2) =
      (1 - (∏ i ∈ Sᶜ, (A i) ^ 2 / B i)) * (∑ x ∈ C, W x * (Y x) ^ 2) +
      (∑ x ∈ C, W x) * (c - μ) ^ 2 := by
  classical
  intro W Y A B C μ
  have hBpos : ∀ i : Fin n, 0 < B i := by
    intro i
    rcases hqf i with ⟨hq0, hq1, _⟩
    dsimp only [B]
    have h1 : 0 < 1 - q i := by linarith
    have h2 : 0 ≤ q i * (f i) ^ 2 := mul_nonneg hq0.le (sq_nonneg _)
    linarith
  have hSW : (∑ x ∈ C, W x) = ∏ i ∈ S, if z i then q i else 1 - q i := by
    have h := sum_cylinder_prod n S z (fun i b => if b then q i else 1 - q i)
    have h1 : (∏ i ∈ Sᶜ, ((if true then q i else 1 - q i) + (if false then q i else 1 - q i))) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp
    rw [h1, mul_one] at h
    exact h
  have hSWY : (∑ x ∈ C, W x * Y x) = (∑ x ∈ C, W x) * μ := by
    have h1 : (∑ x ∈ C, W x * Y x) =
        ∑ x ∈ C, ∏ i : Fin n, (if x i then q i * f i else 1 - q i) := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [W, Y]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      cases x i <;> simp
    rw [h1, sum_cylinder_prod n S z (fun i b => if b then q i * f i else 1 - q i), hSW]
    have hS_split : (∏ i ∈ S, if z i then q i * f i else 1 - q i) =
        (∏ i ∈ S, if z i then q i else 1 - q i) * ∏ i ∈ S, if z i then f i else 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      cases z i <;> simp
    have hSc_eq : (∏ i ∈ Sᶜ, ((if true then q i * f i else 1 - q i) +
        (if false then q i * f i else 1 - q i))) = ∏ i ∈ Sᶜ, A i := by
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [A]
      simp [add_comm]
    rw [hS_split, hSc_eq]
    dsimp only [μ]
    ring
  have hSWY2 : (∑ x ∈ C, W x * (Y x) ^ 2) =
      (∑ x ∈ C, W x) * (∏ i ∈ S, (if z i then f i else 1) ^ 2) * ∏ i ∈ Sᶜ, B i := by
    have h1 : (∑ x ∈ C, W x * (Y x) ^ 2) =
        ∑ x ∈ C, ∏ i : Fin n, (if x i then q i * (f i) ^ 2 else 1 - q i) := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [W, Y]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      cases x i <;> simp
    rw [h1, sum_cylinder_prod n S z (fun i b => if b then q i * (f i) ^ 2 else 1 - q i), hSW]
    have hS_split : (∏ i ∈ S, if z i then q i * (f i) ^ 2 else 1 - q i) =
        (∏ i ∈ S, if z i then q i else 1 - q i) * ∏ i ∈ S, (if z i then f i else 1) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      cases z i <;> simp
    have hSc_eq : (∏ i ∈ Sᶜ, ((if true then q i * (f i) ^ 2 else 1 - q i) +
        (if false then q i * (f i) ^ 2 else 1 - q i))) = ∏ i ∈ Sᶜ, B i := by
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [B]
      simp [add_comm]
    rw [hS_split, hSc_eq]
  have hratio_prod :
      (∏ i ∈ Sᶜ, (A i) ^ 2 / B i) * (∑ x ∈ C, W x * (Y x) ^ 2) = (∑ x ∈ C, W x) * μ ^ 2 := by
    rw [hSWY2]
    have hcancel : (∏ i ∈ Sᶜ, (A i) ^ 2 / B i) * (∏ i ∈ Sᶜ, B i) = ∏ i ∈ Sᶜ, (A i) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      exact div_mul_cancel₀ _ (hBpos i).ne'
    have hμ2 : μ ^ 2 = (∏ i ∈ S, (if z i then f i else 1) ^ 2) * ∏ i ∈ Sᶜ, (A i) ^ 2 := by
      dsimp only [μ]
      rw [mul_pow, Finset.prod_pow, Finset.prod_pow]
    rw [hμ2]
    calc (∏ i ∈ Sᶜ, (A i) ^ 2 / B i) *
            ((∑ x ∈ C, W x) * (∏ i ∈ S, (if z i then f i else 1) ^ 2) * ∏ i ∈ Sᶜ, B i)
        = (∑ x ∈ C, W x) * (∏ i ∈ S, (if z i then f i else 1) ^ 2) *
            ((∏ i ∈ Sᶜ, (A i) ^ 2 / B i) * ∏ i ∈ Sᶜ, B i) := by ring
      _ = (∑ x ∈ C, W x) * (∏ i ∈ S, (if z i then f i else 1) ^ 2) * ∏ i ∈ Sᶜ, (A i) ^ 2 := by
            rw [hcancel]
      _ = (∑ x ∈ C, W x) * ((∏ i ∈ S, (if z i then f i else 1) ^ 2) * ∏ i ∈ Sᶜ, (A i) ^ 2) := by
            ring
  have hexpand :
      (∑ x ∈ C, W x * (Y x - c) ^ 2) =
        (∑ x ∈ C, W x * (Y x) ^ 2) - 2 * c * (∑ x ∈ C, W x * Y x) + c ^ 2 * (∑ x ∈ C, W x) := by
    have hterm : ∀ x ∈ C, W x * (Y x - c) ^ 2 =
        W x * (Y x) ^ 2 - 2 * c * (W x * Y x) + c ^ 2 * W x := by
      intro x _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand, hSWY]
  linarith

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgt : ∀ i ∈ t, 0 ≤ g i := fun i hi => le_trans (hft i hi) (hfg i (Finset.mem_insert_of_mem hi))
    have hpt : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    have hpg : 0 ≤ ∏ i ∈ t, g i := Finset.prod_nonneg hgt
    exact mul_le_mul hfga (ih hft (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hpt (le_trans hfa hfga)

private lemma prod_lt_one_of_lt_one {ι : Type*} (U : Finset ι) (u : ι → ℚ)
    (hne : U.Nonempty) (hpos : ∀ i ∈ U, 0 < u i) (hlt : ∀ i ∈ U, u i < 1) :
    (∏ i ∈ U, u i) < 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  rw [← Finset.mul_prod_erase U u hi₀]
  have hrest_le : (∏ i ∈ U.erase i₀, u i) ≤ 1 := by
    have h1 : (∏ i ∈ U.erase i₀, u i) ≤ ∏ _i ∈ U.erase i₀, (1 : ℚ) :=
      prod_le_prod_nn (U.erase i₀) u (fun _ => 1)
        (fun i hi => (hpos i (Finset.mem_of_mem_erase hi)).le)
        (fun i hi => (hlt i (Finset.mem_of_mem_erase hi)).le)
    simpa using h1
  have h1 : u i₀ * (∏ i ∈ U.erase i₀, u i) ≤ u i₀ * 1 :=
    mul_le_mul_of_nonneg_left hrest_le (hpos i₀ hi₀).le
  linarith [hlt i₀ hi₀]

theorem Conjectures.Goldbach.Hpz68mPriority : (by
  classical
  exact
    ∀ (n k h : ℕ) (p : Fin n → ℕ), k ≤ n → StrictMono p →
      (∀ i, Nat.Prime (p i) ∧ h+3 ≤ p i) →
      let q := fun i => (1 : ℚ) / ((p i : ℚ)-h)
      let f := fun i => 1 + (1 : ℚ) / ((p i : ℚ)-2)
      let A := fun i => 1-q i+q i*f i
      let B := fun i => 1-q i+q i*(f i)^2
      let r := fun T : Finset (Fin n) => ∏ i ∈ Tᶜ, (A i)^2/B i
      let S := Finset.univ.filter (fun i : Fin n => i.val < k)
      let W := fun x : Fin n → Bool => ∏ i, if x i then q i else 1-q i
      let Y := fun x : Fin n → Bool => ∏ i, if x i then f i else 1
      let g := fun x : Fin n → Bool => (∏ i ∈ S, if x i then f i else 1) * ∏ i ∈ Sᶜ, A i
      (∀ T : Finset (Fin n), T.card ≤ k → T ≠ S → r T < r S) ∧
        (∑ x : Fin n → Bool, W x * (Y x-g x)^2) = (1-r S) * ∏ i, B i) := by
  classical
  intro n k h p hkn hp_mono hp_prop q f A B r S W Y g
  have hqf : ∀ i : Fin n, 0 < q i ∧ q i < 1 ∧ 0 < f i := by
    intro i
    have hge : (h : ℚ) + 3 ≤ (p i : ℚ) := by
      have hnat := (hp_prop i).2
      exact_mod_cast hnat
    have hden1 : 0 < (p i : ℚ) - (h : ℚ) := by linarith
    have hden2 : 0 < (p i : ℚ) - 2 := by
      have hh0 : (0 : ℚ) ≤ (h : ℚ) := Nat.cast_nonneg h
      linarith
    have hq0 : 0 < q i := div_pos zero_lt_one hden1
    have hq1 : q i < 1 := by
      dsimp only [q]
      rw [div_lt_iff₀ hden1]
      linarith
    have hf0 : 0 < f i := by
      dsimp only [f]
      have : 0 < (1 : ℚ) / ((p i : ℚ) - 2) := div_pos zero_lt_one hden2
      linarith
    exact ⟨hq0, hq1, hf0⟩
  have hApos : ∀ i : Fin n, 0 < A i := by
    intro i
    rcases hqf i with ⟨hq0, hq1, hf0⟩
    dsimp only [A]
    have : 0 < 1 - q i := by linarith
    have : 0 < q i * f i := mul_pos hq0 hf0
    linarith
  have hBpos : ∀ i : Fin n, 0 < B i := by
    intro i
    rcases hqf i with ⟨hq0, hq1, hf0⟩
    dsimp only [B]
    have : 0 < 1 - q i := by linarith
    have : 0 < q i * (f i) ^ 2 := mul_pos hq0 (sq_pos_of_pos hf0)
    linarith
  let u : Fin n → ℚ := fun i => (A i) ^ 2 / B i
  have hu_pos : ∀ i : Fin n, 0 < u i := fun i => div_pos (sq_pos_of_pos (hApos i)) (hBpos i)
  have hu_lt_one : ∀ i : Fin n, u i < 1 := by
    intro i
    dsimp only [u]
    rw [div_lt_iff₀ (hBpos i)]
    rcases hqf i with ⟨hq0, hq1, _⟩
    have hge : (h : ℚ) + 3 ≤ (p i : ℚ) := by
      have hnat := (hp_prop i).2
      exact_mod_cast hnat
    have hden2 : 0 < (p i : ℚ) - 2 := by
      have hh0 : (0 : ℚ) ≤ (h : ℚ) := Nat.cast_nonneg h
      linarith
    have hf1 : f i - 1 ≠ 0 := by
      dsimp only [f]
      have : (1 : ℚ) / ((p i : ℚ) - 2) ≠ 0 := one_div_ne_zero hden2.ne'
      intro h0
      apply this
      linarith
    have hdiff : B i - (A i) ^ 2 = q i * (1 - q i) * (f i - 1) ^ 2 := by
      dsimp only [A, B]
      ring
    have hpos : 0 < q i * (1 - q i) * (f i - 1) ^ 2 :=
      mul_pos (mul_pos hq0 (by linarith)) (sq_pos_of_ne_zero hf1)
    linarith
  have hu_mono : StrictMono u := by
    intro i j hij
    have hpij : (p i : ℚ) < (p j : ℚ) := by
      have hnat := hp_mono hij
      exact_mod_cast hnat
    have hge : (h : ℚ) + 3 ≤ (p i : ℚ) := by
      have hnat := (hp_prop i).2
      exact_mod_cast hnat
    have hh0 : (0 : ℚ) ≤ (h : ℚ) := Nat.cast_nonneg h
    set a : ℚ := (p i : ℚ) - (h : ℚ) - 1
    set b : ℚ := (p i : ℚ) - 2
    set d : ℚ := (p j : ℚ) - (p i : ℚ)
    have ha2 : 2 ≤ a := by dsimp only [a]; linarith
    have hb1 : 1 ≤ b := by dsimp only [b]; linarith
    have hd0 : 0 < d := by dsimp only [d]; linarith
    have hpi_h : (p i : ℚ) - (h : ℚ) = a + 1 := by dsimp only [a]; ring
    have hpi_2 : (p i : ℚ) - 2 = b := rfl
    have hpj_h : (p j : ℚ) - (h : ℚ) = a + d + 1 := by dsimp only [a, d]; ring
    have hpj_2 : (p j : ℚ) - 2 = b + d := by dsimp only [b, d]; ring
    have hne1 : a + 1 ≠ 0 := by linarith
    have hne2 : b ≠ 0 := by linarith
    have hne3 : a + d + 1 ≠ 0 := by linarith
    have hne4 : b + d ≠ 0 := by linarith
    have hAi : A i = ((a + 1) * b + 1) / ((a + 1) * b) := by
      dsimp only [A, q, f]
      rw [hpi_h, hpi_2]
      field_simp [hne1, hne2]
      ring
    have hBi_sub : B i - (A i) ^ 2 = a / ((a + 1) ^ 2 * b ^ 2) := by
      have hid : B i - (A i) ^ 2 = q i * (1 - q i) * (f i - 1) ^ 2 := by
        dsimp only [A, B]; ring
      rw [hid]
      dsimp only [q, f]
      rw [hpi_h, hpi_2]
      field_simp [hne1, hne2]
      ring
    have hAj : A j = ((a + d + 1) * (b + d) + 1) / ((a + d + 1) * (b + d)) := by
      dsimp only [A, q, f]
      rw [hpj_h, hpj_2]
      field_simp [hne3, hne4]
      ring
    have hBj_sub : B j - (A j) ^ 2 = (a + d) / ((a + d + 1) ^ 2 * (b + d) ^ 2) := by
      have hid : B j - (A j) ^ 2 = q j * (1 - q j) * (f j - 1) ^ 2 := by
        dsimp only [A, B]; ring
      rw [hid]
      dsimp only [q, f]
      rw [hpj_h, hpj_2]
      field_simp [hne3, hne4]
      ring
    set D0 : ℚ := (a + 1) * b + 1
    set E0 : ℚ := a + b + d + 1
    have hD0pos : 0 < D0 := by
      dsimp only [D0]
      have : 0 < (a + 1) * b := mul_pos (by linarith) (by linarith)
      linarith
    have hbr_pos : 0 < (a - 1) * b + 2 * a ^ 2 + 2 * a * d + 2 * a - 1 := by
      have t1 : 0 < (a - 1) * b := mul_pos (by linarith) (by linarith)
      have t2 : 0 < 2 * a ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
      have t3 : 0 < 2 * a * d := mul_pos (by linarith) hd0
      linarith
    have hnum_pos :
        0 < a * ((a + d + 1) * (b + d) + 1) ^ 2 - (a + d) * ((a + 1) * b + 1) ^ 2 := by
      have hid :
          a * ((a + d + 1) * (b + d) + 1) ^ 2 - (a + d) * ((a + 1) * b + 1) ^ 2 =
            d * (D0 * ((a - 1) * b + 2 * a ^ 2 + 2 * a * d + 2 * a - 1) + a * d * E0 ^ 2) := by
        dsimp only [D0, E0]
        ring
      rw [hid]
      have h1 : 0 < D0 * ((a - 1) * b + 2 * a ^ 2 + 2 * a * d + 2 * a - 1) :=
        mul_pos hD0pos hbr_pos
      have h2 : 0 ≤ a * d * E0 ^ 2 := mul_nonneg (mul_nonneg (by linarith) hd0.le) (sq_nonneg _)
      exact mul_pos hd0 (by linarith)
    have hden_pos : 0 < ((a + 1) * b * (a + d + 1) * (b + d)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4)
    have hcross : (A i) ^ 2 * B j < (A j) ^ 2 * B i := by
      have hdiff_eq : (A j) ^ 2 * B i - (A i) ^ 2 * B j =
          (A j) ^ 2 * (B i - (A i) ^ 2) - (A i) ^ 2 * (B j - (A j) ^ 2) := by ring
      rw [← sub_pos, hdiff_eq, hBi_sub, hBj_sub, hAi, hAj]
      have hfrac :
          (((a + d + 1) * (b + d) + 1) / ((a + d + 1) * (b + d))) ^ 2 * (a / ((a + 1) ^ 2 * b ^ 2)) -
            (((a + 1) * b + 1) / ((a + 1) * b)) ^ 2 * ((a + d) / ((a + d + 1) ^ 2 * (b + d) ^ 2)) =
          (a * ((a + d + 1) * (b + d) + 1) ^ 2 - (a + d) * ((a + 1) * b + 1) ^ 2) /
            ((a + 1) * b * (a + d + 1) * (b + d)) ^ 2 := by
        field_simp [hne1, hne2, hne3, hne4]
      rw [hfrac]
      exact div_pos hnum_pos hden_pos
    dsimp only [u]
    rw [div_lt_div_iff₀ (hBpos i) (hBpos j)]
    exact hcross
  have hScard : S.card = k := by
    rw [← Finset.card_range k]
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
  constructor
  · -- Part 1: strict optimality of S
    intro T hTle hTne
    have hST_ne : (S \ T).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hEq : S = T := Finset.eq_of_subset_of_card_le hempty (by omega)
      exact hTne hEq.symm
    have hcard_le : (T \ S).card ≤ (S \ T).card := by
      have h1 : (S ∩ T).card + (S \ T).card = S.card := by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_inter S T
      have h2 : (T ∩ S).card + (T \ S).card = T.card := by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at h2
      omega
    have hTc_eq : Tᶜ = (Tᶜ ∩ Sᶜ) ∪ (S \ T) := by
      ext i
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT]
    have hTc_disj : Disjoint (Tᶜ ∩ Sᶜ) (S \ T) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hnotS : i ∉ S := Finset.mem_compl.mp (Finset.mem_inter.mp h1).2
      have hinS : i ∈ S := (Finset.mem_sdiff.mp h2).1
      exact hnotS hinS
    have hSc_eq : Sᶜ = (Tᶜ ∩ Sᶜ) ∪ (T \ S) := by
      ext i
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT]
    have hSc_disj : Disjoint (Tᶜ ∩ Sᶜ) (T \ S) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hnotT : i ∉ T := Finset.mem_compl.mp (Finset.mem_inter.mp h1).1
      have hinT : i ∈ T := (Finset.mem_sdiff.mp h2).1
      exact hnotT hinT
    have hrT : r T = (∏ i ∈ Tᶜ ∩ Sᶜ, u i) * ∏ i ∈ S \ T, u i := by
      dsimp only [r, u]
      conv_lhs => rw [hTc_eq]
      rw [Finset.prod_union hTc_disj]
    have hrS : r S = (∏ i ∈ Tᶜ ∩ Sᶜ, u i) * ∏ i ∈ T \ S, u i := by
      dsimp only [r, u]
      conv_lhs => rw [hSc_eq]
      rw [Finset.prod_union hSc_disj]
    have hcomm_pos : 0 < ∏ i ∈ Tᶜ ∩ Sᶜ, u i :=
      Finset.prod_pos (fun i _ => hu_pos i)
    have hprod_lt : (∏ i ∈ S \ T, u i) < ∏ i ∈ T \ S, u i := by
      by_cases hTS : (T \ S).Nonempty
      · obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image (S \ T) u hST_ne
        obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image (T \ S) u hTS
        have hi₀S : i₀ ∈ S := (Finset.mem_sdiff.mp hi₀_mem).1
        have hj₀notS : j₀ ∉ S := (Finset.mem_sdiff.mp hj₀_mem).2
        have hi₀_lt : i₀.val < k := (Finset.mem_filter.mp hi₀S).2
        have hj₀_ge : k ≤ j₀.val := by
          by_contra hlt
          exact hj₀notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩)
        have hij : i₀ < j₀ := Fin.lt_def.mpr (by omega)
        have hu_lt : u i₀ < u j₀ := hu_mono hij
        have h1 : (∏ i ∈ S \ T, u i) ≤ (u i₀) ^ (S \ T).card := by
          calc (∏ i ∈ S \ T, u i)
              ≤ ∏ _i ∈ S \ T, u i₀ :=
                prod_le_prod_nn (S \ T) u (fun _ => u i₀) (fun i _ => (hu_pos i).le) (fun i hi => hi₀_max i hi)
            _ = (u i₀) ^ (S \ T).card := Finset.prod_const (u i₀)
        have h2 : (u i₀) ^ (S \ T).card ≤ (u i₀) ^ (T \ S).card :=
          pow_le_pow_of_le_one (hu_pos i₀).le (hu_lt_one i₀).le hcard_le
        have h3 : (u i₀) ^ (T \ S).card < (u j₀) ^ (T \ S).card :=
          pow_lt_pow_left₀ hu_lt (hu_pos i₀).le (Finset.card_pos.mpr hTS).ne'
        have h4 : (u j₀) ^ (T \ S).card ≤ ∏ j ∈ T \ S, u j := by
          calc (u j₀) ^ (T \ S).card
              = ∏ _j ∈ T \ S, u j₀ := (Finset.prod_const (u j₀)).symm
            _ ≤ ∏ j ∈ T \ S, u j :=
                prod_le_prod_nn (T \ S) (fun _ => u j₀) u (fun _ _ => (hu_pos j₀).le) (fun j hj => hj₀_min j hj)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hTS
        rw [hTS, Finset.prod_empty]
        exact prod_lt_one_of_lt_one (S \ T) u hST_ne (fun i _ => hu_pos i) (fun i _ => hu_lt_one i)
    rw [hrT, hrS]
    exact mul_lt_mul_of_pos_left hprod_lt hcomm_pos
  · -- Part 2: exact L2 error on S-measurable conditional expectation g
    let extz : ({i : Fin n // i ∈ S} → Bool) → Fin n → Bool :=
      fun z i => if h : i ∈ S then z ⟨i, h⟩ else false
    let Cfib : ({i : Fin n // i ∈ S} → Bool) → Finset (Fin n → Bool) :=
      fun z => Finset.univ.filter (fun x => ∀ i ∈ S, x i = extz z i)
    have hpart_fib : ∀ x : Fin n → Bool, ∃! z : {i : Fin n // i ∈ S} → Bool, x ∈ Cfib z := by
      intro x
      refine ⟨fun i => x i.1, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro i hiS
        dsimp only [extz]
        simp only [hiS, ↓reduceDIte]
      · intro z hz
        have hxz := (Finset.mem_filter.mp hz).2
        funext i
        have h := hxz i.1 i.2
        dsimp only [extz] at h
        simp only [i.2, ↓reduceDIte] at h
        exact h.symm
    have hpart_sum : ∀ G : (Fin n → Bool) → ℚ,
        (∑ z : {i : Fin n // i ∈ S} → Bool, ∑ x ∈ Cfib z, G x) = ∑ x : Fin n → Bool, G x := by
      intro G
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ({i : Fin n // i ∈ S} → Bool)) Cfib := by
        intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨z0, _, huniq⟩ := hpart_fib x
        exact hne ((huniq z₁ hx1).trans (huniq z₂ hx2).symm)
      have hbiU : Finset.univ.biUnion Cfib = Finset.univ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        obtain ⟨z, hz, _⟩ := hpart_fib x
        exact ⟨z, hz⟩
      rw [← Finset.sum_biUnion hdisj, hbiU]
    have hfull_WY2 : (∑ x : Fin n → Bool, W x * (Y x) ^ 2) = ∏ i : Fin n, B i := by
      have h1 : (∑ x : Fin n → Bool, W x * (Y x) ^ 2) =
          ∑ x ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i ∈ (∅ : Finset (Fin n)), x i = false),
            ∏ i : Fin n, (if x i then q i * (f i) ^ 2 else 1 - q i) := by
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true]
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [W, Y]
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        cases x i <;> simp
      rw [h1, sum_cylinder_prod n ∅ (fun _ => false) (fun i b => if b then q i * (f i) ^ 2 else 1 - q i)]
      simp only [Finset.prod_empty, one_mul, Finset.compl_empty]
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [B]
      simp [add_comm]
    rw [← hpart_sum (fun x => W x * (Y x - g x) ^ 2)]
    have hfib_eq :
        (∑ z : {i : Fin n // i ∈ S} → Bool, ∑ x ∈ Cfib z, W x * (Y x - g x) ^ 2) =
          ∑ z : {i : Fin n // i ∈ S} → Bool, (1 - r S) * ∑ x ∈ Cfib z, W x * (Y x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro z _
      let μz : ℚ := (∏ i ∈ S, if extz z i then f i else 1) * ∏ i ∈ Sᶜ, A i
      have hgx : ∀ x ∈ Cfib z, g x = μz := by
        intro x hx
        have hxz := (Finset.mem_filter.mp hx).2
        dsimp only [g, μz]
        congr 1
        apply Finset.prod_congr rfl
        intro i hiS
        rw [hxz i hiS]
      have h1 : (∑ x ∈ Cfib z, W x * (Y x - g x) ^ 2) =
          ∑ x ∈ Cfib z, W x * (Y x - μz) ^ 2 :=
        Finset.sum_congr rfl (fun x hx => by rw [hgx x hx])
      rw [h1]
      have hid := conditional_identity n q f S (extz z) μz hqf
      dsimp only [r, Cfib, μz] at hid ⊢
      rw [hid]
      ring
    rw [hfib_eq, ← Finset.mul_sum, hpart_sum, hfull_WY2]
