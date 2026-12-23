import Mathlib

namespace PolytopeLargeDistancesProof

@[simp] lemma toLp_apply {d : ℕ} (f : Fin d → ℝ) (a : Fin d) :
    ((WithLp.equiv 2 (Fin d → ℝ)).symm f).ofLp a = f a := rfl

lemma extremePoint_of_strict_linear_max {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {x : E} (hx : x ∈ S) (f : E →ₗ[ℝ] ℝ)
    (hmax : ∀ y ∈ S, y ≠ x → f y < f x) :
    x ∈ (convexHull ℝ S).extremePoints ℝ := by
  refine ⟨subset_convexHull ℝ S hx, ?_⟩
  have hC_conv : Convex ℝ ({w : E | f w < f x} ∪ {x}) := by
    intro u hu v hv a b ha hb hab
    rcases hu with hu | hu_eq <;> rcases hv with hv | hv_eq
    · have hu' : f u < f x := hu
      have hv' : f v < f x := hv
      left
      change f (a • u + b • v) < f x
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · nlinarith
    · rw [Set.mem_singleton_iff] at hv_eq
      rw [hv_eq]
      have hu' : f u < f x := hu
      rcases eq_or_lt_of_le ha with rfl | ha'
      · right; simp [show b = 1 by linarith]
      · left
        change f (a • u + b • x) < f x
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h1 : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
        nlinarith
    · rw [Set.mem_singleton_iff] at hu_eq
      rw [hu_eq]
      have hv' : f v < f x := hv
      rcases eq_or_lt_of_le hb with rfl | hb'
      · right; simp [show a = 1 by linarith]
      · left
        change f (a • x + b • v) < f x
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h1 : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
        nlinarith
    · rw [Set.mem_singleton_iff] at hu_eq hv_eq
      rw [hu_eq, hv_eq]
      right
      rw [Set.mem_singleton_iff, ← add_smul, hab, one_smul]
  have hsub : convexHull ℝ S ⊆ {w : E | f w < f x} ∪ {x} := by
    refine convexHull_min (fun y hy => ?_) hC_conv
    by_cases hyx : y = x
    · exact Or.inr hyx
    · exact Or.inl (hmax y hy hyx)
  intro y hy z hz hxyz
  rcases hxyz with ⟨a, b, ha, hb, hab, hcomb⟩
  have hyC := hsub hy
  have hzC := hsub hz
  have hfy : f y ≤ f x := by
    rcases hyC with h | hy_eq
    · exact le_of_lt h
    · rw [Set.mem_singleton_iff] at hy_eq; rw [hy_eq]
  have hfz : f z ≤ f x := by
    rcases hzC with h | hz_eq
    · exact le_of_lt h
    · rw [Set.mem_singleton_iff] at hz_eq; rw [hz_eq]
  have hfx : a * f y + b * f z = f x := by
    have := congr_arg f hcomb
    simpa [map_add, map_smul, smul_eq_mul] using this
  have h1 : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
  have hy_eq : f y = f x := by nlinarith
  have hyx : y = x := by
    rcases hyC with h | h_eq
    · exact absurd hy_eq (ne_of_lt h)
    · exact h_eq
  exact hyx

noncomputable def theta (k : ℕ) (i : ℕ) : ℝ :=
  2 * Real.pi * (i : ℝ) / ((2 * k + 1 : ℕ) : ℝ)

noncomputable def chord (k : ℕ) (j : ℕ) : ℝ :=
  2 * Real.sin (Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ))

lemma chord_pos {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) : 0 < chord k j := by
  unfold chord
  have hm : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
  have h1 : 0 < Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    positivity
  have h2 : Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm]
    have : (j : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j < 2 * k + 1)
    nlinarith [Real.pi_pos]
  linarith [Real.sin_pos_of_pos_of_lt_pi h1 h2]

lemma chord_strictMono {k : ℕ} :
    Set.InjOn (chord k) (Finset.Icc 1 k : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  unfold chord at hab
  have hsin : Real.sin (Real.pi * (a : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) =
      Real.sin (Real.pi * (b : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by linarith
  have hm : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
  have ha_mem : Real.pi * (a : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have : 0 ≤ Real.pi * (a : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hm (by norm_num : (0 : ℝ) < 2)]
      have : (2 * a : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ 2 * k + 1)
      nlinarith [Real.pi_pos]
  have hb_mem : Real.pi * (b : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have : 0 ≤ Real.pi * (b : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hm (by norm_num : (0 : ℝ) < 2)]
      have : (2 * b : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ 2 * k + 1)
      nlinarith [Real.pi_pos]
  have heq := Real.injOn_sin ha_mem hb_mem hsin
  have hmul : Real.pi * (a : ℝ) = Real.pi * (b : ℝ) := by
    rwa [div_left_inj₀ (ne_of_gt hm)] at heq
  have hreal : (a : ℝ) = (b : ℝ) := mul_left_cancel₀ (ne_of_gt Real.pi_pos) hmul
  exact_mod_cast hreal

lemma chord_le_of_le {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) : chord k a ≤ chord k b := by
  unfold chord
  have hm : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
  have hle : Real.pi * (a : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤
      Real.pi * (b : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hm)
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith [Real.pi_pos]
  have ha_mem : Real.pi * (a : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have : 0 ≤ Real.pi * (a : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hm (by norm_num : (0 : ℝ) < 2)]
      have : (2 * a : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ 2 * k + 1)
      nlinarith [Real.pi_pos]
  have hb_mem : Real.pi * (b : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have : 0 ≤ Real.pi * (b : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hm (by norm_num : (0 : ℝ) < 2)]
      have : (2 * b : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ 2 * k + 1)
      nlinarith [Real.pi_pos]
  linarith [Real.strictMonoOn_sin.monotoneOn ha_mem hb_mem hle]

lemma chord_k_sq_ge_three {k : ℕ} (hk : 1 ≤ k) : 3 ≤ (chord k k) ^ 2 := by
  unfold chord
  have hm : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
  have h1 : Real.pi / 3 ≤ Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hm]
    have : ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 3 * k)
    nlinarith [Real.pi_pos]
  have h2 : Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm (by norm_num : (0 : ℝ) < 2)]
    have : (2 * k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ 2 * k + 1)
    nlinarith [Real.pi_pos]
  have hmem1 : Real.pi / 3 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hmem2 : Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hsin : Real.sqrt 3 / 2 ≤ Real.sin (Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
    rw [← Real.sin_pi_div_three]
    exact Real.strictMonoOn_sin.monotoneOn hmem1 hmem2 h1
  have hmul : Real.sqrt 3 ≤ 2 * Real.sin (Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by linarith
  have hsq : (Real.sqrt 3) ^ 2 ≤ (2 * Real.sin (Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ))) ^ 2 := by
    nlinarith [Real.sqrt_nonneg 3]
  rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq

noncomputable def hRad (k : ℕ) : ℝ :=
  Real.sqrt ((chord k k) ^ 2 - 1)

lemma hRad_sq {k : ℕ} (hk : 1 ≤ k) : (hRad k) ^ 2 = (chord k k) ^ 2 - 1 := by
  unfold hRad
  have h3 := chord_k_sq_ge_three hk
  exact Real.sq_sqrt (by linarith)

lemma hRad_pos {k : ℕ} (hk : 1 ≤ k) : 0 < hRad k := by
  unfold hRad
  have h3 := chord_k_sq_ge_three hk
  exact Real.sqrt_pos.mpr (by linarith)

noncomputable def epsVal (k : ℕ) : ℝ :=
  min (1 / 2) (chord k 1 / (4 * hRad k))

lemma epsVal_pos {k : ℕ} (hk : 1 ≤ k) : 0 < epsVal k := by
  unfold epsVal
  exact lt_min (by norm_num) (div_pos (chord_pos le_rfl hk) (by linarith [hRad_pos hk]))

lemma epsVal_le_half (k : ℕ) : epsVal k ≤ 1 / 2 := min_le_left _ _

lemma four_hRad_epsVal_le {k : ℕ} (hk : 1 ≤ k) : 4 * hRad k * epsVal k ≤ chord k 1 := by
  have hpos : 0 < 4 * hRad k := by linarith [hRad_pos hk]
  have hle : epsVal k ≤ chord k 1 / (4 * hRad k) := min_le_right _ _
  calc 4 * hRad k * epsVal k
      ≤ 4 * hRad k * (chord k 1 / (4 * hRad k)) := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
    _ = chord k 1 := mul_div_cancel₀ _ (ne_of_gt hpos)

noncomputable def uVec (d k r : ℕ) (j : Fin r) (a : Fin d) : ℝ :=
  if j.val = 0 then
    if a.val = 2 then 1 else 0
  else if j.val < d - 2 then
    if a.val = 2 then Real.sqrt (1 - (epsVal k) ^ 2)
    else if a.val = j.val + 2 then epsVal k
    else 0
  else
    let t := -(epsVal k) / ((j.val : ℝ) + 1)
    if a.val = 2 then Real.sqrt (1 - t ^ 2)
    else if a.val = 3 then t
    else 0

noncomputable def pts (d k n : ℕ) (v : Fin (2 * k + 1) ⊕ Fin (n - (2 * k + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm <|
    match v with
    | .inl i => fun a =>
        if a.val = 0 then Real.cos (theta k i.val)
        else if a.val = 1 then Real.sin (theta k i.val)
        else 0
    | .inr j => fun a => hRad k * uVec d k (n - (2 * k + 1)) j a

lemma pts_inl_apply {d k n : ℕ} (i : Fin (2 * k + 1)) (a : Fin d) :
    pts d k n (.inl i) a =
      if a.val = 0 then Real.cos (theta k i.val)
      else if a.val = 1 then Real.sin (theta k i.val)
      else 0 := rfl

lemma pts_inr_apply {d k n : ℕ} (j : Fin (n - (2 * k + 1))) (a : Fin d) :
    pts d k n (.inr j) a = hRad k * uVec d k (n - (2 * k + 1)) j a := rfl

lemma uVec_sum_sq {d k r : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) (j : Fin r) :
    ∑ a : Fin d, (uVec d k r j a) ^ 2 = 1 := by
  have heps : (epsVal k) ^ 2 ≤ 1 / 4 := by
    have h1 := epsVal_pos hk
    have h2 := epsVal_le_half k
    nlinarith
  have hi2 : (2 : ℕ) < d := by omega
  have hi3 : (3 : ℕ) < d := by omega
  unfold uVec
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨2, hi2⟩]
    · simp
    · intro a _ ha
      have : a.val ≠ 2 := fun h => ha (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj0, ↓reduceIte]
    by_cases hjd : j.val < d - 2
    · simp only [hjd, ↓reduceIte]
      have hj2 : j.val + 2 < d := by omega
      have hne : (⟨2, hi2⟩ : Fin d) ≠ ⟨j.val + 2, hj2⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      rw [Finset.sum_eq_add ⟨2, hi2⟩ ⟨j.val + 2, hj2⟩ hne]
      · simp only [↓reduceIte, show j.val + 2 ≠ 2 by omega]
        rw [Real.sq_sqrt (by linarith)]
        ring
      · intro a _ ⟨ha1, ha2⟩
        have h1 : a.val ≠ 2 := fun h => ha1 (Fin.ext h)
        have h2 : a.val ≠ j.val + 2 := fun h => ha2 (Fin.ext h)
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hjd, ↓reduceIte]
      set t := -(epsVal k) / ((j.val : ℝ) + 1)
      have ht2 : t ^ 2 ≤ (epsVal k) ^ 2 := by
        have hden : (1 : ℝ) ≤ (j.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
        have hsq : t ^ 2 = (epsVal k) ^ 2 / ((j.val : ℝ) + 1) ^ 2 := by
          dsimp [t]; rw [div_pow, neg_sq]
        rw [hsq]
        exact div_le_self (sq_nonneg _) (by nlinarith)
      have hne : (⟨2, hi2⟩ : Fin d) ≠ ⟨3, hi3⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      rw [Finset.sum_eq_add ⟨2, hi2⟩ ⟨3, hi3⟩ hne]
      · simp only [↓reduceIte, show (3 : ℕ) ≠ 2 by omega]
        rw [Real.sq_sqrt (by linarith)]
        ring
      · intro a _ ⟨ha1, ha2⟩
        have h1 : a.val ≠ 2 := fun h => ha1 (Fin.ext h)
        have h2 : a.val ≠ 3 := fun h => ha2 (Fin.ext h)
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h

lemma uVec_two_ge {d k r : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) (j : Fin r) :
    Real.sqrt (1 - (epsVal k) ^ 2) ≤ uVec d k r j ⟨2, by omega⟩ := by
  have heps : (epsVal k) ^ 2 ≤ 1 / 4 := by
    have h1 := epsVal_pos hk
    have h2 := epsVal_le_half k
    nlinarith
  unfold uVec
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    have : 1 - (epsVal k) ^ 2 ≤ 1 := by nlinarith
    calc Real.sqrt (1 - (epsVal k) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
      _ = 1 := Real.sqrt_one
  · simp only [hj0, ↓reduceIte]
    by_cases hjd : j.val < d - 2
    · simp [hjd]
    · simp only [hjd, ↓reduceIte]
      apply Real.sqrt_le_sqrt
      have hden : (1 : ℝ) ≤ (j.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
      have hsq : (-(epsVal k) / ((j.val : ℝ) + 1)) ^ 2 = (epsVal k) ^ 2 / ((j.val : ℝ) + 1) ^ 2 := by
        rw [div_pow, neg_sq]
      rw [hsq]
      have : (epsVal k) ^ 2 / ((j.val : ℝ) + 1) ^ 2 ≤ (epsVal k) ^ 2 :=
        div_le_self (sq_nonneg _) (by nlinarith)
      linarith

lemma uVec_injective {d k r : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) :
    Function.Injective (uVec d k r) := by
  intro j₁ j₂ heq
  have heps : 0 < epsVal k := epsVal_pos hk
  by_cases h1 : j₁.val = 0
  · by_cases h2 : j₂.val = 0
    · exact Fin.ext (by omega)
    · exfalso
      by_cases h2d : j₂.val < d - 2
      · have := congr_fun heq ⟨j₂.val + 2, by omega⟩
        unfold uVec at this
        simp only [h1, h2, h2d, ↓reduceIte, show j₂.val + 2 ≠ 2 by omega] at this
        linarith
      · have := congr_fun heq ⟨3, by omega⟩
        unfold uVec at this
        simp only [h1, h2, h2d, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega] at this
        have hpos : 0 < (j₂.val : ℝ) + 1 := by positivity
        have hneg : -(epsVal k) / ((j₂.val : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hpos
        linarith
  · by_cases h2 : j₂.val = 0
    · exfalso
      by_cases h1d : j₁.val < d - 2
      · have := congr_fun heq ⟨j₁.val + 2, by omega⟩
        unfold uVec at this
        simp only [h1, h2, h1d, ↓reduceIte, show j₁.val + 2 ≠ 2 by omega] at this
        linarith
      · have := congr_fun heq ⟨3, by omega⟩
        unfold uVec at this
        simp only [h1, h2, h1d, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega] at this
        have hpos : 0 < (j₁.val : ℝ) + 1 := by positivity
        have hneg : -(epsVal k) / ((j₁.val : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hpos
        linarith
    · by_cases h1d : j₁.val < d - 2
      · by_cases h2d : j₂.val < d - 2
        · have := congr_fun heq ⟨j₁.val + 2, by omega⟩
          unfold uVec at this
          simp only [h1, h2, h1d, h2d, ↓reduceIte, show j₁.val + 2 ≠ 2 by omega] at this
          by_contra hne
          have hne' : j₁.val + 2 ≠ j₂.val + 2 := fun h => hne (Fin.ext (by omega))
          simp only [hne', ↓reduceIte] at this
          linarith
        · exfalso
          have := congr_fun heq ⟨3, by omega⟩
          unfold uVec at this
          simp only [h1, h2, h1d, h2d, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega] at this
          have hpos : 0 < (j₂.val : ℝ) + 1 := by positivity
          have hneg : -(epsVal k) / ((j₂.val : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hpos
          split_ifs at this <;> linarith
      · by_cases h2d : j₂.val < d - 2
        · exfalso
          have := congr_fun heq ⟨3, by omega⟩
          unfold uVec at this
          simp only [h1, h2, h1d, h2d, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega] at this
          have hpos : 0 < (j₁.val : ℝ) + 1 := by positivity
          have hneg : -(epsVal k) / ((j₁.val : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hpos
          split_ifs at this <;> linarith
        · have := congr_fun heq ⟨3, by omega⟩
          unfold uVec at this
          simp only [h1, h2, h1d, h2d, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega] at this
          have hp1 : (0 : ℝ) < (j₁.val : ℝ) + 1 := by positivity
          have hp2 : (0 : ℝ) < (j₂.val : ℝ) + 1 := by positivity
          rw [div_eq_div_iff (ne_of_gt hp1) (ne_of_gt hp2)] at this
          have hreal : (j₁.val : ℝ) = (j₂.val : ℝ) := by nlinarith
          exact Fin.ext (by exact_mod_cast hreal)

lemma norm_sq_pts_inl {d k n : ℕ} (hd : 4 ≤ d) (i : Fin (2 * k + 1)) :
    ‖pts d k n (.inl i)‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hi0 : (0 : ℕ) < d := by omega
  have hi1 : (1 : ℕ) < d := by omega
  have hne : (⟨0, hi0⟩ : Fin d) ≠ ⟨1, hi1⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  rw [Finset.sum_eq_add ⟨0, hi0⟩ ⟨1, hi1⟩ hne]
  · simp only [pts_inl_apply, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
      Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq _
  · intro a _ ⟨ha0, ha1⟩
    have h0 : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
    have h1 : a.val ≠ 1 := fun h => ha1 (Fin.ext h)
    simp [pts_inl_apply, h0, h1]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

lemma norm_sq_pts_inr {d k n : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) (j : Fin (n - (2 * k + 1))) :
    ‖pts d k n (.inr j)‖ ^ 2 = (hRad k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∑ a : Fin d, ‖pts d k n (.inr j) a‖ ^ 2 =
      (hRad k) ^ 2 * ∑ a : Fin d, (uVec d k (n - (2 * k + 1)) j a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [pts_inr_apply, Real.norm_eq_abs, sq_abs]
    ring
  rw [h1, uVec_sum_sq hd hk j, mul_one]

lemma inner_pts_inl_inr {d k n : ℕ} (i : Fin (2 * k + 1)) (j : Fin (n - (2 * k + 1))) :
    inner ℝ (pts d k n (.inl i)) (pts d k n (.inr j)) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  simp only [pts_inl_apply, pts_inr_apply, RCLike.inner_apply, conj_trivial]
  by_cases ha0 : a.val = 0
  · simp [ha0, uVec]
  · by_cases ha1 : a.val = 1
    · simp [ha1, uVec]
    · simp [ha0, ha1]

lemma dist_pts_inl_inr {d k n : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k)
    (i : Fin (2 * k + 1)) (j : Fin (n - (2 * k + 1))) :
    dist (pts d k n (.inl i)) (pts d k n (.inr j)) = chord k k := by
  have hsq : dist (pts d k n (.inl i)) (pts d k n (.inr j)) ^ 2 = (chord k k) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_sq_pts_inl hd i, norm_sq_pts_inr hd hk j,
      inner_pts_inl_inr i j, hRad_sq hk]
    ring
  have h1 : 0 ≤ dist (pts d k n (.inl i)) (pts d k n (.inr j)) := dist_nonneg
  have h2 : 0 ≤ chord k k := le_of_lt (chord_pos hk le_rfl)
  nlinarith

lemma dist_pts_inl_inl {d k n : ℕ} (hd : 4 ≤ d) (i₁ i₂ : Fin (2 * k + 1)) :
    dist (pts d k n (.inl i₁)) (pts d k n (.inl i₂)) =
      2 * |Real.sin ((theta k i₁.val - theta k i₂.val) / 2)| := by
  have hinner : inner ℝ (pts d k n (.inl i₁)) (pts d k n (.inl i₂)) =
      Real.cos (theta k i₁.val - theta k i₂.val) := by
    rw [PiLp.inner_apply]
    have hi0 : (0 : ℕ) < d := by omega
    have hi1 : (1 : ℕ) < d := by omega
    have hne : (⟨0, hi0⟩ : Fin d) ≠ ⟨1, hi1⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    rw [Finset.sum_eq_add ⟨0, hi0⟩ ⟨1, hi1⟩ hne]
    · simp only [pts_inl_apply, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
        RCLike.inner_apply, conj_trivial]
      rw [Real.cos_sub]
      ring
    · intro a _ ⟨ha0, ha1⟩
      have h0 : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
      have h1 : a.val ≠ 1 := fun h => ha1 (Fin.ext h)
      simp [pts_inl_apply, h0, h1]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsq : dist (pts d k n (.inl i₁)) (pts d k n (.inl i₂)) ^ 2 =
      (2 * |Real.sin ((theta k i₁.val - theta k i₂.val) / 2)|) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_sq_pts_inl hd i₁, norm_sq_pts_inl hd i₂, hinner]
    have hcos : Real.cos (theta k i₁.val - theta k i₂.val) =
        1 - 2 * (Real.sin ((theta k i₁.val - theta k i₂.val) / 2)) ^ 2 := by
      have := Real.cos_two_mul ((theta k i₁.val - theta k i₂.val) / 2)
      have h2 : 2 * ((theta k i₁.val - theta k i₂.val) / 2) = theta k i₁.val - theta k i₂.val := by ring
      rw [h2] at this
      have hsc := Real.sin_sq_add_cos_sq ((theta k i₁.val - theta k i₂.val) / 2)
      linarith
    rw [hcos, mul_pow, sq_abs]
    ring
  have h1 : 0 ≤ dist (pts d k n (.inl i₁)) (pts d k n (.inl i₂)) := dist_nonneg
  have h2 : 0 ≤ 2 * |Real.sin ((theta k i₁.val - theta k i₂.val) / 2)| := by positivity
  nlinarith

lemma dist_pts_inl_inl_eq_chord {d k n : ℕ} (hd : 4 ≤ d) {i₁ i₂ : Fin (2 * k + 1)} (hne : i₁ ≠ i₂) :
    ∃ j ∈ Finset.Icc 1 k, dist (pts d k n (.inl i₁)) (pts d k n (.inl i₂)) = chord k j := by
  rw [dist_pts_inl_inl hd i₁ i₂]
  set δ := if i₁.val ≤ i₂.val then i₂.val - i₁.val else i₁.val - i₂.val
  have hδ1 : 1 ≤ δ := by
    dsimp [δ]
    split_ifs <;> have : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h) <;> omega
  have hδ2 : δ ≤ 2 * k := by
    dsimp [δ]
    split_ifs <;> omega
  have hdiff : |(theta k i₁.val - theta k i₂.val) / 2| = Real.pi * (δ : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
    unfold theta
    dsimp [δ]
    split_ifs with hle
    · have hneg : (2 * Real.pi * (i₁.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ) -
          2 * Real.pi * (i₂.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) / 2 =
          -(Real.pi * ((i₂.val - i₁.val : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hle]; ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
    · have hlt : i₂.val < i₁.val := by omega
      have hpos : (2 * Real.pi * (i₁.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ) -
          2 * Real.pi * (i₂.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) / 2 =
          Real.pi * ((i₁.val - i₂.val : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]; ring
      rw [hpos, abs_of_nonneg (by positivity)]
  have habs_sin : |Real.sin ((theta k i₁.val - theta k i₂.val) / 2)| =
      |Real.sin (Real.pi * (δ : ℝ) / ((2 * k + 1 : ℕ) : ℝ))| := by
    rw [← hdiff]
    rcases le_or_gt 0 ((theta k i₁.val - theta k i₂.val) / 2) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.sin_neg, abs_neg]
  rw [habs_sin]
  by_cases hδk : δ ≤ k
  · refine ⟨δ, Finset.mem_Icc.mpr ⟨hδ1, hδk⟩, ?_⟩
    unfold chord
    have hpos : 0 < Real.sin (Real.pi * (δ : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
      have := chord_pos hδ1 hδk
      unfold chord at this
      linarith
    rw [abs_of_pos hpos]
  · refine ⟨2 * k + 1 - δ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    unfold chord
    have hcompl : Real.pi * ((2 * k + 1 - δ : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) =
        Real.pi - Real.pi * (δ : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
      have hle : δ ≤ 2 * k + 1 := by omega
      have hm : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hle]
      field_simp
    rw [hcompl, Real.sin_pi_sub]
    have hpos : 0 < Real.sin (Real.pi * ((2 * k + 1 - δ : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
      have := chord_pos (by omega : 1 ≤ 2 * k + 1 - δ) (by omega : 2 * k + 1 - δ ≤ k)
      unfold chord at this
      linarith
    rw [hcompl, Real.sin_pi_sub] at hpos
    rw [abs_of_pos hpos]

lemma dist_pts_inr_inr_lt {d k n : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k)
    (j₁ j₂ : Fin (n - (2 * k + 1))) :
    dist (pts d k n (.inr j₁)) (pts d k n (.inr j₂)) < chord k 1 := by
  have heps_pos : 0 < epsVal k := epsVal_pos hk
  have heps_half : epsVal k ≤ 1 / 2 := epsVal_le_half k
  have hh_pos : 0 < hRad k := hRad_pos hk
  set e₂ : EuclideanSpace ℝ (Fin d) :=
    (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a => if a.val = 2 then hRad k else 0)
  have he₂_norm : ‖e₂‖ ^ 2 = (hRad k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single ⟨2, by omega⟩]
    · simp [e₂]
    · intro a _ ha
      have : a.val ≠ 2 := fun h => ha (Fin.ext h)
      simp [e₂, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdist_e₂ : ∀ j : Fin (n - (2 * k + 1)),
      dist (pts d k n (.inr j)) e₂ < 2 * hRad k * epsVal k := by
    intro j
    have hinner : inner ℝ (pts d k n (.inr j)) e₂ =
        (hRad k) ^ 2 * uVec d k (n - (2 * k + 1)) j ⟨2, by omega⟩ := by
      rw [PiLp.inner_apply]
      rw [Finset.sum_eq_single ⟨2, by omega⟩]
      · simp only [pts_inr_apply, e₂, toLp_apply, ↓reduceIte,
          RCLike.inner_apply, conj_trivial]
        ring
      · intro a _ ha
        have : a.val ≠ 2 := fun h => ha (Fin.ext h)
        simp [e₂, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsq : dist (pts d k n (.inr j)) e₂ ^ 2 < (2 * hRad k * epsVal k) ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, norm_sq_pts_inr hd hk j, he₂_norm, hinner]
      have hge := uVec_two_ge (r := n - (2 * k + 1)) hd hk j
      have hsqrt : 1 - (epsVal k) ^ 2 < Real.sqrt (1 - (epsVal k) ^ 2) := by
        have hpos : 0 < 1 - (epsVal k) ^ 2 := by nlinarith
        have hlt1 : 1 - (epsVal k) ^ 2 < 1 := by nlinarith
        have hsq1 : (1 - (epsVal k) ^ 2) ^ 2 < 1 - (epsVal k) ^ 2 := by nlinarith
        have hsq2 : (1 - (epsVal k) ^ 2) ^ 2 < (Real.sqrt (1 - (epsVal k) ^ 2)) ^ 2 := by
          rwa [Real.sq_sqrt (le_of_lt hpos)]
        nlinarith [Real.sqrt_nonneg (1 - (epsVal k) ^ 2)]
      have hlt_u : 1 - (epsVal k) ^ 2 < uVec d k (n - (2 * k + 1)) j ⟨2, by omega⟩ :=
        lt_of_lt_of_le hsqrt hge
      have hh2 : 0 < (hRad k) ^ 2 := sq_pos_of_pos hh_pos
      have he2 : 0 < (epsVal k) ^ 2 := sq_pos_of_pos heps_pos
      nlinarith
    have h1 : 0 ≤ dist (pts d k n (.inr j)) e₂ := dist_nonneg
    have h2 : 0 < 2 * hRad k * epsVal k := by positivity
    nlinarith
  calc dist (pts d k n (.inr j₁)) (pts d k n (.inr j₂))
      ≤ dist (pts d k n (.inr j₁)) e₂ + dist e₂ (pts d k n (.inr j₂)) := dist_triangle _ _ _
    _ = dist (pts d k n (.inr j₁)) e₂ + dist (pts d k n (.inr j₂)) e₂ := by rw [dist_comm e₂]
    _ < 2 * hRad k * epsVal k + 2 * hRad k * epsVal k := add_lt_add (hdist_e₂ j₁) (hdist_e₂ j₂)
    _ = 4 * hRad k * epsVal k := by ring
    _ ≤ chord k 1 := four_hRad_epsVal_le hk

lemma affineSpan_pts_eq_top {d k n : ℕ} (hd : 4 ≤ d) (hk : 1 ≤ k) (hn : 2 * k + d ≤ n) :
    affineSpan ℝ (Set.range (pts d k n)) = ⊤ := by
  set W := vectorSpan ℝ (Set.range (pts d k n))
  have hsub_mem : ∀ u v, pts d k n u - pts d k n v ∈ W := fun u v =>
    vsub_mem_vectorSpan ℝ ⟨u, rfl⟩ ⟨v, rfl⟩
  let std (a : Fin d) : EuclideanSpace ℝ (Fin d) :=
    (WithLp.equiv 2 (Fin d → ℝ)).symm (fun b => if b = a then 1 else 0)
  have hstd_span : ∀ a : Fin d, std a ∈ W := by
    have h0 : std ⟨0, by omega⟩ ∈ W ∧ std ⟨1, by omega⟩ ∈ W := by
      set t1 := theta k 1
      have ht1_pos : 0 < t1 := by
        unfold t1 theta; positivity
      have ht1_lt : t1 < Real.pi := by
        unfold t1 theta
        have hm : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
        rw [div_lt_iff₀ hm]
        simp only [Nat.cast_one, mul_one]
        have : (2 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < 2 * k + 1)
        nlinarith [Real.pi_pos]
      have hsin1 : 0 < Real.sin t1 := Real.sin_pos_of_pos_of_lt_pi ht1_pos ht1_lt
      have hcos1 : Real.cos t1 < 1 := by
        have hsq := Real.sin_sq_add_cos_sq t1
        nlinarith
      have hdet : 0 < 2 * Real.sin t1 * (1 - Real.cos t1) := by nlinarith
      set v1 := pts d k n (.inl ⟨1, by omega⟩) - pts d k n (.inl ⟨0, by omega⟩)
      set v2 := pts d k n (.inl ⟨2, by omega⟩) - pts d k n (.inl ⟨0, by omega⟩)
      have hv1 : v1 ∈ W := hsub_mem _ _
      have hv2 : v2 ∈ W := hsub_mem _ _
      have ht1_eq : theta k 1 = t1 := rfl
      have ht2 : theta k 2 = 2 * t1 := by unfold t1 theta; ring
      have ht0 : theta k 0 = 0 := by unfold theta; simp
      have hcomb0 : (Real.sin (2 * t1) • v1 - Real.sin t1 • v2) =
          (2 * Real.sin t1 * (1 - Real.cos t1)) • std ⟨0, by omega⟩ := by
        ext a
        simp only [v1, v2, std, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          pts_inl_apply, toLp_apply, ht0, ht1_eq, ht2,
          Real.cos_zero, Real.sin_zero]
        by_cases ha0 : a.val = 0
        · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
          simp only [ha_eq, ↓reduceIte, Real.sin_two_mul, Real.cos_two_mul]
          ring
        · have ha_ne : a ≠ ⟨0, by omega⟩ := fun h => ha0 (congr_arg Fin.val h)
          by_cases ha1 : a.val = 1
          · simp only [ha1, ha_ne, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
            ring
          · simp [ha0, ha1, ha_ne]
      have hcomb1 : (-(Real.cos (2 * t1) - 1) • v1 + (Real.cos t1 - 1) • v2) =
          (2 * Real.sin t1 * (1 - Real.cos t1)) • std ⟨1, by omega⟩ := by
        ext a
        simp only [v1, v2, std, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, pts_inl_apply, toLp_apply, ht0, ht1_eq, ht2,
          Real.cos_zero, Real.sin_zero]
        by_cases ha0 : a.val = 0
        · have ha_ne : a ≠ ⟨1, by omega⟩ := fun h => by
            have := congr_arg Fin.val h; dsimp at this; omega
          simp only [ha0, ha_ne, ↓reduceIte]
          ring
        · by_cases ha1 : a.val = 1
          · have ha_eq : a = ⟨1, by omega⟩ := Fin.ext ha1
            simp only [ha_eq, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
              Real.sin_two_mul, Real.cos_two_mul]
            have hsc := Real.sin_sq_add_cos_sq t1
            nlinarith
          · have ha_ne : a ≠ ⟨1, by omega⟩ := fun h => ha1 (congr_arg Fin.val h)
            simp [ha0, ha1, ha_ne]
      have hmem0 : std ⟨0, by omega⟩ ∈ W := by
        have hmem := W.sub_mem (W.smul_mem (Real.sin (2 * t1)) hv1) (W.smul_mem (Real.sin t1) hv2)
        rw [hcomb0] at hmem
        have := W.smul_mem (2 * Real.sin t1 * (1 - Real.cos t1))⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hdet), one_smul] at this
      have hmem1 : std ⟨1, by omega⟩ ∈ W := by
        have hmem := W.add_mem (W.smul_mem (-(Real.cos (2 * t1) - 1)) hv1) (W.smul_mem (Real.cos t1 - 1) hv2)
        rw [hcomb1] at hmem
        have := W.smul_mem (2 * Real.sin t1 * (1 - Real.cos t1))⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hdet), one_smul] at this
      exact ⟨hmem0, hmem1⟩
    have h2 : std ⟨2, by omega⟩ ∈ W := by
      have hr0 : 0 < n - (2 * k + 1) := by omega
      have hdiff : pts d k n (.inr ⟨0, hr0⟩) - pts d k n (.inl ⟨0, by omega⟩) =
          hRad k • std ⟨2, by omega⟩ - std ⟨0, by omega⟩ := by
        ext a
        simp only [std, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pts_inr_apply,
          pts_inl_apply, toLp_apply, theta, Nat.cast_zero,
          mul_zero, zero_div, Real.cos_zero, Real.sin_zero, uVec, ↓reduceIte]
        by_cases ha0 : a.val = 0
        · have heq0 : a = ⟨0, by omega⟩ := Fin.ext ha0
          simp [heq0]
        · by_cases ha2 : a.val = 2
          · have heq2 : a = ⟨2, by omega⟩ := Fin.ext ha2
            simp [heq2]
          · have hne0 : a ≠ ⟨0, by omega⟩ := fun h => ha0 (congr_arg Fin.val h)
            have hne2 : a ≠ ⟨2, by omega⟩ := fun h => ha2 (congr_arg Fin.val h)
            by_cases ha1 : a.val = 1 <;> simp [ha0, ha1, ha2, hne0, hne2]
      have hmem := hsub_mem (.inr ⟨0, hr0⟩) (.inl ⟨0, by omega⟩)
      rw [hdiff] at hmem
      have hhe2 : hRad k • std ⟨2, by omega⟩ ∈ W := by
        have := W.add_mem hmem h0.1
        simpa using this
      have := W.smul_mem (hRad k)⁻¹ hhe2
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt (hRad_pos hk)), one_smul] at this
    intro a
    by_cases ha0 : a.val = 0
    · have : a = ⟨0, by omega⟩ := Fin.ext ha0; rw [this]; exact h0.1
    · by_cases ha1 : a.val = 1
      · have : a = ⟨1, by omega⟩ := Fin.ext ha1; rw [this]; exact h0.2
      · by_cases ha2 : a.val = 2
        · have : a = ⟨2, by omega⟩ := Fin.ext ha2; rw [this]; exact h2
        · have hj1 : 1 ≤ a.val - 2 := by omega
          have hjd : a.val - 2 < d - 2 := by omega
          have hjr : a.val - 2 < n - (2 * k + 1) := by omega
          have hr0 : 0 < n - (2 * k + 1) := by omega
          have hdiff : pts d k n (.inr ⟨a.val - 2, hjr⟩) - pts d k n (.inr ⟨0, hr0⟩) =
              (hRad k * (Real.sqrt (1 - (epsVal k) ^ 2) - 1)) • std ⟨2, by omega⟩ +
              (hRad k * epsVal k) • std a := by
            ext b
            simp only [std, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              pts_inr_apply, toLp_apply, uVec,
              show a.val - 2 ≠ 0 by omega, hjd, ↓reduceIte, show a.val - 2 + 2 = a.val by omega]
            by_cases hb2 : b.val = 2
            · have hbe2 : b = ⟨2, by omega⟩ := Fin.ext hb2
              have h2a : (⟨2, by omega⟩ : Fin d) ≠ a := fun h => ha2 (by rw [← h])
              simp only [hbe2, h2a, ↓reduceIte]
              ring
            · have hbne2 : b ≠ ⟨2, by omega⟩ := fun h => hb2 (congr_arg Fin.val h)
              by_cases hba : b = a
              · subst hba
                simp only [hb2, hbne2, ↓reduceIte]
                ring
              · have hbva : b.val ≠ a.val := fun h => hba (Fin.ext h)
                simp [hb2, hbne2, hba, hbva]
          have hmem := hsub_mem (.inr ⟨a.val - 2, hjr⟩) (.inr ⟨0, hr0⟩)
          rw [hdiff] at hmem
          have hmem_a : (hRad k * epsVal k) • std a ∈ W := by
            have := W.sub_mem hmem (W.smul_mem (hRad k * (Real.sqrt (1 - (epsVal k) ^ 2) - 1)) h2)
            simpa using this
          have hpos : 0 < hRad k * epsVal k := mul_pos (hRad_pos hk) (epsVal_pos hk)
          have := W.smul_mem (hRad k * epsVal k)⁻¹ hmem_a
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul] at this
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ a : Fin d, x a • std a := by
      ext b
      simp [std, Finset.sum_apply]
    rw [hx]
    exact W.sum_mem (fun a _ => W.smul_mem (x a) (hstd_span a))
  rw [eq_top_iff]
  intro x _
  have h0mem : pts d k n (.inl ⟨0, by omega⟩) ∈ affineSpan ℝ (Set.range (pts d k n)) :=
    subset_affineSpan ℝ _ ⟨_, rfl⟩
  have hsub : x - pts d k n (.inl ⟨0, by omega⟩) ∈ (affineSpan ℝ (Set.range (pts d k n))).direction := by
    rw [direction_affineSpan]
    change x - pts d k n (.inl ⟨0, by omega⟩) ∈ W
    rw [hW_top]
    trivial
  have := AffineSubspace.vadd_mem_of_mem_direction hsub h0mem
  simpa [vadd_eq_add] using this

end PolytopeLargeDistancesProof

theorem Conjectures.CenterManuscripts.PolytopeLargeDistances : (by
  classical
  exact ∀ d k n : ℕ, 4 ≤ d → 1 ≤ k → 2*k+d ≤ n → let V := Fin (2*k+1) ⊕ Fin (n-(2*k+1)); ∃ (p : V → EuclideanSpace ℝ (Fin d)) (D : Finset ℝ) (G : SimpleGraph V), Function.Injective p ∧ affineSpan ℝ (Set.range p) = ⊤ ∧ (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧ D.card = k ∧ (∀ t ∈ D, 0 < t ∧ ∃ i j, dist (p i) (p j) = t) ∧ (∀ i j, dist (p i) (p j) ∉ D → ∀ t ∈ D, dist (p i) (p j) < t) ∧ (∀ i j, (G.Adj i j ↔ i ≠ j ∧ dist (p i) (p j) ∈ D)) ∧ G.chromaticNumber = ↑(2*k+2 : ℕ) ∧ (∀ i j, i ≠ j → G.Adj (.inl i) (.inl j)) ∧ (∀ i j, ¬ G.Adj (.inr i) (.inr j)) ∧ ∀ i j, G.Adj (.inl i) (.inr j)) := by
  classical
  open PolytopeLargeDistancesProof in
  intro d k n hd hk hn
  set V := Fin (2 * k + 1) ⊕ Fin (n - (2 * k + 1))
  set p : V → EuclideanSpace ℝ (Fin d) := pts d k n
  set D : Finset ℝ := (Finset.Icc 1 k).image (chord k)
  let G : SimpleGraph V := {
    Adj := fun u v => u ≠ v ∧ dist (p u) (p v) ∈ D
    symm := ⟨fun u v ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [dist_comm]⟩⟩
    loopless := ⟨fun u ⟨h, _⟩ => h rfl⟩
  }
  have hD_min : ∀ t ∈ D, chord k 1 ≤ t := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    exact chord_le_of_le hj1 hjk
  have hinj : Function.Injective p := by
    intro u v huv
    cases u with
    | inl i₁ =>
      cases v with
      | inl i₂ =>
        by_contra hne
        have hne' : i₁ ≠ i₂ := fun h => hne (by rw [h])
        rcases dist_pts_inl_inl_eq_chord (n := n) hd hne' with ⟨j, hj, hdist⟩
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
        have hpos := chord_pos hj1 hjk
        have hzero : dist (p (.inl i₁)) (p (.inl i₂)) = 0 := by rw [huv, dist_self]
        linarith
      | inr j =>
        exfalso
        have hdist := dist_pts_inl_inr (n := n) hd hk i₁ j
        have hpos := chord_pos hk le_rfl
        have hzero : dist (p (.inl i₁)) (p (.inr j)) = 0 := by rw [huv, dist_self]
        linarith
    | inr j₁ =>
      cases v with
      | inl i =>
        exfalso
        have hdist := dist_pts_inl_inr (n := n) hd hk i j₁
        have hpos := chord_pos hk le_rfl
        have hzero : dist (p (.inl i)) (p (.inr j₁)) = 0 := by rw [huv, dist_self]
        linarith
      | inr j₂ =>
        congr 1
        apply uVec_injective (d := d) (k := k) hd hk
        ext a
        have ha : hRad k * uVec d k (n - (2 * k + 1)) j₁ a =
            hRad k * uVec d k (n - (2 * k + 1)) j₂ a := congr_fun (congr_arg (WithLp.equiv 2 _) huv) a
        exact mul_left_cancel₀ (ne_of_gt (hRad_pos hk)) ha
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := affineSpan_pts_eq_top hd hk hn
  have hext : (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p := by
    apply Set.Subset.antisymm extremePoints_convexHull_subset
    rintro _ ⟨v, rfl⟩
    refine extremePoint_of_strict_linear_max ⟨v, rfl⟩ (innerSL ℝ (p v)).toLinearMap ?_
    rintro _ ⟨w, rfl⟩ hne
    have hdist_pos : 0 < dist (p v) (p w) ^ 2 := sq_pos_of_pos (dist_pos.mpr hne.symm)
    have hnorm : ‖p v - p w‖ ^ 2 = ‖p v‖ ^ 2 - 2 * inner ℝ (p v) (p w) + ‖p w‖ ^ 2 :=
      norm_sub_sq_real (p v) (p w)
    rw [dist_eq_norm] at hdist_pos
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    cases v with
    | inl i =>
      have hv1 := norm_sq_pts_inl (n := n) hd i
      have hvv : inner ℝ (p (.inl i)) (p (.inl i)) = 1 := by
        rw [real_inner_self_eq_norm_sq]; exact hv1
      cases w with
      | inl i' =>
        have hw1 := norm_sq_pts_inl (n := n) hd i'
        linarith
      | inr j =>
        rw [inner_pts_inl_inr i j, hvv]
        norm_num
    | inr j =>
      have hv1 := norm_sq_pts_inr (n := n) hd hk j
      have hvv : inner ℝ (p (.inr j)) (p (.inr j)) = (hRad k) ^ 2 := by
        rw [real_inner_self_eq_norm_sq]; exact hv1
      have hhpos : 0 < (hRad k) ^ 2 := sq_pos_of_pos (hRad_pos hk)
      cases w with
      | inl i =>
        rw [real_inner_comm, inner_pts_inl_inr i j, hvv]
        exact hhpos
      | inr j' =>
        have hw1 := norm_sq_pts_inr (n := n) hd hk j'
        linarith
  have hD_card : D.card = k := by
    rw [Finset.card_image_of_injOn chord_strictMono, Nat.card_Icc]
    omega
  have hD_mem : ∀ t ∈ D, 0 < t ∧ ∃ i j, dist (p i) (p j) = t := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    refine ⟨chord_pos hj1 hjk, .inl ⟨0, by omega⟩, .inl ⟨j, by omega⟩, ?_⟩
    rw [dist_pts_inl_inl hd]
    unfold theta chord
    have harg : (2 * Real.pi * ((0 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) -
        2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) / 2 =
        -(Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by simp; ring
    rw [harg, Real.sin_neg, abs_neg]
    have hpos : 0 < Real.sin (Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
      have := chord_pos hj1 hjk; unfold chord at this; linarith
    rw [abs_of_pos hpos]
  have hnotD : ∀ u v, dist (p u) (p v) ∉ D → ∀ t ∈ D, dist (p u) (p v) < t := by
    intro u v hnot t ht
    have ht_ge := hD_min t ht
    cases u with
    | inl i₁ =>
      cases v with
      | inl i₂ =>
        by_cases heq : i₁ = i₂
        · subst heq; rw [dist_self]; linarith [chord_pos le_rfl hk]
        · exfalso
          rcases dist_pts_inl_inl_eq_chord (n := n) hd heq with ⟨j, hj, hdist⟩
          exact hnot (hdist ▸ Finset.mem_image_of_mem _ hj)
      | inr j =>
        exfalso
        have hdist := dist_pts_inl_inr (n := n) hd hk i₁ j
        exact hnot (hdist ▸ Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩))
    | inr j₁ =>
      cases v with
      | inl i =>
        exfalso
        rw [dist_comm] at hnot
        have hdist := dist_pts_inl_inr (n := n) hd hk i j₁
        exact hnot (hdist ▸ Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩))
      | inr j₂ =>
        exact lt_of_lt_of_le (dist_pts_inr_inr_lt hd hk j₁ j₂) ht_ge
  have hadj_inl_inl : ∀ i₁ i₂, i₁ ≠ i₂ → G.Adj (.inl i₁) (.inl i₂) := by
    intro i₁ i₂ hne
    refine ⟨fun h => hne (Sum.inl.inj h), ?_⟩
    rcases dist_pts_inl_inl_eq_chord (n := n) hd hne with ⟨j, hj, hdist⟩
    exact hdist ▸ Finset.mem_image_of_mem _ hj
  have hadj_inr_inr : ∀ j₁ j₂, ¬ G.Adj (.inr j₁) (.inr j₂) := by
    intro j₁ j₂ ⟨_, hmem⟩
    have hlt := dist_pts_inr_inr_lt (n := n) hd hk j₁ j₂
    have hge := hD_min _ hmem
    linarith
  have hadj_inl_inr : ∀ i j, G.Adj (.inl i) (.inr j) := by
    intro i j
    refine ⟨Sum.inl_ne_inr, ?_⟩
    have hdist := dist_pts_inl_inr (n := n) hd hk i j
    exact hdist ▸ Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  have hchrom : G.chromaticNumber = ↑(2 * k + 2 : ℕ) := by
    apply le_antisymm
    · let col : G.Coloring (Fin (2 * k + 2)) :=
        SimpleGraph.Coloring.mk
          (fun v => match v with
            | .inl i => ⟨i.val, by omega⟩
            | .inr _ => ⟨2 * k + 1, by omega⟩)
          (by
            intro u v huv
            cases u with
            | inl i₁ =>
              cases v with
              | inl i₂ =>
                intro heq
                dsimp at heq
                exact huv.1 (by rw [Fin.ext (Fin.mk.inj heq)])
              | inr j =>
                intro heq
                dsimp at heq
                have := congr_arg Fin.val heq
                dsimp at this
                omega
            | inr j₁ =>
              cases v with
              | inl i =>
                intro heq
                dsimp at heq
                have := congr_arg Fin.val heq
                dsimp at this
                omega
              | inr j₂ =>
                exact absurd huv (hadj_inr_inr j₁ j₂))
      exact SimpleGraph.Colorable.chromaticNumber_le ⟨col⟩
    · have hr0 : 0 < n - (2 * k + 1) := by omega
      let emb : Fin (2 * k + 2) → V := fun a =>
        if h : a.val < 2 * k + 1 then .inl ⟨a.val, h⟩ else .inr ⟨0, hr0⟩
      refine SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) emb ?_
      intro a b hab
      dsimp only [emb]
      split_ifs with ha hb hb
      · exact hadj_inl_inl _ _ (fun h => hab (Fin.ext (Fin.mk.inj h)))
      · exact hadj_inl_inr _ _
      · exact (hadj_inl_inr _ _).symm
      · exfalso
        have : a.val = b.val := by omega
        exact hab (Fin.ext this)
  exact ⟨p, D, G, hinj, hspan, hext, hD_card, hD_mem, hnotD, fun _ _ => Iff.rfl,
    hchrom, hadj_inl_inl, hadj_inr_inr, hadj_inl_inr⟩
