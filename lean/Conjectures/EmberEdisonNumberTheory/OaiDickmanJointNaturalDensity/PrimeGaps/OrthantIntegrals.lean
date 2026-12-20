import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeGaps.ProfileVariance

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/LevelMoments.lean
Apache License 2.0.
-/

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

theorem levelFunction_weighted (g chi : ℝ → ℝ) {lambda r : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (k : ℝ) (j : ℕ) (t : Fin j → ℝ) :
    Real.sqrt (alpha lambda j) * levelFunction g chi lambda k r j t =
      ((-1:ℝ)^j / Real.sqrt r) * productProfile g k j t * chi (coordinateSum t) := by
  have ha : Real.sqrt (alpha lambda j) ≠ 0 := (Real.sqrt_pos.mpr (alpha_pos hlambda j)).ne'
  have hr0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  unfold levelFunction
  field_simp

theorem levelFunction_pair_weighted (g chi : ℝ → ℝ) {lambda k r : ℝ}
    (hlambda : 0 < lambda) (hk : 0 < k) (hr : 0 < r) (j : ℕ) (t : Fin j → ℝ) :
    Real.sqrt (alpha lambda j) *
      (levelFunction g chi lambda k r j t +
        deleteCoordinate (levelFunction g chi lambda k r (j+1)) t) =
      ((-1:ℝ)^j / Real.sqrt r) * productProfile g k j t *
        cancellationBracket g chi lambda k j (coordinateSum t) := by
  rw [mul_add, levelFunction_weighted g chi hlambda hr, levelFunction_delete hk]
  have hr0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have ha1 : Real.sqrt (alpha lambda (j+1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (alpha_pos hlambda (j+1))).ne'
  have hratio := sqrt_alpha_succ_ratio hlambda hk j
  unfold cancellationBracket
  rw [← hratio, pow_succ]
  field_simp
  ring

theorem sign_pow_sq (j : ℕ) : ((-1:ℝ)^j)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp

theorem levelFunction_sq (g chi : ℝ → ℝ) {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 ≤ k) (j : ℕ) (t : Fin j → ℝ) :
    alpha lambda j * levelFunction g chi lambda k r j t^2 =
      (1/r) * (productDensity (scaledProfileDensity g k) j t * chi (coordinateSum t)^2) := by
  have h := congrArg (fun x : ℝ => x^2) (levelFunction_weighted g chi hlambda hr k j t)
  simp only [mul_pow, div_pow, Real.sq_sqrt (alpha_pos hlambda j).le,
    Real.sq_sqrt hr.le, productProfile_sq g hk, sign_pow_sq] at h
  simpa only [mul_assoc] using h

theorem levelFunction_pair_sq (g chi : ℝ → ℝ) {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 < k) (j : ℕ) (t : Fin j → ℝ) :
    alpha lambda j * (levelFunction g chi lambda k r j t +
      deleteCoordinate (levelFunction g chi lambda k r (j+1)) t)^2 =
      (1/r) * (productDensity (scaledProfileDensity g k) j t *
        cancellationBracket g chi lambda k j (coordinateSum t)^2) := by
  have h := congrArg (fun x : ℝ => x^2) (levelFunction_pair_weighted g chi hlambda hk hr j t)
  simp only [mul_pow, div_pow, Real.sq_sqrt (alpha_pos hlambda j).le,
    Real.sq_sqrt hr.le, productProfile_sq g hk.le, sign_pow_sq] at h
  simpa only [mul_assoc] using h

noncomputable def l2Mass {j : ℕ} (f : (Fin j → ℝ) → ℝ) : ℝ := ∫ t, f t^2

theorem l2Mass_nonneg {j : ℕ} (f : (Fin j → ℝ) → ℝ) : 0 ≤ l2Mass f :=
  integral_nonneg fun t => sq_nonneg (f t)

theorem levelFunction_l2Mass (g chi : ℝ → ℝ) {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 ≤ k) (j : ℕ) :
    alpha lambda j * l2Mass (levelFunction g chi lambda k r j) =
      (1/r) * (∫ t : Fin j → ℝ,
        productDensity (scaledProfileDensity g k) j t * chi (coordinateSum t)^2) := by
  unfold l2Mass
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (levelFunction_sq g chi hlambda hr hk j))

theorem levelFunction_pair_l2Mass (g chi : ℝ → ℝ) {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 < k) (j : ℕ) :
    alpha lambda j * l2Mass (fun t => levelFunction g chi lambda k r j t +
      deleteCoordinate (levelFunction g chi lambda k r (j+1)) t) =
      (1/r) * (∫ t : Fin j → ℝ, productDensity (scaledProfileDensity g k) j t *
        cancellationBracket g chi lambda k j (coordinateSum t)^2) := by
  unfold l2Mass
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (levelFunction_pair_sq g chi hlambda hr hk j))

theorem levelFunction_delete_sq (g chi : ℝ → ℝ) {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 < k) (j : ℕ) (t : Fin j → ℝ) :
    alpha lambda j * (deleteCoordinate (levelFunction g chi lambda k r (j+1)) t)^2 =
      (1/r) * (productDensity (scaledProfileDensity g k) j t *
        ((Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) *
          cutoffDeletion g chi k (coordinateSum t))^2) := by
  have heq : Real.sqrt (alpha lambda j) *
      deleteCoordinate (levelFunction g chi lambda k r (j+1)) t =
      - (((-1:ℝ)^j / Real.sqrt r) * productProfile g k j t *
        ((Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) *
          cutoffDeletion g chi k (coordinateSum t))) := by
    calc
      _ = Real.sqrt (alpha lambda j) * (levelFunction g chi lambda k r j t +
        deleteCoordinate (levelFunction g chi lambda k r (j+1)) t) -
        Real.sqrt (alpha lambda j) * levelFunction g chi lambda k r j t := by ring
      _ = _ := by
        rw [levelFunction_pair_weighted g chi hlambda hk hr,
          levelFunction_weighted g chi hlambda hr]
        unfold cancellationBracket
        ring
  have h := congrArg (fun x : ℝ => x^2) heq
  rw [mul_pow, Real.sq_sqrt (alpha_pos hlambda j).le, neg_sq] at h
  have hright : (((-1:ℝ)^j / Real.sqrt r) * productProfile g k j t)^2 =
      (1/r) * productDensity (scaledProfileDensity g k) j t := by
    rw [mul_pow, div_pow, Real.sq_sqrt hr.le, productProfile_sq g hk.le, sign_pow_sq]
  rw [mul_pow, hright] at h
  simpa only [mul_assoc] using h

theorem scaled_cutoffDeletion_bounds {g chi : ℝ → ℝ} {lambda k : ℝ}
    (hlambda : 0 < lambda) (hk : 0 < k) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgn : ∀ u, 0 ≤ g u) (hgi : (∫ u, g u) = Real.sqrt lambda)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (j : ℕ) (hjk : (j:ℝ)+1 ≤ k) (s : ℝ) :
    0 ≤ (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * cutoffDeletion g chi k s ∧
    (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * cutoffDeletion g chi k s ≤ 1 := by
  have hlr : 0 < Real.sqrt lambda := Real.sqrt_pos.mpr hlambda
  have h0 := cutoffDeletion_nonneg hgn hchi0 k s
  have h1 := cutoffDeletion_le_mass hg hgc hchi hgn hchi1 k s
  rw [hgi] at h1
  have ha0 : 0 ≤ Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda := by positivity
  refine ⟨mul_nonneg ha0 h0, ?_⟩
  calc
    _ ≤ (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * Real.sqrt lambda :=
      mul_le_mul_of_nonneg_left h1 ha0
    _ = Real.sqrt (((j:ℝ)+1)/k) := div_mul_cancel₀ _ hlr.ne'
    _ ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by simpa using (div_le_one hk).mpr hjk⟩

theorem levelFunction_delete_l2Mass_bound {g chi : ℝ → ℝ} {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 < k)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgn : ∀ u, 0 ≤ g u) (hg2 : (∫ u, g u^2) = 1) (hg1 : (∫ u, g u) = Real.sqrt lambda)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (j : ℕ) (hjk : (j:ℝ)+1 ≤ k) :
    alpha lambda j * l2Mass (deleteCoordinate (levelFunction g chi lambda k r (j+1))) ≤ 1/r := by
  have hp := scaledProfileDensity_continuous hg k
  have hpc := scaledProfileDensity_compact hgc hk.ne'
  have hpi := scaledProfileDensity_integral hk hg2
  have hD := productDensity_integrable hp hpc j
  let P : (Fin j → ℝ) → ℝ := fun t =>
    ((Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * cutoffDeletion g chi k (coordinateSum t))^2
  have hP : Continuous P := by
    apply Continuous.pow
    apply Continuous.const_mul
    exact (cutoffDeletion_continuous hg hgc hchi k).comp (by unfold coordinateSum; fun_prop)
  have hPD : Integrable (fun t : Fin j → ℝ => productDensity (scaledProfileDensity g k) j t * P t) := by
    simpa only [mul_comm] using poly_productDensity_integrable hp hpc hP
  have hv : (∫ t : Fin j → ℝ, productDensity (scaledProfileDensity g k) j t * P t) ≤ 1 := by
    rw [← productDensity_integral hpi j]
    apply integral_mono hPD hD
    intro t
    have hb := scaled_cutoffDeletion_bounds hlambda hk hg hgc hgn hg1 hchi hchi0 hchi1 j hjk (coordinateSum t)
    have hP1 : P t ≤ 1 := by dsimp only [P]; nlinarith
    have hpn : ∀ u, 0 ≤ scaledProfileDensity g k u := fun u => mul_nonneg hk.le (sq_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hP1 (productDensity_nonneg hpn j t)
  have heq : alpha lambda j * l2Mass (deleteCoordinate (levelFunction g chi lambda k r (j+1))) =
      (1/r) * ∫ t : Fin j → ℝ, productDensity (scaledProfileDensity g k) j t * P t := by
    unfold l2Mass
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (levelFunction_delete_sq g chi hlambda hr hk j))
  rw [heq]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (one_div_pos.mpr hr).le

def activeLevels (k r : ℕ) : Finset ℕ := Finset.Icc (k-r+1) k

noncomputable def cancellationFamily (g chi : ℝ → ℝ) (lambda : ℝ) (k r j : ℕ) :
    (Fin j → ℝ) → ℝ :=
  if j ∈ activeLevels k r then levelFunction g chi lambda k r j else 0

noncomputable def familyW (lambda : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), alpha lambda j * l2Mass (f j)

noncomputable def familyV (lambda : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : ℝ :=
  lambda * ∑ j ∈ Finset.range (k+1), alpha lambda j *
    l2Mass (fun t => f j t + deleteCoordinate (f (j+1)) t)

@[simp] theorem l2Mass_zero (j : ℕ) : l2Mass (0 : (Fin j → ℝ) → ℝ) = 0 := by
  simp [l2Mass]

@[simp] theorem deleteCoordinate_zero (j : ℕ) :
    deleteCoordinate (0 : (Fin (j+1) → ℝ) → ℝ) = 0 := by
  funext t
  simp [deleteCoordinate]

theorem cancellationFamily_of_mem {g chi : ℝ → ℝ} {lambda : ℝ} {k r j : ℕ}
    (hj : j ∈ activeLevels k r) :
    cancellationFamily g chi lambda k r j = levelFunction g chi lambda k r j := ite_eq_left hj

theorem cancellationFamily_of_not_mem {g chi : ℝ → ℝ} {lambda : ℝ} {k r j : ℕ}
    (hj : j ∉ activeLevels k r) : cancellationFamily g chi lambda k r j = 0 := ite_eq_right hj

theorem activeLevels_card {k r : ℕ} (hrk : r ≤ k) : (activeLevels k r).card = r := by
  simp only [activeLevels, Nat.card_Icc]
  omega

theorem activeLevels_subset_range (k r : ℕ) : activeLevels k r ⊆ Finset.range (k+1) := by
  intro j hj
  simp only [activeLevels, Finset.mem_Icc, Finset.mem_range] at *
  omega

theorem cancellationFamily_zero (g chi : ℝ → ℝ) (lambda : ℝ) (k r : ℕ) :
    cancellationFamily g chi lambda k r 0 = 0 := by
  apply cancellationFamily_of_not_mem
  simp [activeLevels]

theorem cancellationFamily_above (g chi : ℝ → ℝ) (lambda : ℝ) (k r : ℕ)
    {j : ℕ} (hj : k < j) : cancellationFamily g chi lambda k r j = 0 := by
  apply cancellationFamily_of_not_mem
  simp only [activeLevels, Finset.mem_Icc, not_and]
  exact fun _ => hj.not_ge

theorem cancellationFamily_W (g chi : ℝ → ℝ) (lambda : ℝ) (k r : ℕ) :
    familyW lambda k (cancellationFamily g chi lambda k r) =
      ∑ j ∈ activeLevels k r, alpha lambda j * l2Mass (levelFunction g chi lambda k r j) := by
  unfold familyW
  calc
    _ = ∑ j ∈ activeLevels k r, alpha lambda j *
      l2Mass (cancellationFamily g chi lambda k r j) := by
      symm
      apply Finset.sum_subset (activeLevels_subset_range k r)
      intro j _ hj
      rw [cancellationFamily_of_not_mem hj, l2Mass_zero, mul_zero]
    _ = _ := Finset.sum_congr rfl fun j hj => by rw [cancellationFamily_of_mem hj]

theorem cancellationFamily_W_bounds {g chi : ℝ → ℝ} {lambda beta : ℝ}
    {k r : ℕ} (hlambda : 0 < lambda) (hr : 0 < r) (hrk : r ≤ k)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hg2 : (∫ u, g u^2) = 1)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta) :
    let d := beta - ∫ u, u*g u^2
    let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
    1-v/((k:ℝ)*d^2) ≤ familyW lambda k (cancellationFamily g chi lambda k r) ∧
    familyW lambda k (cancellationFamily g chi lambda k r) ≤ 1 := by
  dsimp only
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (lt_of_lt_of_le hr hrk)
  rw [cancellationFamily_W]
  have heq (j : ℕ) := levelFunction_l2Mass g chi hlambda hr0 hk0.le j
  simp_rw [heq, ← Finset.mul_sum]
  have hcard : ((activeLevels k r).card:ℝ) = (r:ℝ) := by rw [activeLevels_card hrk]
  constructor
  · have hb := Finset.sum_le_sum (s := activeLevels k r) (fun j hj =>
      (scaled_cutoff_mass_bounds hk0 hg hgc hgs hg2 hchi hchi0 hchi1 hflat hmu j
        (by exact_mod_cast (Finset.mem_Icc.mp hj).2)).1)
    simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hb
    have h := mul_le_mul_of_nonneg_left hb (one_div_pos.mpr hr0).le
    simpa only [← mul_assoc, one_div_mul_cancel hr0.ne', one_mul] using h
  · have hb := Finset.sum_le_sum (s := activeLevels k r) (fun j hj =>
      (scaled_cutoff_mass_bounds hk0 hg hgc hgs hg2 hchi hchi0 hchi1 hflat hmu j
        (by exact_mod_cast (Finset.mem_Icc.mp hj).2)).2)
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, mul_one] at hb
    have h := mul_le_mul_of_nonneg_left hb (one_div_pos.mpr hr0).le
    simpa only [one_div_mul_cancel hr0.ne'] using h

theorem cancellationFamily_V_split (g chi : ℝ → ℝ) (lambda : ℝ) {k r : ℕ}
    (hr : 0 < r) (hrk : r ≤ k) :
    familyV lambda k (cancellationFamily g chi lambda k r) = lambda *
      (alpha lambda (k-r) * l2Mass (deleteCoordinate (levelFunction g chi lambda k r (k-r+1))) +
       alpha lambda k * l2Mass (levelFunction g chi lambda k r k) +
       ∑ j ∈ Finset.Ioo (k-r) k, alpha lambda j * l2Mass (fun t =>
         levelFunction g chi lambda k r j t +
           deleteCoordinate (levelFunction g chi lambda k r (j+1)) t)) := by
  have hb : k-r < k := by omega
  have hsub : Finset.Icc (k-r) k ⊆ Finset.range (k+1) := by
    intro j hj
    have := (Finset.mem_Icc.mp hj).2
    simpa only [Finset.mem_range] using Nat.lt_succ_of_le this
  let A : ℕ → ℝ := fun j => alpha lambda j * l2Mass (fun t =>
    cancellationFamily g chi lambda k r j t +
      deleteCoordinate (cancellationFamily g chi lambda k r (j+1)) t)
  have hres : ∑ j ∈ Finset.range (k+1), A j = ∑ j ∈ Finset.Icc (k-r) k, A j := by
    symm
    apply Finset.sum_subset hsub
    intro j hj hn
    have h0 : j ∉ activeLevels k r := by
      simp only [activeLevels, Finset.mem_Icc, Finset.mem_range] at *
      omega
    have h1 : j+1 ∉ activeLevels k r := by
      simp only [activeLevels, Finset.mem_Icc, Finset.mem_range] at *
      omega
    simp only [A, cancellationFamily_of_not_mem h0, cancellationFamily_of_not_mem h1,
      deleteCoordinate_zero, Pi.zero_apply, zero_add]
    change alpha lambda j * l2Mass (0 : (Fin j → ℝ) → ℝ) = 0
    rw [l2Mass_zero, mul_zero]
  have hset : Finset.Icc (k-r) k = insert (k-r) (insert k (Finset.Ioo (k-r) k)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have hn0 : k-r ∉ insert k (Finset.Ioo (k-r) k) := by simp; omega
  have hn1 : k ∉ Finset.Ioo (k-r) k := by simp
  have ha0 : k-r ∉ activeLevels k r := by simp [activeLevels]
  have ha1 : k-r+1 ∈ activeLevels k r := by simp only [activeLevels, Finset.mem_Icc]; omega
  have hak : k ∈ activeLevels k r := by simp only [activeLevels, Finset.mem_Icc]; omega
  have ha2 : k+1 ∉ activeLevels k r := by simp [activeLevels]
  have hbterm : A (k-r) = alpha lambda (k-r) *
      l2Mass (deleteCoordinate (levelFunction g chi lambda k r (k-r+1))) := by
    simp only [A, cancellationFamily_of_not_mem ha0, cancellationFamily_of_mem ha1,
      Pi.zero_apply, zero_add]
  have htterm : A k = alpha lambda k * l2Mass (levelFunction g chi lambda k r k) := by
    simp only [A, cancellationFamily_of_mem hak, cancellationFamily_of_not_mem ha2,
      deleteCoordinate_zero, Pi.zero_apply, add_zero]
  have hmid : ∑ j ∈ Finset.Ioo (k-r) k, A j =
      ∑ j ∈ Finset.Ioo (k-r) k, alpha lambda j * l2Mass (fun t =>
        levelFunction g chi lambda k r j t +
          deleteCoordinate (levelFunction g chi lambda k r (j+1)) t) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : j ∈ activeLevels k r := by
      simp only [activeLevels, Finset.mem_Icc, Finset.mem_Ioo] at *
      omega
    have hj1 : j+1 ∈ activeLevels k r := by
      simp only [activeLevels, Finset.mem_Icc, Finset.mem_Ioo] at *
      omega
    simp only [A, cancellationFamily_of_mem hj0, cancellationFamily_of_mem hj1]
  change lambda * (∑ j ∈ Finset.range (k+1), A j) = _
  rw [hres, hset, Finset.sum_insert hn0, Finset.sum_insert hn1, hbterm, htterm, hmid]
  ring

theorem familyV_nonneg {lambda : ℝ} (hlambda : 0 < lambda) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : 0 ≤ familyV lambda k f := by
  exact mul_nonneg hlambda.le (Finset.sum_nonneg fun j _ =>
    mul_nonneg (alpha_pos hlambda j).le (l2Mass_nonneg _))

theorem cancellationFamily_V_bound {g chi : ℝ → ℝ} {lambda beta B : ℝ}
    {k r : ℕ} (hlambda : 0 < lambda) (hr : 0 < r) (hrk : r ≤ k)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hgn : ∀ u, 0 ≤ g u)
    (hg2 : (∫ u, g u^2) = 1) (hg1 : (∫ u, g u) = Real.sqrt lambda)
    (hB : ∀ u ∈ Function.support g, u ≤ B) (hB0 : 0 ≤ B)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta)
    (hBk : B/(k:ℝ) ≤ (beta - ∫ u, u*g u^2)/2) :
    let d := beta - ∫ u, u*g u^2
    let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
    familyV lambda k (cancellationFamily g chi lambda k r) ≤
      lambda * (2/(r:ℝ) + ((r:ℝ)/k)^2 + 4*v/((k:ℝ)*d^2)) := by
  dsimp only
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (lt_of_lt_of_le hr hrk)
  let E := ((r:ℝ)/k)^2 + 4*(∫ u, (u-∫ v, v*g v^2)^2 * g u^2)/
    ((k:ℝ)*(beta-∫ u, u*g u^2)^2)
  have hE : 0 ≤ E := by
    have hv : 0 ≤ ∫ u, (u-∫ v, v*g v^2)^2 * g u^2 :=
      integral_nonneg (fun u : ℝ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    dsimp only [E]
    positivity
  rw [cancellationFamily_V_split g chi lambda hr hrk]
  have hbot := levelFunction_delete_l2Mass_bound hlambda hr0 hk0 hg hgc hgn hg2 hg1
    hchi hchi0 hchi1 (k-r) (by exact_mod_cast (show k-r+1 ≤ k by omega))
  have htop : alpha lambda k * l2Mass (levelFunction g chi lambda k r k) ≤ 1/(r:ℝ) := by
    rw [levelFunction_l2Mass g chi hlambda hr0 hk0.le]
    have hb := (scaled_cutoff_mass_bounds hk0 hg hgc hgs hg2 hchi hchi0 hchi1 hflat hmu k le_rfl).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (one_div_pos.mpr hr0).le
  have hmidpoint (j : ℕ) (hj : j ∈ Finset.Ioo (k-r) k) :
      alpha lambda j * l2Mass (fun t => levelFunction g chi lambda k r j t +
        deleteCoordinate (levelFunction g chi lambda k r (j+1)) t) ≤ (1/(r:ℝ))*E := by
    rw [levelFunction_pair_l2Mass g chi hlambda hr0 hk0]
    apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr hr0).le
    apply scaled_cancellation_integral_bound hlambda hk0 hr0.le hg hgc hgs hgn hg2 hg1
      hB hB0 hchi hchi0 hchi1 hflat hmu hBk j
    · exact_mod_cast (show j+1 ≤ k from (Finset.mem_Ioo.mp hj).2)
    · have h1 : k ≤ (j+1)+r := by have := (Finset.mem_Ioo.mp hj).1; omega
      have h2 : (k:ℝ) ≤ ((j+1)+r:ℕ) := by exact_mod_cast h1
      push_cast at h2
      linarith
  have hmid := Finset.sum_le_sum hmidpoint
  have hcard : ((Finset.Ioo (k-r) k).card:ℝ) ≤ (r:ℝ) := by
    exact_mod_cast (show (Finset.Ioo (k-r) k).card ≤ r by rw [Nat.card_Ioo]; omega)
  simp only [Finset.sum_const, nsmul_eq_mul] at hmid
  have hmid' : (∑ j ∈ Finset.Ioo (k-r) k, alpha lambda j * l2Mass (fun t =>
      levelFunction g chi lambda k r j t +
        deleteCoordinate (levelFunction g chi lambda k r (j+1)) t)) ≤ E := by
    calc
      _ ≤ ((Finset.Ioo (k-r) k).card:ℝ) * ((1/(r:ℝ))*E) := hmid
      _ ≤ (r:ℝ)*((1/(r:ℝ))*E) := mul_le_mul_of_nonneg_right hcard (mul_nonneg (one_div_pos.mpr hr0).le hE)
      _ = E := by field_simp
  apply mul_le_mul_of_nonneg_left _ hlambda.le
  calc
    _ ≤ 1/(r:ℝ) + 1/(r:ℝ) + E := add_le_add (add_le_add hbot htop) hmid'
    _ = _ := by dsimp only [E]; ring

def SymmetricFunction {j : ℕ} (f : (Fin j → ℝ) → ℝ) : Prop :=
  ∀ (e : Equiv.Perm (Fin j)) (t : Fin j → ℝ), f (t ∘ e) = f t

def positiveSimplex (j : ℕ) (tau : ℝ) : Set (Fin j → ℝ) :=
  {t | (∀ i, 0 < t i) ∧ coordinateSum t < tau}

theorem productProfile_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (productProfile g k j) := by
  unfold productProfile
  fun_prop

theorem levelFunction_smooth {g chi : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hchi : ContDiff ℝ ∞ chi)
    (lambda k r : ℝ) (j : ℕ) : ContDiff ℝ ∞ (levelFunction g chi lambda k r j) := by
  unfold levelFunction
  exact (contDiff_const.mul (productProfile_smooth hg k j)).mul
    (hchi.comp (by unfold coordinateSum; fun_prop))

theorem productProfile_compact {g : ℝ → ℝ} (hg : HasCompactSupport g)
    {k : ℝ} (hk : k ≠ 0) (j : ℕ) : HasCompactSupport (productProfile g k j) := by
  apply productDensity_compact (p := fun u : ℝ => Real.sqrt k * g (k*u))
  exact (hg.comp_smul hk).mul_left

theorem levelFunction_compact {g : ℝ → ℝ} (hg : HasCompactSupport g)
    (chi : ℝ → ℝ) (lambda r : ℝ) {k : ℝ} (hk : k ≠ 0) (j : ℕ) :
    HasCompactSupport (levelFunction g chi lambda k r j) := by
  exact ((productProfile_compact hg hk j).mul_left).mul_right

theorem productProfile_symmetric (g : ℝ → ℝ) (k : ℝ) (j : ℕ) :
    SymmetricFunction (productProfile g k j) := by
  intro e t
  exact Equiv.prod_comp e (fun i => Real.sqrt k * g (k*t i))

theorem coordinateSum_comp_perm {j : ℕ} (e : Equiv.Perm (Fin j)) (t : Fin j → ℝ) :
    coordinateSum (t ∘ e) = coordinateSum t := Equiv.sum_comp e t

theorem levelFunction_symmetric (g chi : ℝ → ℝ) (lambda k r : ℝ) (j : ℕ) :
    SymmetricFunction (levelFunction g chi lambda k r j) := by
  intro e t
  simp only [levelFunction, productProfile_symmetric g k j e t, coordinateSum_comp_perm]

theorem levelFunction_tsupport_subset {g chi : ℝ → ℝ} {lambda k r gamma : ℝ}
    (hchi : ∀ s, gamma ≤ s → chi s = 0) (j : ℕ) :
    tsupport (levelFunction g chi lambda k r j) ⊆
      {t | (∀ i, k*t i ∈ tsupport g) ∧ coordinateSum t ≤ gamma} := by
  apply closure_minimal
  · intro t ht
    have hQ : productProfile g k j t ≠ 0 := by
      intro h
      exact ht (by simp only [levelFunction, h, mul_zero, zero_mul])
    have hc : chi (coordinateSum t) ≠ 0 := by
      intro h
      exact ht (by simp only [levelFunction, h, mul_zero])
    refine ⟨fun i => subset_closure ?_, ?_⟩
    · have h := (Finset.prod_ne_zero_iff.mp hQ) i (Finset.mem_univ i)
      exact fun he => h (by simp [he])
    · exact (lt_of_not_ge fun h => hc (hchi _ h)).le
  · have hc : IsClosed {t : Fin j → ℝ | ∀ i, k*t i ∈ tsupport g} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i : Fin j =>
        (isClosed_tsupport g).preimage (show Continuous (fun t : Fin j → ℝ => k*t i) by fun_prop))
    have hs : IsClosed {t : Fin j → ℝ | coordinateSum t ≤ gamma} :=
      isClosed_le (show Continuous (fun t : Fin j → ℝ => coordinateSum t) by
        unfold coordinateSum; fun_prop) continuous_const
    exact hc.inter hs

theorem levelFunction_interior_support {g chi : ℝ → ℝ} {lambda k r gamma tau : ℝ}
    (hk : 0 < k) (hgs : tsupport g ⊆ Ioi 0) (hgt : gamma < tau)
    (hchi : ∀ s, gamma ≤ s → chi s = 0) (j : ℕ) :
    tsupport (levelFunction g chi lambda k r j) ⊆ positiveSimplex j tau := by
  intro t ht
  obtain ⟨hc, hs⟩ := levelFunction_tsupport_subset hchi j ht
  refine ⟨fun i => ?_, hs.trans_lt hgt⟩
  exact (mul_pos_iff_of_pos_left hk).mp (hgs (hc i))

theorem cancellationFamily_properties {g chi : ℝ → ℝ} {lambda gamma tau : ℝ}
    {k r : ℕ} (hk : 0 < k) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ioi 0) (hchi : ContDiff ℝ ∞ chi)
    (hgt : gamma < tau) (hchiz : ∀ s, gamma ≤ s → chi s = 0) (j : ℕ) :
    ContDiff ℝ ∞ (cancellationFamily g chi lambda k r j) ∧
    HasCompactSupport (cancellationFamily g chi lambda k r j) ∧
    tsupport (cancellationFamily g chi lambda k r j) ⊆ positiveSimplex j tau ∧
    SymmetricFunction (cancellationFamily g chi lambda k r j) := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  by_cases hj : j ∈ activeLevels k r
  · rw [cancellationFamily_of_mem hj]
    exact ⟨levelFunction_smooth hg hchi _ _ _ _, levelFunction_compact hgc _ _ _ hk0.ne' _,
      levelFunction_interior_support hk0 hgs hgt hchiz _, levelFunction_symmetric _ _ _ _ _ _⟩
  · rw [cancellationFamily_of_not_mem hj]
    refine ⟨contDiff_const, ?_, ?_, ?_⟩
    · exact HasCompactSupport.zero
    · simp
    · intro e t
      rfl

end LargePrimeGaps

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/OrthantIntegrals.lean
Apache License 2.0.
-/

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

theorem integral_eq_orthant_integral {j : ℕ} {f : (Fin j → ℝ) → ℝ}
    (hf : Function.support f ⊆ {t | ∀ i, 0 < t i}) :
    (∫ t, f t) = ∫ t in {t : Fin j → ℝ | ∀ i, 0 ≤ t i}, f t := by
  have hm : MeasurableSet {t : Fin j → ℝ | ∀ i, 0 ≤ t i} := by
    have heq : {t : Fin j → ℝ | ∀ i, 0 ≤ t i} =
        ⋂ i : Fin j, {t : Fin j → ℝ | 0 ≤ t i} := by ext t; simp
    rw [heq]
    exact MeasurableSet.iInter (fun i : Fin j =>
      (isClosed_le continuous_const (continuous_apply i)).measurableSet)
  rw [← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ {t : Fin j → ℝ | ∀ i, 0 ≤ t i}
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    by_contra hn
    exact ht (fun i => (hf hn i).le)

theorem l2Mass_eq_orthant_integral {j : ℕ} {f : (Fin j → ℝ) → ℝ}
    (hf : Function.support f ⊆ {t | ∀ i, 0 < t i}) :
    l2Mass f = ∫ t in {t : Fin j → ℝ | ∀ i, 0 ≤ t i}, f t^2 := by
  apply integral_eq_orthant_integral
  intro t ht
  apply hf
  exact fun h => ht (by simp only [h, zero_pow (by decide : 2 ≠ 0)])

theorem deleteCoordinate_eq_orthant_integral {j : ℕ} {f : (Fin (j+1) → ℝ) → ℝ}
    (hf : Function.support f ⊆ {t | ∀ i, 0 < t i}) (t : Fin j → ℝ) :
    deleteCoordinate f t = ∫ u in Ici (0:ℝ), f (Fin.snoc t u) := by
  unfold deleteCoordinate
  rw [← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu : u ∈ Ici (0:ℝ)
  · rw [Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu]
    by_contra hn
    apply hu
    change 0 ≤ u
    simpa only [Fin.snoc_last] using (hf hn (Fin.last j)).le

def squareDimension (m : ℕ) : ℕ := (m+1)^2

theorem squareDimension_pos (m : ℕ) : 0 < squareDimension m := by
  unfold squareDimension
  positivity

theorem active_length_le_squareDimension (m : ℕ) : m+1 ≤ squareDimension m := by
  unfold squareDimension
  nlinarith [Nat.zero_le m]

theorem squareDimension_strictMono : StrictMono squareDimension := by
  intro m n hmn
  unfold squareDimension
  nlinarith

theorem tendsto_squareDimension : Tendsto squareDimension atTop atTop :=
  squareDimension_strictMono.tendsto_atTop

theorem tendsto_inverse_squareDimension :
    Tendsto (fun m : ℕ => ((squareDimension m:ℕ):ℝ)⁻¹) atTop (nhds 0) :=
  (tendsto_natCast_atTop_atTop.comp tendsto_squareDimension).inv_tendsto_atTop

theorem tendsto_inverse_active_length :
    Tendsto (fun m : ℕ => (((m+1):ℕ):ℝ)⁻¹) atTop (nhds 0) :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop

theorem rectangle_error_tendsto_zero (v d : ℝ) :
    Tendsto (fun m : ℕ => v/((squareDimension m:ℝ)*d^2)) atTop (nhds 0) := by
  have h := tendsto_inverse_squareDimension.const_mul (v/(d^2))
  simpa only [mul_zero, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm (d^2)⁻¹] using h

theorem square_ratio_eq_inverse (m : ℕ) :
    ((m+1:ℕ):ℝ)/(squareDimension m:ℝ) = ((m+1:ℕ):ℝ)⁻¹ := by
  have hm : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
  unfold squareDimension
  rw [Nat.cast_pow]
  field_simp

theorem cancellation_bound_tendsto_zero (lambda v d : ℝ) :
    Tendsto (fun m : ℕ => lambda * (2/((m+1:ℕ):ℝ) +
      (((m+1:ℕ):ℝ)/(squareDimension m:ℝ))^2 +
      4*v/((squareDimension m:ℝ)*d^2))) atTop (nhds 0) := by
  have h1 := tendsto_inverse_active_length.const_mul 2
  have h2 := tendsto_inverse_active_length.pow 2
  have h3 := rectangle_error_tendsto_zero (4*v) d
  have h := ((h1.add h2).add h3).const_mul lambda
  simp only [square_ratio_eq_inverse]
  simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, div_eq_mul_inv] using h

theorem cancellationFamily_W_tendsto {g chi : ℝ → ℝ} {lambda beta : ℝ}
    (hlambda : 0 < lambda) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hg2 : (∫ u, g u^2) = 1)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta) :
    Tendsto (fun m => familyW lambda (squareDimension m)
      (cancellationFamily g chi lambda (squareDimension m) (m+1))) atTop (nhds 1) := by
  let d := beta - ∫ u, u*g u^2
  let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
  have hlo := (rectangle_error_tendsto_zero v d).const_sub 1
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro m
    exact (cancellationFamily_W_bounds hlambda (Nat.succ_pos m)
      (active_length_le_squareDimension m) hg hgc hgs hg2 hchi hchi0 hchi1 hflat hmu).1
  · intro m
    exact (cancellationFamily_W_bounds hlambda (Nat.succ_pos m)
      (active_length_le_squareDimension m) hg hgc hgs hg2 hchi hchi0 hchi1 hflat hmu).2

theorem cancellationFamily_V_tendsto {g chi : ℝ → ℝ} {lambda beta B : ℝ}
    (hlambda : 0 < lambda) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hgn : ∀ u, 0 ≤ g u)
    (hg2 : (∫ u, g u^2) = 1) (hg1 : (∫ u, g u) = Real.sqrt lambda)
    (hB : ∀ u ∈ Function.support g, u ≤ B) (hB0 : 0 ≤ B)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta) :
    Tendsto (fun m => familyV lambda (squareDimension m)
      (cancellationFamily g chi lambda (squareDimension m) (m+1))) atTop (nhds 0) := by
  let d := beta - ∫ u, u*g u^2
  let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
  have hBdiv : Tendsto (fun m => B/(squareDimension m:ℝ)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inverse_squareDimension.const_mul B
  have hBk : ∀ᶠ m in atTop, B/(squareDimension m:ℝ) ≤ d/2 := by
    exact ((tendsto_order.mp hBdiv).2 (d/2) (by dsimp only [d]; linarith)).mono (fun _ h => h.le)
  apply squeeze_zero' (Eventually.of_forall fun m => familyV_nonneg hlambda _ _)
    _ (cancellation_bound_tendsto_zero lambda v d)
  filter_upwards [hBk] with m hm
  exact cancellationFamily_V_bound hlambda (Nat.succ_pos m)
    (active_length_le_squareDimension m) hg hgc hgs hgn hg2 hg1 hB hB0 hchi hchi0 hchi1 hflat hmu hm

def AdmissibleFamily (tau : ℝ) (k : ℕ) (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : Prop :=
  0 < k ∧
  (∀ j, j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
    tsupport (f j) ⊆ positiveSimplex j tau ∧ SymmetricFunction (f j)) ∧
  (∀ j, k < j → f j = 0)

theorem exists_canceling_families {lambda tau : ℝ} (hlambda : 0 < lambda) (htau : 0 < tau) :
    ∃ f : (m j : ℕ) → (Fin j → ℝ) → ℝ,
      (∀ m, AdmissibleFamily tau (squareDimension m) (f m) ∧ f m 0 = 0) ∧
      Tendsto (fun m => familyW lambda (squareDimension m) (f m)) atTop (nhds 1) ∧
      Tendsto (fun m => familyV lambda (squareDimension m) (f m)) atTop (nhds 0) := by
  let beta := tau/3
  let gamma := 2*tau/3
  have hb : 0 < beta := by dsimp only [beta]; positivity
  have hbg : beta < gamma := by dsimp only [beta, gamma]; linarith
  have hgt : gamma < tau := by dsimp only [gamma]; linarith
  obtain ⟨g, hgsmooth, hgc, hgs, hgn, hg2, hg1, hmu⟩ := exists_small_first_moment_profile hlambda hb
  let chi := simplexCutoff beta gamma
  have hchi : ContDiff ℝ ∞ chi := simplexCutoff_smooth beta gamma
  have hc0 : ∀ s, 0 ≤ chi s := simplexCutoff_nonneg beta gamma
  have hc1 : ∀ s, chi s ≤ 1 := simplexCutoff_le_one beta gamma
  have hcflat : ∀ s ≤ beta, chi s = 1 := fun _ hs => simplexCutoff_eq_one hbg hs
  have hcz : ∀ s, gamma ≤ s → chi s = 0 := fun _ hs => simplexCutoff_eq_zero hbg hs
  obtain ⟨b, hbnd⟩ := hgc.bddAbove
  let B := max b 0
  have hB : ∀ u ∈ Function.support g, u ≤ B := fun u hu =>
    (hbnd (subset_closure hu)).trans (le_max_left b 0)
  have hB0 : 0 ≤ B := le_max_right b 0
  have hsupport : Function.support g ⊆ Ioi 0 := fun _ hu => hgs (subset_closure hu)
  refine ⟨fun m => cancellationFamily g chi lambda (squareDimension m) (m+1), ?_, ?_, ?_⟩
  · intro m
    refine ⟨⟨squareDimension_pos m, ?_, ?_⟩, cancellationFamily_zero _ _ _ _ _⟩
    · intro j _
      exact cancellationFamily_properties (squareDimension_pos m) hgsmooth hgc hgs hchi hgt hcz j
    · intro j hj
      exact cancellationFamily_above _ _ _ _ _ hj
  · exact cancellationFamily_W_tendsto hlambda hgsmooth.continuous hgc hsupport hg2
      hchi.continuous hc0 hc1 hcflat hmu
  · exact cancellationFamily_V_tendsto hlambda hgsmooth.continuous hgc hsupport hgn hg2 hg1
      hB hB0 hchi.continuous hc0 hc1 hcflat hmu

theorem exists_family_small_marked_ratio {lambda tau epsilon : ℝ}
    (hlambda : 0 < lambda) (htau : 0 < tau) (hepsilon : 0 < epsilon) :
    ∃ k : ℕ, ∃ f : (j : ℕ) → (Fin j → ℝ) → ℝ,
      AdmissibleFamily tau k f ∧ f 0 = 0 ∧
      0 < familyW lambda k f ∧ familyV lambda k f / familyW lambda k f ≤ epsilon := by
  obtain ⟨f, hf, hW, hV⟩ := exists_canceling_families hlambda htau
  have hWpos : ∀ᶠ m in atTop, 0 < familyW lambda (squareDimension m) (f m) :=
    (tendsto_order.mp hW).1 0 (by norm_num)
  have hratio : Tendsto (fun m => familyV lambda (squareDimension m) (f m) /
      familyW lambda (squareDimension m) (f m)) atTop (nhds 0) := by
    have hdiv := hV.div hW (by norm_num : (1:ℝ) ≠ 0)
    rw [zero_div] at hdiv
    exact hdiv
  have hsmall := (tendsto_order.mp hratio).2 epsilon hepsilon
  obtain ⟨m, hmW, hmV⟩ := (hWpos.and hsmall).exists
  exact ⟨squareDimension m, f m, (hf m).1, (hf m).2, hmW, hmV.le⟩

def divisorMultiplicity (k n : ℕ) : ℕ := (ArithmeticFunction.zeta ^ k) n

theorem divisorMultiplicity_one (k : ℕ) : divisorMultiplicity k 1 = 1 := by
  exact (ArithmeticFunction.isMultiplicative_zeta.pow).1

theorem divisorMultiplicity_succ (k n : ℕ) :
    divisorMultiplicity (k+1) n = ∑ d ∈ n.divisors, divisorMultiplicity k d := by
  simp only [divisorMultiplicity, pow_succ, ArithmeticFunction.mul_zeta_apply]

theorem divisorMultiplicity_prime (k : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    divisorMultiplicity k p = k := by
  induction k with
  | zero => simp [divisorMultiplicity, hp.ne_one]
  | succ k ih =>
    rw [divisorMultiplicity_succ, hp.divisors]
    simp [hp.ne_one.symm, divisorMultiplicity_one, ih, Nat.add_comm]

theorem divisorMultiplicity_squarefree (k : ℕ) {q : ℕ} (hq : Squarefree q) :
    divisorMultiplicity k q = k ^ q.primeFactors.card := by
  rw [divisorMultiplicity, ← ArithmeticFunction.IsMultiplicative.prod_primeFactors
    (ArithmeticFunction.isMultiplicative_zeta.pow) hq]
  calc
    _ = ∏ p ∈ q.primeFactors, k := Finset.prod_congr rfl fun p hp =>
      divisorMultiplicity_prime k (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp

theorem reciprocal_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 Q, f d / (d : ℝ)) * (harmonic Q : ℝ) := by
  classical
  let s := (Finset.Icc 1 Q).sigma fun q => q.divisors
  let t := (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩ := Finset.mem_Icc.mp hq
    obtain ⟨hdq,hq0⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq1
    have hdle : d ≤ q := Nat.le_of_dvd hq1 hdq
    have hdivpos : 0 < q/d := Nat.div_pos hdle hd0
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdle.trans hqQ⟩,
      Finset.mem_Icc.mpr ⟨hdivpos, (Nat.div_le_self q d).trans hqQ⟩⟩
  have he_inj : Set.InjOn e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq',hd'⟩ := Finset.mem_sigma.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdq' : d' ∣ q' := (Nat.mem_divisors.mp hd').1
    have hqq : q = q' := by
      rw [← Nat.div_mul_cancel hdq, ← Nat.div_mul_cancel hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) =
      ∑ x ∈ s, f (e x).1 / (e x).1 / (e x).2 := by
    dsimp only [s]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hdq := (Nat.mem_divisors.mp hd).1
    dsimp only [e]
    rw [div_div, ← Nat.cast_mul, Nat.mul_div_cancel' hdq]
  rw [hsum]
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) := by
      rw [Finset.sum_image he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by
      simp only [t, Finset.sum_product, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
        harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.sum_comm]

theorem sum_divisorMultiplicity_reciprocal_le (k Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (divisorMultiplicity k q : ℝ) / (q : ℝ)) ≤
      (harmonic Q : ℝ) ^ k := by
  induction k with
  | zero =>
    by_cases hQ : Q = 0
    · subst Q; simp
    · have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ
      simp [divisorMultiplicity, ArithmeticFunction.one_apply, ite_div, hQ1]
  | succ k ih =>
    have h := reciprocal_divisor_sum_le (fun n => (divisorMultiplicity k n : ℝ))
      (fun n => Nat.cast_nonneg _) Q
    simp only [divisorMultiplicity_succ, Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

theorem squarefree_reciprocal_weight_bound (T Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, if Squarefree q then (T : ℝ)^q.primeFactors.card / q else 0) ≤
      (harmonic Q : ℝ)^T := by
  classical
  apply (Finset.sum_le_sum (g := fun q => (divisorMultiplicity T q : ℝ)/(q:ℝ)) ?_).trans
    (sum_divisorMultiplicity_reciprocal_le T Q)
  intro q _
  split_ifs with hq
  · rw [divisorMultiplicity_squarefree T hq, Nat.cast_pow]
  · positivity

theorem squarefree_totient_lower {q : ℕ} (hq : Squarefree q) :
    q ≤ 2 ^ q.primeFactors.card * q.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
    Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul]
  calc
    q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hq).symm
    _ ≤ ∏ p ∈ q.primeFactors, 2 * (p-1) := by
      apply Finset.prod_le_prod
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem weighted_error_square_bound (K Q : ℕ) (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    {X L : ℝ} (hX : 0 ≤ X) (hL : 0 ≤ L)
    (hb : ∀ q ∈ Finset.Icc 1 Q, Squarefree q →
      E q ≤ X/(q:ℝ) * (L + 2^q.primeFactors.card)) :
    (∑ q ∈ Finset.Icc 1 Q, if Squarefree q then (K:ℝ)^q.primeFactors.card * E q else 0)^2 ≤
      (∑ q ∈ Finset.Icc 1 Q, E q) * X *
        (L * (harmonic Q : ℝ)^(K^2) + (harmonic Q : ℝ)^(2*K^2)) := by
  classical
  let s := Finset.Icc 1 Q
  let w : ℕ → ℝ := fun q => if Squarefree q then (K:ℝ)^q.primeFactors.card else 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun q => Real.sqrt (E q))
    (fun q => w q * Real.sqrt (E q))
  have heq1 : ∀ q, Real.sqrt (E q) * (w q * Real.sqrt (E q)) = w q * E q := by
    intro q
    calc
      _ = w q * (Real.sqrt (E q))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hE q)]
  simp only [heq1, mul_pow, Real.sq_sqrt (hE _)] at hcs
  have hsecond : (∑ q ∈ s, w q ^ 2 * E q) ≤
      X * (L * (harmonic Q : ℝ)^(K^2) + (harmonic Q : ℝ)^(2*K^2)) := by
    have hterm : ∀ q ∈ s, w q^2 * E q ≤
        X * (L * (if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card / q else 0) +
          (if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card / q else 0)) := by
      intro q hq
      have hqR : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      by_cases hsq : Squarefree q
      · simp only [w, ite_eq_left hsq]
        calc
          _ ≤ ((K:ℝ)^q.primeFactors.card)^2 * (X/(q:ℝ) * (L+2^q.primeFactors.card)) :=
            mul_le_mul_of_nonneg_left (hb q hq hsq) (sq_nonneg _)
          _ = _ := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_pow, ← pow_mul, Nat.mul_comm,
              pow_mul]
            ring
      · simp [w, hsq]
    calc
      _ ≤ ∑ q ∈ s, X * (L *
          (if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card / q else 0) +
          (if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card / q else 0)) :=
        Finset.sum_le_sum hterm
      _ = X * (L * (∑ q ∈ s, if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card/q else 0) +
          ∑ q ∈ s, if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card/q else 0) := by
        simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (squarefree_reciprocal_weight_bound (K^2) Q) hL)
          (squarefree_reciprocal_weight_bound (2*K^2) Q)) hX
  have hsumE : 0 ≤ ∑ q ∈ s, E q := Finset.sum_nonneg fun q _ => hE q
  have h := hcs.trans (mul_le_mul_of_nonneg_left hsecond hsumE)
  simp only [w, ite_mul, zero_mul] at h
  simpa only [mul_assoc] using h

theorem markedClassError_trivial {X H q a c : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
    (hqX : q ≤ X) (ha : a ≤ H) (hc : c < q) (hsq : Squarefree q) :
    |(∑ m ∈ residueStarts X q c, theta (m+a)) - (X:ℝ)/q.totient| ≤
      (X:ℝ)/(q:ℝ) * (3 * Real.log (2*X+H) + 2^q.primeFactors.card) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hphi : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hXq : (1:ℝ) ≤ (X:ℝ)/q := (le_div_iff₀ hqR).mpr (by simpa using (show (q:ℝ) ≤ X by exact_mod_cast hqX))
  have hboundpos : (1:ℝ) ≤ 2*X+H := by exact_mod_cast (show 1 ≤ 2*X+H by omega)
  have hlog : 0 ≤ Real.log (2*X+H) := Real.log_nonneg hboundpos
  have htheta : ∀ m ∈ residueStarts X q c, theta (m+a) ≤ Real.log (2*X+H) := by
    intro m hm
    have hmhi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    by_cases hp : Nat.Prime (m+a)
    · rw [theta, ite_eq_left hp]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (show m+a ≤ 2*X+H by omega))
    · simpa [theta, hp]
  have hsum : (∑ m ∈ residueStarts X q c, theta (m+a)) ≤
      3 * ((X:ℝ)/q) * Real.log (2*X+H) := by
    calc
      _ ≤ ∑ m ∈ residueStarts X q c, Real.log (2*X+H) := Finset.sum_le_sum htheta
      _ = ((residueStarts X q c).card:ℝ) * Real.log (2*X+H) := by simp
      _ ≤ ((X:ℝ)/q+2) * Real.log (2*X+H) := by
        apply mul_le_mul_of_nonneg_right _ hlog
        have hh := (abs_le.mp (residueStarts_card_error X hq hc)).2
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlog
  have htot : (X:ℝ)/q.totient ≤ (X:ℝ)/q * (2:ℝ)^q.primeFactors.card := by
    have ht : (q:ℝ) ≤ (2:ℝ)^q.primeFactors.card * q.totient := by
      exact_mod_cast squarefree_totient_lower hsq
    apply (div_le_iff₀ hphi).mpr
    have hx := mul_le_mul_of_nonneg_left ht (show 0 ≤ (X:ℝ)/q by positivity)
    field_simp at hx ⊢
    nlinarith
  calc
    _ ≤ (∑ m ∈ residueStarts X q c, theta (m+a)) + (X:ℝ)/q.totient := by
      have hs0 : 0 ≤ ∑ m ∈ residueStarts X q c, theta (m+a) :=
        Finset.sum_nonneg fun m _ => theta_nonneg (m+a)
      have ht0 : 0 ≤ (X:ℝ)/q.totient := by positivity
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    _ ≤ 3 * ((X:ℝ)/q) * Real.log (2*X+H) + (X:ℝ)/q * 2^q.primeFactors.card :=
      (add_le_add) hsum htot
    _ = _ := by ring

theorem markedError_trivial {X H q : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
    (hqX : q ≤ X) (hsq : Squarefree q) :
    (markedError X H q : ℝ) ≤
      (X:ℝ)/(q:ℝ) * (3 * Real.log (2*X+H) + 2^q.primeFactors.card) := by
  have hnonneg : 0 ≤ (X:ℝ)/(q:ℝ) *
      (3 * Real.log (2*X+H) + 2^q.primeFactors.card) := by
    have : 0 ≤ Real.log (2*X+H) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 2*X+H by omega))
    positivity
  change markedError X H q ≤ NNReal.mk _ hnonneg
  apply Finset.sup_le
  rintro ⟨a,c⟩ hac
  have ha : a ≤ H := by simpa using (Finset.mem_product.mp hac).1
  have hc : c < q := Finset.mem_range.mp (Finset.mem_product.mp hac).2
  dsimp only
  split_ifs
  · exact markedClassError_trivial hX hq hqX ha hc hsq
  · exact zero_le

noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % q = c), f n

noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c

theorem residuePrefix_sub (f : ℕ → ℝ) {L U : ℕ} (hLU : L ≤ U) (q c : ℕ) :
    residuePrefix f U q c - residuePrefix f L q c = residueSlice f L U q c := by
  classical
  have hunion : Finset.Ioc 0 U = Finset.Ioc 0 L ∪ Finset.Ioc L U := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hd : Disjoint ((Finset.Ioc 0 L).filter fun n => n % q = c)
      ((Finset.Ioc L U).filter fun n => n % q = c) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have hl := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
    have hu := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    omega
  simp only [residuePrefix, residueSlice, hunion, Finset.filter_union, Finset.sum_union hd]
  ring

theorem shifted_sum_eq_residueSlice (f : ℕ → ℝ) (X q a : ℕ) {c : ℕ} (hc : c < q) :
    (∑ m ∈ residueStarts X q c, f (m+a)) =
      residueSlice f (X+a) (2*X+a) q ((c+a) % q) := by
  classical
  apply Finset.sum_bij (fun m _ => m+a)
  · intro m hm
    obtain ⟨hm,hmc⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmlo,hmhi⟩ := Finset.mem_Ioc.mp hm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hh : Nat.ModEq q m c := by
      change m % q = c % q
      rw [hmc, Nat.mod_eq_of_lt hc]
    exact hh.add_right a
  · intro m _ n _ heq
    omega
  · intro n hn
    obtain ⟨hn,hnc⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnlo,hnhi⟩ := Finset.mem_Ioc.mp hn
    have ha : a ≤ n := by omega
    refine ⟨n-a, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩,
      Nat.sub_add_cancel ha⟩
    have hh : Nat.ModEq q ((n-a)+a) (c+a) := by
      change ((n-a)+a) % q = (c+a) % q
      simpa only [Nat.sub_add_cancel ha] using hnc
    have hhc := Nat.ModEq.add_right_cancel' a hh
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hc] using hhc
  · intro m _
    rfl

end LargePrimeGaps

end OAI

end
