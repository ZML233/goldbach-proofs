import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs
import Conjectures.TwinPrimes.OddtwinHalfOddPeeling.Model

namespace Hat

open Polynomial Finset
open scoped Classical

noncomputable section

private lemma valid_inverse {F : Type} [Field F] {n : ℕ} (s : Fˣ) (h : Polynomial F)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X ^ n ∈ degreeLT F n) :
    -C ((s : F)⁻¹) * h ≠ 0 ∧
    -C ((s : F)⁻¹) * h - C (1 - (↑(s⁻¹) : F)) * X ^ n ∈ degreeLT F n := by
  refine ⟨mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero s.ne_zero))) hh.1, ?_⟩
  have hm := (degreeLT F n).smul_mem (-(s : F)⁻¹) hh.2
  have coeff : -(s : F)⁻¹ * (1 - (s : F)) = 1 - (↑(s⁻¹) : F) := by
    rw [neg_mul, mul_sub, mul_one, inv_mul_cancel₀ s.ne_zero, neg_sub]
    simp
  rw [Polynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, ← map_mul, coeff, map_neg] at hm
  exact hm

private lemma series_swap {F : Type} [Field F] [Fintype F] (s : Fˣ) (h : Polynomial F) :
    sing (-C ((s : F)⁻¹) * h) = sing h := by
  have hu : IsUnit (-C ((s : F)⁻¹) : Polynomial F) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero s.ne_zero))).neg
  unfold sing
  dsimp only
  refine tprod_congr fun π => ?_
  simp only [hu.dvd_mul_left]

private lemma joint_inverse {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X ^ n ∈ degreeLT F n) :
    joint κ n s h f = joint κ n s⁻¹ (-C ((s : F)⁻¹) * h) (fun x y => f y x) := by
  let _ : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hv := OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh.2)
  have hv' := OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp (valid_inverse s h hh).2)
  unfold joint
  rw [series_swap]
  congr 1
  let a := DswLeastPrime.dswG (s : F) h
  let b := DswLeastPrime.dswG (↑(s⁻¹) : F) (-C ((s : F)⁻¹) * h)
  have hi : (↑(s⁻¹) : F) = (s : F)⁻¹ := by simp
  have ba (P : Polynomial F) : b (a P) = P := by
    dsimp only [a, b, DswLeastPrime.dswG]
    rw [hi, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ s.ne_zero, map_one,
      one_mul, neg_mul, add_neg_cancel_right]
  have ab (P : Polynomial F) : a (b P) = P := by
    dsimp only [a, b, DswLeastPrime.dswG]
    rw [hi, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ s.ne_zero,
      map_one, one_mul, sub_add_cancel]
  let summand := fun (u : Multiset ℕ → Multiset ℕ → ℝ) (P Q : Polynomial F) =>
    if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
        (∀ j ∈ typ P, min ⌊κ * n⌋₊ (n - 1) < j) ∧
        (∀ j ∈ typ Q, min ⌊κ * n⌋₊ (n - 1) < j)
    then u (typ P) (typ Q) else 0
  refine (TubeSieve.mon_sum n (fun P => summand f P (a P))).trans
    (Eq.trans ?_ (TubeSieve.mon_sum n (fun Q => summand (fun x y => f y x) Q (b Q))).symm)
  rw [← EightSecondProof.monics_eq_mon hp n]
  refine Finset.sum_bij' (fun P _ => a P) (fun Q _ => b Q)
    (fun _ hP => DswLeastPrime.G_mem_monics hv hP)
    (fun _ hQ => DswLeastPrime.G_mem_monics hv' hQ)
    (fun P _ => ba P) (fun Q _ => ab Q) ?_
  intro P hP
  have hm := OddGoldbach.mem_monics.mp hP
  have ha : (a P).Monic ∧ (a P).natDegree = n := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hv hP)
  rw [ba]
  dsimp only [summand]
  rw [mul_comm (a P) P]
  exact if_congr
    ⟨fun t => ⟨hm.1, hm.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩,
     fun t => ⟨ha.1, ha.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩⟩ rfl rfl

private lemma emp_flip {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ)
    (hh : good n s h) :
    emp κ n s h g f = emp κ n s⁻¹ (-C ((s : F)⁻¹) * h) f g := by
  have hm : (fun x y => g x * f y) = (fun x y => f y * g x) := by
    funext x y
    exact mul_comm _ _
  change joint κ n s h (fun x y => g x * f y) = _
  rw [hm]
  exact joint_inverse hp κ n s h (fun x y => f y * g x) hh

private lemma joint_abs_bound {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (hh : good n s h)
    (S M : Multiset ℕ → Multiset ℕ → ℝ) (hS : ∀ x y, |S x y| ≤ M x y) :
    |joint κ n s h S| ≤ joint κ n s h M := by
  have hsing : 0 < sing h := by
    change 0 < TubeSieve.series h
    rw [TubeSieve.series_eq]
    exact TubeSieve.sing_pos (TubeSieve.parity h2) hh.1
  have hc : 0 ≤ (n : ℝ)^2 / ((Fintype.card F : ℝ)^n * sing h) := by positivity
  unfold joint
  rw [abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hc
  refine sum_le_sum fun x _ => ?_
  dsimp only
  split
  · exact hS _ _
  · exact abs_zero.le

private lemma plain_mark_eq (i a n : ℕ) :
    plain i a 0 n = OddtwinHalfOddPeelingProof.mark n (box i) (hat i a) := by
  funext m
  unfold plain OddtwinHalfOddPeelingProof.mark
  refine sum_congr rfl fun U _ => ?_
  have hu : ∀ x ∈ U, 0 ≤ (x.1.1 : ℝ) / n := fun _ _ => by positivity
  dsimp only
  exact if_congr ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩ rfl rfl

private lemma plain_model_bound (i a : ℕ) (hl : 2400 ≤ i) (hu : i < 3420)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, |model κ n (plain i a 0 n)| ≤ δ := by
  have hb : ∀ t ∈ box i, 1 / 5 ≤ t ∧ t ≤ 21 / 40 := by
    have h₁ : (2400 : ℝ) ≤ i := by exact_mod_cast hl
    have h₂ : (i : ℝ) < 3420 := by exact_mod_cast hu
    intro t ht
    constructor
    · linarith only [ht.1, h₁]
    · linarith only [ht.2, h₂]
  obtain ⟨k, hk, h⟩ := OddtwinHalfOddPeelingProof.model_bound_wide
    (box i) (hat i a) hb (fun _ ht => hat_bound i a ht) hδ
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [h κ hκ hκk] with n hn
  rw [plain_mark_eq]
  exact hn

private lemma symm_bound (u v x y t ε : ℝ)
    (hu : |u| ≤ x + ε / 2) (hv : |v| ≤ y + ε / 2) (ht : |t| ≤ ε / 2) :
    |((u - t) + (v - t)) / 2| ≤ (x + y) / 2 + ε := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  exact abs_le.mpr ⟨by linarith only [hu₁, hv₁, ht₂], by linarith only [hu₂, hv₂, ht₁]⟩

theorem final (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (i j a b : ℕ) (hj : 2400 ≤ j) (hji : j ≤ i) (hi : i < 3420)
    (S M : ℕ → Multiset ℕ → Multiset ℕ → ℝ) (hS : ∀ n x y, |S n x y| ≤ M n x y)
    (hv : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (plain i a 0 n) (plain j b 0 n) - joint κ n s h (S n))) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
        |D κ n s h (plain i a 0 n) (plain j b 0 n)| ≤
          (joint κ n s h (M n) + joint κ n s h (fun x y => M n y x)) / 2 + ε := by
  have hp : 3 ≤ ringChar F := by
    have hp2 := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro he
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [he] at heq
      simpa using heq
    omega
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsqrt : 0 < Real.sqrt (ε / 2) := Real.sqrt_pos.mpr hhalf
  obtain ⟨kv, hkv, hv'⟩ := hv (ε / 2) hhalf
  obtain ⟨ki, hki, hmi⟩ := plain_model_bound i a (hj.trans hji) hi hsqrt
  obtain ⟨kj, hkj, hmj⟩ := plain_model_bound j b hj (hji.trans_lt hi) hsqrt
  refine ⟨min kv (min ki kj), lt_min hkv (lt_min hki hkj), fun κ hκ hκk => ?_⟩
  obtain ⟨hκv, hκij⟩ := le_min_iff.mp hκk
  obtain ⟨hκi, hκj⟩ := le_min_iff.mp hκij
  filter_upwards [hv' κ hκ hκv, hmi κ hκ hκi, hmj κ hκ hκj] with n hvan hmi' hmj'
  let f := plain i a 0 n
  let g := plain j b 0 n
  have hprod : |model κ n f * model κ n g| ≤ ε / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hmi' hmj' (abs_nonneg _) hsqrt.le).trans_eq (Real.mul_self_sqrt hhalf.le)
  have hdir (s : Fˣ) (h : Polynomial F) (hh : good n s h) :
      |emp κ n s h f g| ≤ joint κ n s h (M n) + ε / 2 := by
    have he : |emp κ n s h f g - joint κ n s h (S n)| ≤ ε / 2 := hvan s h hh
    have hmaj := joint_abs_bound h2 κ n s h hh (S n) (M n) (hS n)
    calc
      _ = |emp κ n s h f g - joint κ n s h (S n) + joint κ n s h (S n)| := by
        rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add he hmaj).trans_eq (add_comm _ _))
  intro s h hh
  have hrev : |emp κ n s h g f| ≤ joint κ n s h (fun x y => M n y x) + ε / 2 := by
    rw [emp_flip hp κ n s h f g hh, joint_inverse hp κ n s h (fun x y => M n y x) hh]
    exact hdir s⁻¹ _ (valid_inverse s h hh)
  change |D κ n s h f g| ≤ _
  unfold D dir
  rw [mul_comm (model κ n g) (model κ n f)]
  exact symm_bound _ _ _ _ _ _ (hdir s h hh) hrev hprod

end
end Hat
