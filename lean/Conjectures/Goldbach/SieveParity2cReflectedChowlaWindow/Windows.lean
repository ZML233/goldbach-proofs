import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Divisors

/- Ordered factorizations over arbitrary finite coordinate sets. We keep the
   Möbius factors separate even when two coordinates have a common prime. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ReflectedWindow

variable {k H : ℕ}

def window (H : ℕ) (x Δ : ℝ) : Finset ℕ :=
  (Icc 1 H).filter fun n => x < (n : ℝ) ∧ (n : ℝ) ≤ x * Δ

def windows (H : ℕ) (M : Fin k → ℝ) (Δ : ℝ) (i : Fin k) : Finset ℕ :=
  window H (M i) Δ

def Positive (B : Fin k → Finset ℕ) : Prop :=
  ∀ i, ∀ n ∈ B i, 0 < n

lemma mem_window {x Δ : ℝ} {n : ℕ} :
    n ∈ window H x Δ ↔ (1 ≤ n ∧ n ≤ H) ∧ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Δ := by
  simp only [window, mem_filter, mem_Icc]

lemma windows_pos (H : ℕ) (M : Fin k → ℝ) (Δ : ℝ) : Positive (windows H M Δ) :=
  fun _ _ hn => (mem_window.mp hn).1.1

def valT (m : Fin k → ℕ) := ∏ i, m i

def signT (m : Fin k → ℕ) : ℝ := ∏ i, (ArithmeticFunction.moebius (m i) : ℝ)

def choices (B : Fin k → Finset ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset B

def fibre (B : Fin k → Finset ℕ) (u : ℕ) := (choices B).filter fun m => valT m = u

def coeff (B : Fin k → Finset ℕ) (u : ℕ) : ℝ := ∑ m ∈ fibre B u, signT m

lemma mem_choices {B : Fin k → Finset ℕ} {m : Fin k → ℕ} :
    m ∈ choices B ↔ ∀ i, m i ∈ B i := Fintype.mem_piFinset

lemma mem_fibre {B : Fin k → Finset ℕ} {m : Fin k → ℕ} {u : ℕ} :
    m ∈ fibre B u ↔ m ∈ choices B ∧ valT m = u := mem_filter

lemma valT_pos {B : Fin k → Finset ℕ} (hB : Positive B)
    {m : Fin k → ℕ} (hm : m ∈ choices B) : 0 < valT m :=
  Finset.prod_pos fun i _ => hB i _ (mem_choices.mp hm i)

lemma dvd_valT (m : Fin k → ℕ) (i : Fin k) : m i ∣ valT m :=
  Finset.dvd_prod_of_mem m (mem_univ i)

lemma abs_signT_le_one (m : Fin k → ℕ) : |signT m| ≤ 1 := by
  rw [signT, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_moebius_real_le_one _)

lemma card_fibre_le {B : Fin k → Finset ℕ} (hB : Positive B) (u : ℕ) :
    (fibre B u).card ≤ tauK k u := by
  rw [tauK_eq_card_factorizationSet]
  let f := fun (m : Fin k → ℕ) (i : Fin k) => (⟨min (m i) u, by omega⟩ : Fin (u+1))
  have hval : ∀ m ∈ fibre B u, ∀ i, (f m i : ℕ) = m i := by
    intro m hm i
    rcases mem_fibre.mp hm with ⟨hb, rfl⟩
    exact min_eq_left (Nat.le_of_dvd (valT_pos hB hb) (dvd_valT m i))
  refine card_le_card_of_injOn f ?_ ?_
  · intro m hm
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro i
      rw [hval m hm i]
      exact hB i _ (mem_choices.mp (mem_fibre.mp hm).1 i)
    · simp_rw [hval m hm]
      exact (mem_fibre.mp hm).2
  · intro m hm n hn heq
    funext i
    rw [← hval m hm i, ← hval n hn i, heq]

lemma abs_coeff_le {B : Fin k → Finset ℕ} (hB : Positive B) (u : ℕ) :
    |coeff B u| ≤ (tauK k u : ℝ) := by
  calc
    |coeff B u| ≤ ∑ m ∈ fibre B u, |signT m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ fibre B u, (1 : ℝ) := sum_le_sum fun m _ => abs_signT_le_one m
    _ = ((fibre B u).card : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr (card_fibre_le hB _)

lemma sum_coeff_filter (B : Fin k → Finset ℕ) (s : Finset ℕ) :
    ∑ u ∈ s, coeff B u = ∑ m ∈ (choices B).filter (fun m => valT m ∈ s), signT m :=
  sum_fiberwise_eq_sum_filter _ _ valT signT

def others (B : Fin (k+1) → Finset ℕ) (i : Fin (k+1)) (j : Fin k) := B (i.succAbove j)

lemma others_pos {B : Fin (k+1) → Finset ℕ} (hB : Positive B) (i : Fin (k+1)) :
    Positive (others B i) := fun j => hB (i.succAbove j)

def joinAt (i : Fin (k+1)) (x : ℕ) (r : Fin k → ℕ) : Fin (k+1) → ℕ :=
  i.insertNth (α := fun _ => ℕ) x r

lemma joinAt_same (i : Fin (k+1)) (x : ℕ) (r : Fin k → ℕ) :
    joinAt i x r i = x := Fin.insertNth_apply_same _ _ _

lemma joinAt_other (i : Fin (k+1)) (x : ℕ) (r : Fin k → ℕ) (j : Fin k) :
    joinAt i x r (i.succAbove j) = r j := Fin.insertNth_apply_succAbove _ _ _ _

lemma valT_joinAt (i : Fin (k+1)) (x : ℕ) (r : Fin k → ℕ) :
    valT (joinAt i x r) = x * valT r := by
  rw [valT, Fin.prod_univ_succAbove _ i, joinAt_same]
  simp only [joinAt_other, valT]

lemma signT_joinAt (i : Fin (k+1)) (x : ℕ) (r : Fin k → ℕ) :
    signT (joinAt i x r) = (ArithmeticFunction.moebius x : ℝ) * signT r := by
  rw [signT, Fin.prod_univ_succAbove _ i, joinAt_same]
  simp only [joinAt_other, signT]

lemma sum_choices_at {R : Type*} [AddCommMonoid R] (B : Fin (k+1) → Finset ℕ)
    (i : Fin (k+1)) (f : (Fin (k+1) → ℕ) → R) :
    ∑ m ∈ choices B, f m =
      ∑ r ∈ choices (others B i), ∑ x ∈ B i, f (joinAt i x r) := by
  rw [sum_comm, ← sum_product']
  symm
  refine sum_bij (fun z _ => joinAt i z.1 z.2) ?_ ?_ ?_ (fun z _ => rfl)
  · intro z hz
    rcases mem_product.mp hz with ⟨hx, hr⟩
    rw [mem_choices, Fin.forall_iff_succAbove i]
    simp only [joinAt_same, joinAt_other]
    exact ⟨hx, mem_choices.mp hr⟩
  · intro z _ y _ he
    exact (Fin.insertNthEquiv (fun _ => ℕ) i).injective he
  · intro m hm
    refine ⟨(m i, m ∘ i.succAbove), mem_product.mpr ⟨mem_choices.mp hm i,
      mem_choices.mpr (fun j => mem_choices.mp hm _)⟩, ?_⟩
    exact (Fin.insertNthEquiv (fun _ => ℕ) i).apply_symm_apply m

def atom (S : Finset ℕ) (x : ℕ) : ℝ :=
  if x ∈ S then (ArithmeticFunction.moebius x : ℝ) else 0

lemma coeff_at (B : Fin (k+1) → Finset ℕ) (hB : Positive B) (i : Fin (k+1)) (u : ℕ) :
    coeff B u = ∑ d ∈ u.divisors, atom (B i) (u / d) * coeff (others B i) d := by
  simp only [coeff, fibre, sum_filter]
  rw [sum_choices_at B i]
  simp_rw [mul_sum]
  rw [sum_comm (s := u.divisors)]
  refine sum_congr rfl fun r hr => ?_
  have hd := valT_pos (others_pos hB i) hr
  simp only [valT_joinAt, signT_joinAt]
  by_cases hdv : valT r ∈ u.divisors
  · have hud := Nat.dvd_of_mem_divisors hdv
    rw [sum_eq_single_of_mem _ hdv]
    · rw [ite_eq_left rfl, atom]
      by_cases hmem : u / valT r ∈ B i
      · rw [ite_eq_left hmem, sum_eq_single_of_mem _ hmem]
        · rw [ite_eq_left (Nat.div_mul_cancel hud)]
        · intro x _ hx
          exact ite_eq_right (fun he => hx (Nat.eq_div_of_mul_eq_left hd.ne' he))
      · rw [ite_eq_right hmem, zero_mul]
        refine sum_eq_zero fun x hx => ite_eq_right fun he => ?_
        exact hmem ((Nat.eq_div_of_mul_eq_left hd.ne' he) ▸ hx)
    · intro d _ hn
      rw [ite_eq_right (Ne.symm hn), mul_zero]
  · rw [sum_eq_zero, sum_eq_zero]
    · intro d hm
      rw [ite_eq_right (show valT r ≠ d from fun he => hdv (he.symm ▸ hm)), mul_zero]
    · intro x hx
      refine ite_eq_right ?_
      intro he
      apply hdv
      rw [Nat.mem_divisors, ← he]
      exact ⟨dvd_mul_left _ _, (Nat.mul_pos (hB i _ hx) hd).ne'⟩


end ReflectedWindow
