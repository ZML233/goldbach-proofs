import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

namespace Fqgl2KloostermanTwistedMultiplicativity

open Polynomial Finset
open scoped Classical

private noncomputable def mkV {F : Type} [Field F] (k : ℕ) (c : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private noncomputable def toV {F : Type} [Field F] (k : ℕ) (p : Polynomial F) : Fin k → F :=
  fun i => p.coeff (i : ℕ)

private noncomputable def resChar {F : Type} [Field F] (ψ : AddChar F ℂ)
    (c A : Polynomial F) : ℂ :=
  ψ ((A %ₘ c).coeff (c.natDegree - 1))

private noncomputable def modInv {F : Type} [Field F] (x c : Polynomial F) : Polynomial F :=
  if h : IsCoprime x c then h.choose else 0

private lemma coeff_finset_sum {F : Type} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial F) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma mkV_coeff {F : Type} [Field F] (k : ℕ) (c : Fin k → F) (n : ℕ) :
    (mkV k c).coeff n = if h : n < k then c ⟨n, h⟩ else 0 := by
  unfold mkV
  rw [coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      have hne : n ≠ (i : ℕ) := fun heq => hi (Fin.ext heq.symm)
      simp [hne]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro i _
    have hne : n ≠ (i : ℕ) := fun heq => h (heq ▸ i.isLt)
    simp [hne]

private lemma degree_lt_of_coeff_eq_zero {F : Type} [Field F] {p c : Polynomial F}
    (hc : c.Monic) (hcoeff : ∀ n, c.natDegree ≤ n → p.coeff n = 0) :
    p.degree < c.degree := by
  by_cases hp : p = 0
  · subst hp
    rw [degree_zero, degree_eq_natDegree hc.ne_zero]
    exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree hp, degree_eq_natDegree hc.ne_zero]
    exact_mod_cast lt_of_not_ge fun hle =>
      leadingCoeff_ne_zero.mpr hp (hcoeff p.natDegree hle)

private lemma mkV_degree_lt {F : Type} [Field F] {c : Polynomial F}
    (hc : c.Monic) (x : Fin c.natDegree → F) :
    (mkV c.natDegree x).degree < c.degree := by
  apply degree_lt_of_coeff_eq_zero hc
  intro n hn
  rw [mkV_coeff, dite_eq_right_iff]
  intro hlt
  exact absurd hlt (not_lt.mpr hn)

private lemma toV_mkV {F : Type} [Field F] (k : ℕ) (x : Fin k → F) :
    toV k (mkV k x) = x := by
  ext i
  simp [toV, mkV_coeff, i.isLt]

private lemma mkV_toV {F : Type} [Field F] {p c : Polynomial F}
    (hc : c.Monic) (hdeg : p.degree < c.degree) :
    mkV c.natDegree (toV c.natDegree p) = p := by
  ext n
  rw [mkV_coeff]
  split_ifs with h
  · rfl
  · symm
    apply coeff_eq_zero_of_degree_lt
    refine lt_of_lt_of_le hdeg ?_
    rw [degree_eq_natDegree hc.ne_zero]
    exact_mod_cast le_of_not_gt h

private lemma mkV_modByMonic {F : Type} [Field F] {c : Polynomial F}
    (hc : c.Monic) (x : Fin c.natDegree → F) :
    mkV c.natDegree x %ₘ c = mkV c.natDegree x :=
  (modByMonic_eq_self_iff hc).mpr (mkV_degree_lt hc x)

private lemma dvd_sub_modByMonic {F : Type} [Field F] {A c : Polynomial F} (_hc : c.Monic) :
    c ∣ A - A %ₘ c := by
  refine ⟨A /ₘ c, ?_⟩
  have h := modByMonic_add_div A c
  exact (eq_sub_of_add_eq' h).symm

private lemma modByMonic_eq_of_dvd_sub {F : Type} [Field F] {A B c : Polynomial F}
    (hc : c.Monic) (hdvd : c ∣ A - B) :
    A %ₘ c = B %ₘ c := by
  have h0 : (A - B) %ₘ c = 0 := (modByMonic_eq_zero_iff_dvd hc).mpr hdvd
  have hsub : (A - B) %ₘ c = A %ₘ c - B %ₘ c := sub_modByMonic A B c
  rw [hsub] at h0
  exact sub_eq_zero.mp h0

private lemma dvd_sub_of_modByMonic_eq {F : Type} [Field F] {A B c : Polynomial F}
    (hc : c.Monic) (heq : A %ₘ c = B %ₘ c) :
    c ∣ A - B := by
  have h1 := dvd_sub_modByMonic (A := A) hc
  have h2 := dvd_sub_modByMonic (A := B) hc
  have h3 := dvd_sub h1 h2
  rwa [heq, sub_sub_sub_cancel_right] at h3

private lemma isCoprime_modByMonic_iff {F : Type} [Field F] {P c : Polynomial F}
    (_hc : c.Monic) :
    IsCoprime (P %ₘ c) c ↔ IsCoprime P c := by
  have hdiv := modByMonic_add_div P c
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b - a * (P /ₘ c), ?_⟩
    calc
      a * P + (b - a * (P /ₘ c)) * c
          = a * (P %ₘ c + c * (P /ₘ c)) + (b - a * (P /ₘ c)) * c := by rw [hdiv]
      _ = a * (P %ₘ c) + b * c := by ring
      _ = 1 := hab
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b + a * (P /ₘ c), ?_⟩
    calc
      a * (P %ₘ c) + (b + a * (P /ₘ c)) * c
          = a * (P %ₘ c + c * (P /ₘ c)) + b * c := by ring
      _ = a * P + b * c := by rw [hdiv]
      _ = 1 := hab

private lemma modInv_dvd {F : Type} [Field F] {x c : Polynomial F} (h : IsCoprime x c) :
    c ∣ modInv x c * x - 1 := by
  have hspec : ∃ v, modInv x c * x + v * c = 1 := by
    unfold modInv
    simp only [h, ↓reduceDIte]
    exact h.choose_spec
  rcases hspec with ⟨v, hv⟩
  refine ⟨-v, ?_⟩
  calc
    modInv x c * x - 1 = modInv x c * x - (modInv x c * x + v * c) := by rw [hv]
    _ = c * (-v) := by ring

private lemma dvd_sub_of_mul_sub_one_dvd {F : Type} [Field F] {c p₁ p₂ q₁ q₂ : Polynomial F}
    (h1 : c ∣ q₁ * p₁ - 1) (h2 : c ∣ q₂ * p₂ - 1) (hp : c ∣ p₁ - p₂) :
    c ∣ q₁ - q₂ := by
  have hcomb :
      q₁ - q₂ =
        (q₁ * p₁ - 1) * q₂ - q₁ * (q₂ * p₂ - 1) - q₁ * q₂ * (p₁ - p₂) := by
    ring
  rw [hcomb]
  exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left h1 q₂) (dvd_mul_of_dvd_right h2 q₁))
    (dvd_mul_of_dvd_right hp (q₁ * q₂))

private lemma resChar_congr {F : Type} [Field F] (ψ : AddChar F ℂ) {c A B : Polynomial F}
    (hc : c.Monic) (hdvd : c ∣ A - B) :
    resChar ψ c A = resChar ψ c B := by
  unfold resChar
  rw [modByMonic_eq_of_dvd_sub hc hdvd]

private lemma coeff_mul_monic_top {F : Type} [Field F] {R c : Polynomial F} {d : ℕ}
    (hc : c.Monic) (hd : 1 ≤ d) (hR : ∀ i, d ≤ i → R.coeff i = 0) :
    (R * c).coeff (d + c.natDegree - 1) = R.coeff (d - 1) := by
  rw [coeff_mul]
  have hmem : (d - 1, c.natDegree) ∈ Finset.antidiagonal (d + c.natDegree - 1) := by
    rw [Finset.mem_antidiagonal]
    omega
  rw [Finset.sum_eq_single (d - 1, c.natDegree)]
  · rw [hc.coeff_natDegree, mul_one]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases hi : d ≤ x.1
    · rw [hR x.1 hi, zero_mul]
    · have hj : c.natDegree < x.2 := by
        rcases x with ⟨i, j⟩
        simp only at hx hne hi ⊢
        have hne' : ¬ (i = d - 1 ∧ j = c.natDegree) := by
          rintro ⟨rfl, rfl⟩
          exact hne rfl
        omega
      rw [coeff_eq_zero_of_natDegree_lt hj, mul_zero]
  · intro habs
    exact absurd hmem habs

private lemma monic_eq_one_of_natDegree_zero {F : Type} [Field F] {c : Polynomial F}
    (hc : c.Monic) (h0 : c.natDegree = 0) :
    c = 1 := by
  rw [eq_C_of_natDegree_eq_zero h0]
  have hlead : c.coeff 0 = 1 := by
    have := hc.coeff_natDegree
    rwa [h0] at this
  rw [hlead, map_one]

private lemma resChar_mul {F : Type} [Field F] (ψ : AddChar F ℂ)
    {c₁ c₂ : Polynomial F} (hc₁ : c₁.Monic) (hc₂ : c₂.Monic) (hcop : IsCoprime c₁ c₂)
    (A : Polynomial F) :
    resChar ψ (c₁ * c₂) A =
      resChar ψ c₁ (modInv c₂ c₁ * A) * resChar ψ c₂ (modInv c₁ c₂ * A) := by
  unfold resChar
  rw [← ψ.map_add_eq_mul]
  congr 1
  by_cases hd₁ : c₁.natDegree = 0
  · have hc1 : c₁ = 1 := monic_eq_one_of_natDegree_zero hc₁ hd₁
    subst hc1
    simp only [one_mul, modByMonic_one, coeff_zero, zero_add]
    have hu₂ : c₂ ∣ modInv 1 c₂ * 1 - 1 := modInv_dvd hcop
    have hdvd : c₂ ∣ A - modInv 1 c₂ * A := by
      have : A - modInv 1 c₂ * A = -((modInv 1 c₂ * 1 - 1) * A) := by ring
      rw [this]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left hu₂ A)
    rw [modByMonic_eq_of_dvd_sub hc₂ hdvd]
  · by_cases hd₂ : c₂.natDegree = 0
    · have hc2 : c₂ = 1 := monic_eq_one_of_natDegree_zero hc₂ hd₂
      subst hc2
      simp only [mul_one, modByMonic_one, coeff_zero, add_zero]
      have hu₁ : c₁ ∣ modInv 1 c₁ * 1 - 1 := modInv_dvd hcop.symm
      have hdvd : c₁ ∣ A - modInv 1 c₁ * A := by
        have : A - modInv 1 c₁ * A = -((modInv 1 c₁ * 1 - 1) * A) := by ring
        rw [this]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left hu₁ A)
      rw [modByMonic_eq_of_dvd_sub hc₁ hdvd]
    · have h1 : 1 ≤ c₁.natDegree := Nat.one_le_iff_ne_zero.mpr hd₁
      have h2 : 1 ≤ c₂.natDegree := Nat.one_le_iff_ne_zero.mpr hd₂
      set u₁ := modInv c₂ c₁
      set u₂ := modInv c₁ c₂
      set R₁ := (u₁ * A) %ₘ c₁
      set R₂ := (u₂ * A) %ₘ c₂
      set R := R₁ * c₂ + R₂ * c₁
      have hc12 : (c₁ * c₂).Monic := hc₁.mul hc₂
      have hR₁deg : R₁.degree < c₁.degree := degree_modByMonic_lt (u₁ * A) hc₁
      have hR₂deg : R₂.degree < c₂.degree := degree_modByMonic_lt (u₂ * A) hc₂
      have hRdeg : R.degree < (c₁ * c₂).degree := by
        have hlt1 : (R₁ * c₂).degree < (c₁ * c₂).degree := by
          rw [degree_mul, degree_mul]
          exact WithBot.add_lt_add_right (degree_ne_bot.mpr hc₂.ne_zero) hR₁deg
        have hlt2 : (R₂ * c₁).degree < (c₁ * c₂).degree := by
          rw [degree_mul, degree_mul, add_comm c₁.degree c₂.degree]
          exact WithBot.add_lt_add_right (degree_ne_bot.mpr hc₁.ne_zero) hR₂deg
        exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hlt1 hlt2)
      have hdvd1 : c₁ ∣ R - A := by
        have hu1 : c₁ ∣ u₁ * c₂ - 1 := modInv_dvd hcop.symm
        have hrem1 : c₁ ∣ u₁ * A - R₁ := dvd_sub_modByMonic hc₁
        have heq : R - A = -((u₁ * A - R₁) * c₂) + (u₁ * c₂ - 1) * A + R₂ * c₁ := by
          dsimp only [R]; ring
        rw [heq]
        exact dvd_add
          (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left hrem1 c₂)) (dvd_mul_of_dvd_left hu1 A))
          (dvd_mul_left c₁ R₂)
      have hdvd2 : c₂ ∣ R - A := by
        have hu2 : c₂ ∣ u₂ * c₁ - 1 := modInv_dvd hcop
        have hrem2 : c₂ ∣ u₂ * A - R₂ := dvd_sub_modByMonic hc₂
        have heq : R - A = R₁ * c₂ - (u₂ * A - R₂) * c₁ + (u₂ * c₁ - 1) * A := by
          dsimp only [R]; ring
        rw [heq]
        exact dvd_add
          (dvd_sub (dvd_mul_left c₂ R₁) (dvd_mul_of_dvd_left hrem2 c₁))
          (dvd_mul_of_dvd_left hu2 A)
      have hdvd12 : c₁ * c₂ ∣ A - R := by
        have hRA : c₁ * c₂ ∣ R - A := hcop.mul_dvd hdvd1 hdvd2
        simpa [neg_sub] using dvd_neg.mpr hRA
      have hmod : A %ₘ (c₁ * c₂) = R := by
        rw [modByMonic_eq_of_dvd_sub hc12 hdvd12, (modByMonic_eq_self_iff hc12).mpr hRdeg]
      have hdeg12 : (c₁ * c₂).natDegree = c₁.natDegree + c₂.natDegree :=
        natDegree_mul hc₁.ne_zero hc₂.ne_zero
      rw [hmod, hdeg12]
      dsimp only [R]
      rw [coeff_add]
      have hR1zero : ∀ i, c₁.natDegree ≤ i → R₁.coeff i = 0 := by
        intro i hi
        apply coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le hR₁deg ?_
        rw [degree_eq_natDegree hc₁.ne_zero]
        exact_mod_cast hi
      have hR2zero : ∀ i, c₂.natDegree ≤ i → R₂.coeff i = 0 := by
        intro i hi
        apply coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le hR₂deg ?_
        rw [degree_eq_natDegree hc₂.ne_zero]
        exact_mod_cast hi
      have hcR1 := coeff_mul_monic_top hc₂ h1 hR1zero
      have hcR2 := coeff_mul_monic_top hc₁ h2 hR2zero
      rw [add_comm c₂.natDegree c₁.natDegree] at hcR2
      rw [hcR1, hcR2]

private lemma kloosterman_twisted_multiplicativity {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (c₁ c₂ a b : Polynomial F)
    (hc₁ : c₁.Monic) (hc₂ : c₂.Monic) (hcop : IsCoprime c₁ c₂) :
    (∑ x ∈ (Finset.univ : Finset (Fin (c₁ * c₂).natDegree → F)).filter
      (fun x => IsCoprime (mkV (c₁ * c₂).natDegree x) (c₁ * c₂)),
      resChar ψ (c₁ * c₂)
        (a * mkV (c₁ * c₂).natDegree x + b * modInv (mkV (c₁ * c₂).natDegree x) (c₁ * c₂))) =
    (∑ x ∈ (Finset.univ : Finset (Fin c₁.natDegree → F)).filter
      (fun x => IsCoprime (mkV c₁.natDegree x) c₁),
      resChar ψ c₁
        ((a * modInv c₂ c₁) * mkV c₁.natDegree x +
         (b * modInv c₂ c₁) * modInv (mkV c₁.natDegree x) c₁)) *
    (∑ x ∈ (Finset.univ : Finset (Fin c₂.natDegree → F)).filter
      (fun x => IsCoprime (mkV c₂.natDegree x) c₂),
      resChar ψ c₂
        ((a * modInv c₁ c₂) * mkV c₂.natDegree x +
         (b * modInv c₁ c₂) * modInv (mkV c₂.natDegree x) c₂)) := by
  have hc12 : (c₁ * c₂).Monic := hc₁.mul hc₂
  set u₁ := modInv c₂ c₁
  set u₂ := modInv c₁ c₂
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij
    (fun x _ =>
      (toV c₁.natDegree (mkV (c₁ * c₂).natDegree x %ₘ c₁),
       toV c₂.natDegree (mkV (c₁ * c₂).natDegree x %ₘ c₂)))
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hcopP : IsCoprime (mkV (c₁ * c₂).natDegree x) (c₁ * c₂) := hx.2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
    · rw [mkV_toV hc₁ (degree_modByMonic_lt _ hc₁)]
      exact (isCoprime_modByMonic_iff hc₁).mpr hcopP.of_mul_right_left
    · rw [mkV_toV hc₂ (degree_modByMonic_lt _ hc₂)]
      exact (isCoprime_modByMonic_iff hc₂).mpr hcopP.of_mul_right_right
  · intro x hx y hy hxy
    have h1 := congr_arg Prod.fst hxy
    have h2 := congr_arg Prod.snd hxy
    have hP1 : mkV (c₁ * c₂).natDegree x %ₘ c₁ = mkV (c₁ * c₂).natDegree y %ₘ c₁ := by
      have := congr_arg (mkV c₁.natDegree) h1
      rwa [mkV_toV hc₁ (degree_modByMonic_lt _ hc₁),
           mkV_toV hc₁ (degree_modByMonic_lt _ hc₁)] at this
    have hP2 : mkV (c₁ * c₂).natDegree x %ₘ c₂ = mkV (c₁ * c₂).natDegree y %ₘ c₂ := by
      have := congr_arg (mkV c₂.natDegree) h2
      rwa [mkV_toV hc₂ (degree_modByMonic_lt _ hc₂),
           mkV_toV hc₂ (degree_modByMonic_lt _ hc₂)] at this
    have hdvd12 : c₁ * c₂ ∣ mkV (c₁ * c₂).natDegree x - mkV (c₁ * c₂).natDegree y :=
      hcop.mul_dvd (dvd_sub_of_modByMonic_eq hc₁ hP1) (dvd_sub_of_modByMonic_eq hc₂ hP2)
    have hmod := modByMonic_eq_of_dvd_sub hc12 hdvd12
    rw [mkV_modByMonic hc12 x, mkV_modByMonic hc12 y] at hmod
    have := congr_arg (toV (c₁ * c₂).natDegree) hmod
    rwa [toV_mkV, toV_mkV] at this
  · rintro ⟨x₁, x₂⟩ hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    rcases hp with ⟨⟨_, hx₁⟩, ⟨_, hx₂⟩⟩
    set P₁ := mkV c₁.natDegree x₁
    set P₂ := mkV c₂.natDegree x₂
    set Q := P₁ * (u₁ * c₂) + P₂ * (u₂ * c₁)
    set P := Q %ₘ (c₁ * c₂)
    set x := toV (c₁ * c₂).natDegree P
    have hmkVx : mkV (c₁ * c₂).natDegree x = P :=
      mkV_toV hc12 (degree_modByMonic_lt Q hc12)
    have hPQ1 : c₁ ∣ P - P₁ := by
      have hPQ : c₁ ∣ P - Q := by
        have h12 : c₁ * c₂ ∣ Q - P := dvd_sub_modByMonic hc12
        exact dvd_trans (dvd_mul_right c₁ c₂) (by simpa [neg_sub] using dvd_neg.mpr h12)
      have hQP1 : c₁ ∣ Q - P₁ := by
        have hu1 : c₁ ∣ u₁ * c₂ - 1 := modInv_dvd hcop.symm
        have heq : Q - P₁ = P₁ * (u₁ * c₂ - 1) + (P₂ * u₂) * c₁ := by
          dsimp only [Q]; ring
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right hu1 P₁) (dvd_mul_left c₁ (P₂ * u₂))
      have : P - P₁ = (P - Q) + (Q - P₁) := by ring
      rw [this]
      exact dvd_add hPQ hQP1
    have hPQ2 : c₂ ∣ P - P₂ := by
      have hPQ : c₂ ∣ P - Q := by
        have h12 : c₁ * c₂ ∣ Q - P := dvd_sub_modByMonic hc12
        exact dvd_trans (dvd_mul_left c₂ c₁) (by simpa [neg_sub] using dvd_neg.mpr h12)
      have hQP2 : c₂ ∣ Q - P₂ := by
        have hu2 : c₂ ∣ u₂ * c₁ - 1 := modInv_dvd hcop
        have heq : Q - P₂ = (P₁ * u₁) * c₂ + P₂ * (u₂ * c₁ - 1) := by
          dsimp only [Q]; ring
        rw [heq]
        exact dvd_add (dvd_mul_left c₂ (P₁ * u₁)) (dvd_mul_of_dvd_right hu2 P₂)
      have : P - P₂ = (P - Q) + (Q - P₂) := by ring
      rw [this]
      exact dvd_add hPQ hQP2
    have hPmod1 : P %ₘ c₁ = P₁ := by
      rw [modByMonic_eq_of_dvd_sub hc₁ hPQ1, mkV_modByMonic hc₁ x₁]
    have hPmod2 : P %ₘ c₂ = P₂ := by
      rw [modByMonic_eq_of_dvd_sub hc₂ hPQ2, mkV_modByMonic hc₂ x₂]
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hmkVx]
      have hcop1 : IsCoprime P c₁ := (isCoprime_modByMonic_iff hc₁).mp (hPmod1 ▸ hx₁)
      have hcop2 : IsCoprime P c₂ := (isCoprime_modByMonic_iff hc₂).mp (hPmod2 ▸ hx₂)
      exact hcop1.mul_right hcop2
    · ext i
      · simp only [hmkVx, hPmod1, P₁, toV_mkV]
      · simp only [hmkVx, hPmod2, P₂, toV_mkV]
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hcopP : IsCoprime (mkV (c₁ * c₂).natDegree x) (c₁ * c₂) := hx.2
    set P := mkV (c₁ * c₂).natDegree x
    set P₁ := P %ₘ c₁
    set P₂ := P %ₘ c₂
    have hmk1 : mkV c₁.natDegree (toV c₁.natDegree P₁) = P₁ :=
      mkV_toV hc₁ (degree_modByMonic_lt P hc₁)
    have hmk2 : mkV c₂.natDegree (toV c₂.natDegree P₂) = P₂ :=
      mkV_toV hc₂ (degree_modByMonic_lt P hc₂)
    dsimp only
    rw [hmk1, hmk2]
    rw [resChar_mul ψ hc₁ hc₂ hcop]
    congr 1
    · apply resChar_congr ψ hc₁
      have hinvP : c₁ ∣ modInv P (c₁ * c₂) * P - 1 :=
        dvd_trans (dvd_mul_right c₁ c₂) (modInv_dvd hcopP)
      have hinvP1 : c₁ ∣ modInv P₁ c₁ * P₁ - 1 :=
        modInv_dvd ((isCoprime_modByMonic_iff hc₁).mpr hcopP.of_mul_right_left)
      have hPP1 : c₁ ∣ P - P₁ := dvd_sub_modByMonic hc₁
      have hinv_diff : c₁ ∣ modInv P (c₁ * c₂) - modInv P₁ c₁ :=
        dvd_sub_of_mul_sub_one_dvd hinvP hinvP1 hPP1
      have heq :
          u₁ * (a * P + b * modInv P (c₁ * c₂)) - (a * u₁ * P₁ + b * u₁ * modInv P₁ c₁) =
            (a * u₁) * (P - P₁) + (b * u₁) * (modInv P (c₁ * c₂) - modInv P₁ c₁) := by
        ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right hPP1 (a * u₁)) (dvd_mul_of_dvd_right hinv_diff (b * u₁))
    · apply resChar_congr ψ hc₂
      have hinvP : c₂ ∣ modInv P (c₁ * c₂) * P - 1 :=
        dvd_trans (dvd_mul_left c₂ c₁) (modInv_dvd hcopP)
      have hinvP2 : c₂ ∣ modInv P₂ c₂ * P₂ - 1 :=
        modInv_dvd ((isCoprime_modByMonic_iff hc₂).mpr hcopP.of_mul_right_right)
      have hPP2 : c₂ ∣ P - P₂ := dvd_sub_modByMonic hc₂
      have hinv_diff : c₂ ∣ modInv P (c₁ * c₂) - modInv P₂ c₂ :=
        dvd_sub_of_mul_sub_one_dvd hinvP hinvP2 hPP2
      have heq :
          u₂ * (a * P + b * modInv P (c₁ * c₂)) - (a * u₂ * P₂ + b * u₂ * modInv P₂ c₂) =
            (a * u₂) * (P - P₂) + (b * u₂) * (modInv P (c₁ * c₂) - modInv P₂ c₂) := by
        ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right hPP2 (a * u₂)) (dvd_mul_of_dvd_right hinv_diff (b * u₂))

end Fqgl2KloostermanTwistedMultiplicativity

theorem Conjectures.TwinPrimes.Fqgl2KloostermanTwistedMultiplicativity : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
        if h : IsCoprime x c then h.choose else 0
      let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
        ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun x => IsCoprime (mkV c.natDegree x) c),
          resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
      ∀ (c₁ c₂ a b : Polynomial F),
        c₁.Monic → c₂.Monic → IsCoprime c₁ c₂ →
        Kl (c₁ * c₂) a b =
          Kl c₁ (a * modInv c₂ c₁) (b * modInv c₂ c₁) *
          Kl c₂ (a * modInv c₁ c₂) (b * modInv c₁ c₂)) := by
  classical
  intro F _ _ ψ _ _ mkV resChar modInv Kl c₁ c₂ a b hc₁ hc₂ hcop
  exact Fqgl2KloostermanTwistedMultiplicativity.kloosterman_twisted_multiplicativity
    ψ c₁ c₂ a b hc₁ hc₂ hcop
