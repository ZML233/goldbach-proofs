import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeGaps.FourierNormalization

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/EulerChoices.lean
Apache License 2.0.
-/

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

theorem eulerChoices_norm_tsum_le {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (hw : Summable (eulerChoiceNorm w)) :
    (∑' c : EulerChoices A, ‖eulerChoiceTerm w c‖) ≤ Real.exp (∑' p, eulerChoiceNorm w p) := by
  classical
  have hc := eulerChoice_summable_norm w hw
  rw [hc.tsum_sigma]
  simp_rw [tsum_fintype, eulerChoice_sum_norm]
  have hs := summable_finsetProd_of_summable_nonneg (eulerChoiceNorm_nonneg w) hw
  apply hs.tsum_le_of_sum_le
  intro T
  calc
    _ ≤ ∑ s∈(T.biUnion id).powerset, ∏ p∈s, eulerChoiceNorm w p :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_powerset.mpr
        (Finset.subset_biUnion_of_mem id hs))
        (fun s _ _ => Finset.prod_nonneg fun _ _ => eulerChoiceNorm_nonneg w _)
    _ = ∏ p∈T.biUnion id, (1+eulerChoiceNorm w p) := (Finset.prod_one_add _).symm
    _ ≤ Real.exp (∑ p∈T.biUnion id, eulerChoiceNorm w p) :=
      Real.prod_one_add_le_exp_sum _ (eulerChoiceNorm_nonneg w)
    _ ≤ _ := Real.exp_le_exp.mpr (hw.sum_le_tsum _ fun p _ => eulerChoiceNorm_nonneg w p)

theorem primeMonomial_norm_le_rpow {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hS : S.Nonempty) {ε : ℝ} (hε : 0≤ε)
    (hz : ∀ i∈S, ε≤(z i).re) :
    ‖primeMonomial p z S‖ ≤ (p:ℝ)^(-ε) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have hl : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  obtain ⟨i,hi⟩ := hS
  have hs : ε≤∑ j∈S, (z j).re := (hz i hi).trans
    (Finset.single_le_sum (fun j hj => hε.trans (hz j hj)) hi)
  rw [primeMonomial, Complex.norm_exp, Real.rpow_def_of_pos hpR]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.re_sum]
  nlinarith

noncomputable def primeChoiceWeight {ι : Type*} (δ : ℕ) (z : ι → ℂ)
    (p : Nat.Primes) (S : Finset ι) : ℂ :=
  ((p:ℂ)-δ)⁻¹*((-1:ℂ)^S.card*primeMonomial p z S)

theorem primeChoiceWeight_norm_bound {ι : Type*} {δ : ℕ} (hδ : δ≤1)
    (z : ι → ℂ) (p : Nat.Primes) (S : Finset ι) (hS : S.Nonempty)
    {ε : ℝ} (hε : 0≤ε) (hz : ∀ i∈S, ε≤(z i).re) :
    ‖primeChoiceWeight δ z p S‖ ≤ 2/(p:ℝ)^(1+ε) := by
  have hd := delta_bounds p.property.two_le hδ
  have he' : ‖(p:ℂ)-δ‖ = (p:ℝ)-δ := by
    have h := Complex.norm_of_nonneg hd.1.le
    simpa using h
  have hp0 : (0:ℝ)<p := by exact_mod_cast p.property.pos
  calc
    _ = ((p:ℝ)-δ)⁻¹*‖primeMonomial p z S‖ := by
      simp only [primeChoiceWeight, norm_mul, norm_inv, he', norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
    _ ≤ (2*(p:ℝ)⁻¹)*(p:ℝ)^(-ε) :=
      mul_le_mul hd.2.1 (primeMonomial_norm_le_rpow p.property.one_le z S hS hε hz)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_neg hp0.le, Real.rpow_add hp0, Real.rpow_one]; field_simp

theorem prime_power_tsum_le_log_zeta {s : ℝ} (hs : 1<s) :
    (∑' p : Nat.Primes, 1/(p:ℝ)^s) ≤ Real.log (riemannZeta (s:ℂ)).re := by
  have hsum : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / ((n:ℝ)^s*Real.log n)) :=
    (Real.summable_one_div_nat_rpow.mpr hs).of_nonneg_of_le
      (mangoldt_log_term_nonneg s) (mangoldt_log_term_le s)
  have hprime := (Real.summable_one_div_nat_rpow.mpr hs).comp_injective
    (fun p q : Nat.Primes => Subtype.ext)
  have he (p : Nat.Primes) :
      ArithmeticFunction.vonMangoldt (p:ℕ)/((p:ℝ)^s*Real.log (p:ℝ)) = 1/(p:ℝ)^s := by
    have hl : Real.log (p:ℝ)≠0 := (Real.log_pos (by exact_mod_cast p.property.one_lt)).ne'
    rw [ArithmeticFunction.vonMangoldt_apply_prime p.property]
    field_simp
  rw [log_riemannZeta_eq hs]
  apply hprime.tsum_le_tsum_of_inj (fun p : Nat.Primes => (p:ℕ)) (fun _ _ => Subtype.ext)
    (fun n _ => mangoldt_log_term_nonneg s n) (fun p => (he p).symm.le) hsum

noncomputable def primeAllowedWeight {ι : Type*} (δ : ℕ) (A : ℕ → Finset (Finset ι))
    (z : ι → ℂ) (p : Nat.Primes) (S : {S // S∈A p}) : ℂ := primeChoiceWeight δ z p S

theorem primeAllowedWeight_norm_le {ι : Type*} {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0≤ε)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) (p : Nat.Primes) :
    eulerChoiceNorm (primeAllowedWeight δ A z) p ≤ (2*R)/(p:ℝ)^(1+ε) := by
  classical
  have hb : ∀ S : {S // S∈A p}, ‖primeAllowedWeight δ A z p S‖ ≤ 2/(p:ℝ)^(1+ε) :=
    fun S => primeChoiceWeight_norm_bound hδ z p S (hA p S S.property) hε (fun _ _ => hz _)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun S _ => hb S)
  have hs : ((A p).card:ℝ) ≤ R := by exact_mod_cast hR p
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe] at hh
  exact hh.trans (by calc
    _ ≤ (R:ℝ)*(2/(p:ℝ)^(1+ε)) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring)

theorem primeAllowedWeight_summable_norm {ι : Type*} {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    Summable (eulerChoiceNorm (primeAllowedWeight δ A z)) := by
  have hs := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1<1+ε)).comp_injective
    (fun p q : Nat.Primes => Subtype.ext)
  have hs' : Summable (fun p : Nat.Primes => (2*R)/(p:ℝ)^(1+ε)) := by
    simpa only [Function.comp_def, mul_one_div] using hs.mul_left (2*R:ℝ)
  exact hs'.of_nonneg_of_le (eulerChoiceNorm_nonneg _) (primeAllowedWeight_norm_le hδ A z
    hε.le hA hR hz)

theorem primeEulerChoices_hasProd {ι : Type*} {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    HasProd (fun p : Nat.Primes => eulerP p δ (A p) z)
      (∑' c : EulerChoices (fun p : Nat.Primes => {S // S∈A p}),
        eulerChoiceTerm (primeAllowedWeight δ A z) c) := by
  apply (eulerChoices_hasProd _ (primeAllowedWeight_summable_norm hδ A z hε hA hR hz)).congr_fun
  intro p
  simp only [eulerP, primeAllowedWeight, primeChoiceWeight, ← Finset.mul_sum,
    ]
  congr 2
  exact (Finset.sum_coe_sort (A p) (fun S => (-1:ℂ)^S.card*primeMonomial p z S)).symm

theorem primeEulerChoices_norm_tsum_le {ι : Type*} {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    (∑' c : EulerChoices (fun p : Nat.Primes => {S // S∈A p}),
        ‖eulerChoiceTerm (primeAllowedWeight δ A z) c‖) ≤
      Real.exp ((2*R)*Real.log (riemannZeta ((1+ε:ℝ):ℂ)).re) := by
  have hsum := primeAllowedWeight_summable_norm hδ A z hε hA hR hz
  refine (eulerChoices_norm_tsum_le _ hsum).trans (Real.exp_le_exp.mpr ?_)
  have hs := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1<1+ε)).comp_injective
    (fun p q : Nat.Primes => Subtype.ext)
  have hs' : Summable (fun p : Nat.Primes => (2*R)/(p:ℝ)^(1+ε)) := by
    simpa only [Function.comp_def, mul_one_div] using hs.mul_left (2*R:ℝ)
  calc
    _ ≤ ∑' p : Nat.Primes, (2*R)/(p:ℝ)^(1+ε) :=
      hsum.tsum_le_tsum (primeAllowedWeight_norm_le hδ A z hε.le hA hR hz) hs'
    _ = (2*R:ℝ)*(∑' p : Nat.Primes, 1/(p:ℝ)^(1+ε)) := by
      simp only [← tsum_mul_left, mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (prime_power_tsum_le_log_zeta (by linarith)) (by positivity)

noncomputable def choiceSubset {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (p : Nat.Primes) : Finset ι := by
  classical
  exact if hp : p∈c.1 then (c.2 ⟨p,hp⟩).val else ∅

@[simp] theorem choiceSubset_of_mem {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) {p : Nat.Primes} (hp : p∈c.1) :
    choiceSubset c p = (c.2 ⟨p,hp⟩).val := by simp [choiceSubset, hp]

@[simp] theorem choiceSubset_of_not_mem {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) {p : Nat.Primes} (hp : p∉c.1) :
    choiceSubset c p = ∅ := by simp [choiceSubset, hp]

noncomputable def choiceDivisors {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (i : ι) : ℕ := by
  classical
  exact ∏ p∈c.1.filter (fun p => i∈choiceSubset c p), (p:ℕ)

theorem choiceDivisors_squarefree {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (i : ι) :
    Squarefree (choiceDivisors c i) := by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p _ q _ hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes p.property q.property).mpr
      (fun he => hpq (Subtype.ext he)))
  · intro p _
    exact p.property.prime.squarefree

theorem prime_dvd_choiceDivisors {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (p : Nat.Primes) (i : ι) :
    (p:ℕ) ∣ choiceDivisors c i ↔ i∈choiceSubset c p := by
  classical
  rw [choiceDivisors, p.property.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hpq⟩
    have he : p=q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hpq)
    simpa [he] using (Finset.mem_filter.mp hq).2
  · intro hi
    have hp : p∈c.1 := by
      by_contra hn
      simp [choiceSubset_of_not_mem c hn] at hi
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,hi⟩,dvd_refl _⟩

noncomputable def tuplePrimeSupport {ι : Type*} [Fintype ι] (d : ι → ℕ) : Finset Nat.Primes := by
  classical
  exact (Finset.univ.biUnion fun i => (d i).primeFactors).subtype Nat.Prime

theorem mem_tuplePrimeSupport {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, d i≠0) (p : Nat.Primes) : p∈tuplePrimeSupport d ↔ ∃ i, (p:ℕ)∣d i := by
  classical
  refine (Finset.mem_subtype (a := (⟨p.val,p.property⟩ : {n : ℕ // Nat.Prime n}))).trans ?_
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Nat.mem_primeFactors,
    p.property, true_and]
  constructor
  · rintro ⟨i,hi,_⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,hd i⟩

noncomputable def tuplePrimeSubset {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : Nat.Primes) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => (p:ℕ)∣d i

@[simp] theorem mem_tuplePrimeSubset {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : Nat.Primes) (i : ι) : i∈tuplePrimeSubset d p ↔ (p:ℕ)∣d i := by
  classical
  simp [tuplePrimeSubset]

theorem tuplePrimeSubset_nonempty_iff {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (hd : ∀ i, d i≠0) (p : Nat.Primes) :
    (tuplePrimeSubset d p).Nonempty ↔ p∈tuplePrimeSupport d := by
  rw [mem_tuplePrimeSupport hd]
  simp [Finset.Nonempty]

theorem choiceSubset_mem_of_nonempty {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (p : Nat.Primes)
    (h : (choiceSubset c p).Nonempty) : choiceSubset c p∈A p := by
  classical
  by_cases hp : p∈c.1
  · rw [choiceSubset_of_mem c hp]
    exact (c.2 ⟨p,hp⟩).property
  · simp [choiceSubset_of_not_mem c hp] at h

theorem choice_primeSubset {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (p : Nat.Primes) :
    tuplePrimeSubset (choiceDivisors c) p = choiceSubset c p := by
  ext i
  simp [prime_dvd_choiceDivisors]

theorem choice_primeSupport {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) :
    tuplePrimeSupport (choiceDivisors c) = c.1 := by
  classical
  ext p
  rw [← tuplePrimeSubset_nonempty_iff _ (fun i => (choiceDivisors_squarefree c i).ne_zero),
    choice_primeSubset]
  by_cases hp : p∈c.1
  · simp only [hp, iff_true, choiceSubset_of_mem c hp]
    exact hA p _ (c.2 ⟨p,hp⟩).property
  · simp [hp]

theorem eulerChoices_ext {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    {c e : EulerChoices (fun p : Nat.Primes => {S // S∈A p})}
    (h : ∀ p, choiceSubset c p = choiceSubset e p) : c=e := by
  classical
  have hc (p : Nat.Primes) : p∈c.1 ↔ (choiceSubset c p).Nonempty := by
    by_cases hp : p∈c.1
    · simp only [hp, true_iff, choiceSubset_of_mem c hp]
      exact hA p _ (c.2 ⟨p,hp⟩).property
    · simp [hp]
  have he (p : Nat.Primes) : p∈e.1 ↔ (choiceSubset e p).Nonempty := by
    by_cases hp : p∈e.1
    · simp only [hp, true_iff, choiceSubset_of_mem e hp]
      exact hA p _ (e.2 ⟨p,hp⟩).property
    · simp [hp]
  have hce : c.1=e.1 := Finset.ext fun p => by rw [hc,he,h]
  rcases c with ⟨P,c⟩
  rcases e with ⟨Q,e⟩
  dsimp only at hce
  subst Q
  congr 1
  funext p
  apply Subtype.ext
  simpa only [choiceSubset_of_mem ⟨P,c⟩ p.property,
    choiceSubset_of_mem ⟨P,e⟩ p.property] using h p

theorem choiceDivisors_injective {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty) :
    Function.Injective (choiceDivisors (A := A)) := by
  intro c e h
  apply eulerChoices_ext hA
  intro p
  ext i
  rw [← prime_dvd_choiceDivisors, ← prime_dvd_choiceDivisors, h]

def AllowedDivisorTuple {ι : Type*} [Fintype ι] (A : ℕ → Finset (Finset ι)) :=
  {d : ι → ℕ // (∀ i, Squarefree (d i)) ∧
    ∀ p : Nat.Primes, (tuplePrimeSubset d p).Nonempty → tuplePrimeSubset d p∈A p}

noncomputable def tupleChoices {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : AllowedDivisorTuple A) : EulerChoices (fun p : Nat.Primes => {S // S∈A p}) :=
  ⟨tuplePrimeSupport d.val, fun p => ⟨tuplePrimeSubset d.val p,
    d.property.2 p ((tuplePrimeSubset_nonempty_iff d.val
      (fun i => (d.property.1 i).ne_zero) p).mpr p.property)⟩⟩

theorem tupleChoices_subset {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : AllowedDivisorTuple A) (p : Nat.Primes) :
    choiceSubset (tupleChoices d) p = tuplePrimeSubset d.val p := by
  classical
  by_cases hp : p∈tuplePrimeSupport d.val
  · exact choiceSubset_of_mem (tupleChoices d) hp
  · rw [choiceSubset_of_not_mem (tupleChoices d) hp]
    apply Eq.symm
    exact Finset.not_nonempty_iff_eq_empty.mp (fun h => hp
      ((tuplePrimeSubset_nonempty_iff d.val (fun i => (d.property.1 i).ne_zero) p).mp h))

theorem choiceDivisors_tupleChoices {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : AllowedDivisorTuple A) : choiceDivisors (tupleChoices d) = d.val := by
  funext i
  apply (Nat.Squarefree.ext_iff (choiceDivisors_squarefree _ i) (d.property.1 i)).mpr
  intro p hp
  let p' : Nat.Primes := ⟨p,hp⟩
  exact (prime_dvd_choiceDivisors (tupleChoices d) p' i).trans
    ((Iff.of_eq (congrArg (fun S : Finset ι => i∈S) (tupleChoices_subset d p'))).trans
      (mem_tuplePrimeSubset d.val p' i))

noncomputable def choiceTuple {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) : AllowedDivisorTuple A :=
  ⟨choiceDivisors c, choiceDivisors_squarefree c, fun p h => by
    rw [choice_primeSubset] at h ⊢
    exact choiceSubset_mem_of_nonempty c p h⟩

noncomputable def primeChoicesEquivTuple {ι : Type*} [Fintype ι]
    (A : ℕ → Finset (Finset ι)) (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty) :
    EulerChoices (fun p : Nat.Primes => {S // S∈A p}) ≃ AllowedDivisorTuple A where
  toFun := choiceTuple
  invFun := tupleChoices
  left_inv c := by
    apply eulerChoices_ext hA
    intro p
    rw [tupleChoices_subset]
    exact choice_primeSubset c p
  right_inv d := Subtype.ext (choiceDivisors_tupleChoices d)

theorem choice_double_prod {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    {M : Type*} [CommMonoid M]
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (f : Nat.Primes → ι → M) :
    (∏ i, ∏ p∈c.1.filter (fun p => i∈choiceSubset c p), f p i) =
      ∏ p∈c.1, ∏ i∈choiceSubset c p, f p i := by
  classical
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp

theorem moebius_choiceDivisors {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (i : ι) :
    ArithmeticFunction.moebius (choiceDivisors c i) =
      ∏ _p∈c.1.filter (fun p => i∈choiceSubset c p), (-1:ℤ) := by
  classical
  unfold choiceDivisors
  rw [ArithmeticFunction.IsMultiplicative.map_prod (fun p : Nat.Primes => (p:ℕ))
    ArithmeticFunction.isMultiplicative_moebius _ (fun p _ q _ hpq =>
      (Nat.coprime_primes p.property q.property).mpr (fun h => hpq (Subtype.ext h)))]
  apply Finset.prod_congr rfl
  intro p _
  exact ArithmeticFunction.moebius_apply_prime p.property

theorem moebius_choiceDivisors_prod {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) :
    (∏ i, ArithmeticFunction.moebius (choiceDivisors c i)) =
      ∏ p∈c.1, (-1:ℤ)^(choiceSubset c p).card := by
  classical
  simp_rw [moebius_choiceDivisors]
  rw [choice_double_prod c (fun _ _ => (-1:ℤ))]
  simp only [Finset.prod_const]

theorem choiceDivisors_log {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (i : ι) :
    Real.log (choiceDivisors c i) =
      ∑ p∈c.1.filter (fun p => i∈choiceSubset c p), Real.log (p:ℕ) := by
  classical
  rw [choiceDivisors, Nat.cast_prod]
  exact Real.log_prod (fun p _ => by exact_mod_cast p.property.ne_zero)

theorem primeMonomial_as_product {ι : Type*} (p : ℕ) (z : ι → ℂ) (S : Finset ι) :
    primeMonomial p z S = ∏ i∈S, Complex.exp (-(Real.log p : ℂ)*z i) := by
  rw [primeMonomial, Finset.mul_sum, Complex.exp_sum]

theorem choiceMonomial_prod {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (z : ι → ℂ) :
    (∏ p∈c.1, primeMonomial p z (choiceSubset c p)) =
      Complex.exp (-∑ i, (Real.log (choiceDivisors c i) : ℂ)*z i) := by
  classical
  simp_rw [primeMonomial_as_product]
  rw [← choice_double_prod c (fun p i => Complex.exp (-(Real.log (p:ℕ) : ℂ)*z i)),
    ← Finset.sum_neg_distrib, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.exp_sum, choiceDivisors_log, Complex.ofReal_sum]
  congr 1
  simp only [Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]

noncomputable def tuplePrimeDensity {ι : Type*} [Fintype ι] (δ : ℕ) (d : ι → ℕ) : ℂ :=
  ∏ p∈tuplePrimeSupport d, ((p:ℂ)-δ)⁻¹

noncomputable def tupleFourierCoefficient {ι : Type*} [Fintype ι] (δ : ℕ)
    (d : ι → ℕ) (z : ι → ℂ) : ℂ :=
  tuplePrimeDensity δ d * (∏ i, (ArithmeticFunction.moebius (d i):ℂ)) *
    Complex.exp (-∑ i, (Real.log (d i):ℂ)*z i)

theorem choiceTerm_eq_tupleFourierCoefficient {ι : Type*} [Fintype ι]
    {A : ℕ → Finset (Finset ι)} (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (δ : ℕ) (c : EulerChoices (fun p : Nat.Primes => {S // S∈A p})) (z : ι → ℂ) :
    eulerChoiceTerm (primeAllowedWeight δ A z) c =
      tupleFourierCoefficient δ (choiceDivisors c) z := by
  classical
  have hcast : (∏ i, (ArithmeticFunction.moebius (choiceDivisors c i):ℂ)) =
      ∏ p∈c.1, (-1:ℂ)^(choiceSubset c p).card := by
    exact_mod_cast moebius_choiceDivisors_prod c
  rw [tupleFourierCoefficient, tuplePrimeDensity, choice_primeSupport hA c, hcast,
    ← choiceMonomial_prod c z, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  unfold eulerChoiceTerm primeAllowedWeight primeChoiceWeight
  rw [← Finset.prod_coe_sort c.1]
  apply Finset.prod_congr rfl
  intro p _
  rw [← choiceSubset_of_mem c p.property]
  ring

theorem tupleFourier_summable_norm {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    Summable (fun d : AllowedDivisorTuple A => ‖tupleFourierCoefficient δ d.val z‖) := by
  apply (primeChoicesEquivTuple A hA).summable_iff.mp
  change Summable (fun c => ‖tupleFourierCoefficient δ (choiceDivisors c) z‖)
  simp_rw [← choiceTerm_eq_tupleFourierCoefficient hA δ]
  exact eulerChoice_summable_norm _ (primeAllowedWeight_summable_norm hδ A z hε hA hR hz)

theorem tupleFourier_hasProd {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    HasProd (fun p : Nat.Primes => eulerP p δ (A p) z)
      (∑' d : AllowedDivisorTuple A, tupleFourierCoefficient δ d.val z) := by
  rw [← (primeChoicesEquivTuple A hA).tsum_eq
    (fun d => tupleFourierCoefficient δ d.val z)]
  change HasProd _ (∑' c, tupleFourierCoefficient δ (choiceDivisors c) z)
  simp_rw [← choiceTerm_eq_tupleFourierCoefficient hA δ]
  exact primeEulerChoices_hasProd hδ A z hε hA hR hz

theorem tupleFourier_norm_tsum_le {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    (∑' d : AllowedDivisorTuple A, ‖tupleFourierCoefficient δ d.val z‖) ≤
      Real.exp ((2*R)*Real.log (riemannZeta ((1+ε:ℝ):ℂ)).re) := by
  rw [← (primeChoicesEquivTuple A hA).tsum_eq
    (fun d => ‖tupleFourierCoefficient δ d.val z‖)]
  change (∑' c, ‖tupleFourierCoefficient δ (choiceDivisors c) z‖) ≤ _
  simp_rw [← choiceTerm_eq_tupleFourierCoefficient hA δ]
  exact primeEulerChoices_norm_tsum_le hδ A z hε hA hR hz

theorem tupleFourier_eq_H_zeta {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R) (hz : ∀ i, ε≤(z i).re)
    (hB : ∀ S∈B, S.Nonempty) {H : ℂ}
    (hH : HasProd (fun p : Nat.Primes => eulerH p δ (A p) B z) H) :
    (∑' d : AllowedDivisorTuple A, tupleFourierCoefficient δ d.val z) =
      H*eulerZetaProduct B z := by
  exact (tupleFourier_hasProd hδ A z hε hA hR hz).unique
    (eulerP_hasProd δ A B z hB (fun i => hε.trans_le (hz i)) hH)

theorem prime_dvd_finset_lcm {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    {p : ℕ} (hp : Nat.Prime p) : p∣s.lcm d ↔ ∃ i∈s, p∣d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert i s hi ih =>
    rw [Finset.lcm_insert]
    change p∣Nat.lcm (d i) (s.lcm d) ↔ _
    simp only [hp.dvd_lcm, ih, Finset.mem_insert, exists_eq_or_imp]

theorem tuplePrimeSupport_eq_modulus {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, d i≠0) :
    tuplePrimeSupport d = (tupleModulus d).primeFactors.subtype Nat.Prime := by
  ext p
  change p∈tuplePrimeSupport d ↔
    (⟨p.val,p.property⟩ : {n : ℕ // Nat.Prime n})∈(tupleModulus d).primeFactors.subtype Nat.Prime
  rw [mem_tuplePrimeSupport hd p, Finset.mem_subtype, Nat.mem_primeFactors]
  have hq0 : Finset.univ.lcm d ≠ 0 :=
    (tupleModulus_pos (fun i => Nat.pos_of_ne_zero (hd i))).ne'
  simp only [p.property, true_and, tupleModulus, prime_dvd_finset_lcm _ _ p.property,
    Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h,hq0⟩, fun h => h.1⟩

theorem tupleModulus_eq_primeSupport_prod {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, Squarefree (d i)) : tupleModulus d = ∏ p∈tuplePrimeSupport d, (p:ℕ) := by
  rw [tuplePrimeSupport_eq_modulus (fun i => (hd i).ne_zero)]
  change tupleModulus d = Finset.prod ((tupleModulus d).primeFactors.subtype Nat.Prime)
    (fun p : {n : ℕ // Nat.Prime n} => p.val)
  rw [Finset.prod_subtype_of_mem (fun p : ℕ => p)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  exact (Nat.prod_primeFactors_of_squarefree (tupleModulus_squarefree hd)).symm

theorem tupleTotient_eq_primeSupport_prod {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, Squarefree (d i)) :
    (tupleModulus d).totient = ∏ p∈tuplePrimeSupport d, ((p:ℕ)-1) := by
  rw [tuplePrimeSupport_eq_modulus (fun i => (hd i).ne_zero)]
  change (tupleModulus d).totient = Finset.prod ((tupleModulus d).primeFactors.subtype Nat.Prime)
    (fun p : {n : ℕ // Nat.Prime n} => p.val-1)
  rw [Finset.prod_subtype_of_mem (fun p : ℕ => p-1)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  rw [Nat.totient_eq_div_primeFactors_mul,
    Nat.prod_primeFactors_of_squarefree (tupleModulus_squarefree hd),
    Nat.div_self (tupleModulus_pos (fun i => Nat.pos_of_ne_zero (hd i).ne_zero)), one_mul]

theorem tuplePrimeDensity_zero {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, Squarefree (d i)) : tuplePrimeDensity 0 d = (tupleModulus d : ℂ)⁻¹ := by
  simp only [tuplePrimeDensity, Nat.cast_zero, sub_zero, Finset.prod_inv_distrib]
  rw [tupleModulus_eq_primeSupport_prod hd, Nat.cast_prod]

theorem tuplePrimeDensity_one {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, Squarefree (d i)) : tuplePrimeDensity 1 d = ((tupleModulus d).totient : ℂ)⁻¹ := by
  simp only [tuplePrimeDensity, Nat.cast_one, Finset.prod_inv_distrib]
  rw [tupleTotient_eq_primeSupport_prod hd, Nat.cast_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  simp only [Nat.cast_sub p.property.one_le, Nat.cast_one]

open scoped ContDiff

end LargePrimeGaps

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/ContourSums.lean
Apache License 2.0.
-/

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

noncomputable def fourierCoordinateSum (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∑ i, EuclideanSpace.proj i

@[simp] theorem fourierCoordinateSum_apply {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    fourierCoordinateSum ι v = ∑ i, v i := by simp [fourierCoordinateSum]

noncomputable def divisorLogVector {ι : Type*} (L : ℝ) (d : ι → ℕ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => Real.log (d i)/L)

@[simp] theorem divisorLogVector_apply {ι : Type*} (L : ℝ) (d : ι → ℕ) (i : ι) :
    divisorLogVector L d i = Real.log (d i)/L := rfl

noncomputable def fourierContour {ι : Type*} (L : ℝ) (u : EuclideanSpace ℝ ι) (i : ι) : ℂ :=
  (1+Complex.I*(u i : ℂ))/(L:ℂ)

@[simp] theorem fourierContour_re {ι : Type*} (L : ℝ) (u : EuclideanSpace ℝ ι) (i : ι) :
    (fourierContour L u i).re = L⁻¹ := by
  simp [fourierContour, Complex.div_ofReal_re]

theorem tupleFourierCoefficient_norm_eq_of_re {ι : Type*} [Fintype ι] (δ : ℕ) (d : ι → ℕ)
    (z w : ι → ℂ) (h : ∀ i, (z i).re=(w i).re) :
    ‖tupleFourierCoefficient δ d z‖ = ‖tupleFourierCoefficient δ d w‖ := by
  simp only [tupleFourierCoefficient, norm_mul, Complex.norm_exp, Complex.neg_re,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, h]

theorem tupleFourierCoefficient_contour_norm {ι : Type*} [Fintype ι] (δ : ℕ) (d : ι → ℕ)
    (L : ℝ) (u : EuclideanSpace ℝ ι) :
    ‖tupleFourierCoefficient δ d (fourierContour L u)‖ =
      ‖tupleFourierCoefficient δ d (fun _ => (L⁻¹:ℝ))‖ := by
  apply tupleFourierCoefficient_norm_eq_of_re
  intro i
  simp

theorem continuous_tupleFourierCoefficient_contour {ι : Type*} [Fintype ι]
    (δ : ℕ) (d : ι → ℕ) (L : ℝ) :
    Continuous (fun u : EuclideanSpace ℝ ι => tupleFourierCoefficient δ d (fourierContour L u)) := by
  unfold tupleFourierCoefficient fourierContour
  fun_prop

theorem contour_sum_log_eq {ι : Type*} [Fintype ι] (L : ℝ) (d : ι → ℕ)
    (u : EuclideanSpace ℝ ι) :
    (∑ i, (Real.log (d i):ℂ)*fourierContour L u i) =
      (fourierCoordinateSum ι (divisorLogVector L d) : ℂ) +
        Complex.I*(inner ℝ u (divisorLogVector L d) : ℂ) := by
  simp only [fourierCoordinateSum_apply, Complex.ofReal_sum, PiLp.inner_apply,
    Real.inner_apply, divisorLogVector_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fourierContour, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]
  ring

theorem integral_sourceFourier_tupleCoefficient {ι : Type*} [Fintype ι]
    (δ : ℕ) (d : ι → ℕ) (L : ℝ) (F : EuclideanSpace ℝ ι → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) :
    (∫ u : EuclideanSpace ℝ ι, sourceFourier (fourierCoordinateSum ι) F hF hFs u *
      tupleFourierCoefficient δ d (fourierContour L u)) =
    tuplePrimeDensity δ d * (∏ i, (ArithmeticFunction.moebius (d i):ℂ)) *
      F (divisorLogVector L d) := by
  simp only [tupleFourierCoefficient, contour_sum_log_eq, neg_add_rev]
  rw [← sourceFourier_inversion (fourierCoordinateSum ι) F hF hFs (divisorLogVector L d),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [sub_eq_add_neg]
  ring_nf

theorem integrable_sourceFourier_tupleCoefficient {ι : Type*} [Fintype ι]
    (δ : ℕ) (d : ι → ℕ) (L : ℝ) (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    Integrable (fun u => Φ u * tupleFourierCoefficient δ d (fourierContour L u)) := by
  apply Φ.integrable.mul_bdd (continuous_tupleFourierCoefficient_contour δ d L).aestronglyMeasurable
  filter_upwards [] with u
  exact (tupleFourierCoefficient_contour_norm δ d L u).le

noncomputable def analyticDensity {ι : Type*} [Fintype ι] (δ : ℕ)
    (A : ℕ → Finset (Finset ι)) (L : ℝ) (F : EuclideanSpace ℝ ι → ℂ) : ℂ :=
  ∑' d : AllowedDivisorTuple A,
    tuplePrimeDensity δ d.val * (∏ i, (ArithmeticFunction.moebius (d.val i):ℂ)) *
      F (divisorLogVector L d.val)

theorem analyticDensity_eq_integral {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) {L : ℝ} (hL : 0<L)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R)
    (F : EuclideanSpace ℝ ι → ℂ) (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) :
    analyticDensity δ A L F =
      ∫ u : EuclideanSpace ℝ ι, sourceFourier (fourierCoordinateSum ι) F hF hFs u *
        ∑' d : AllowedDivisorTuple A, tupleFourierCoefficient δ d.val (fourierContour L u) := by
  let : Countable (AllowedDivisorTuple A) := by unfold AllowedDivisorTuple; infer_instance
  let Φ := sourceFourier (fourierCoordinateSum ι) F hF hFs
  have hs := tupleFourier_summable_norm hδ A (fun _ => (L⁻¹:ℝ)) (inv_pos.mpr hL)
    hA hR (fun _ => le_rfl)
  have hint (d : AllowedDivisorTuple A) :
      Integrable (fun u => Φ u * tupleFourierCoefficient δ d.val (fourierContour L u)) :=
    integrable_sourceFourier_tupleCoefficient δ d.val L Φ
  have hsum : Summable (fun d : AllowedDivisorTuple A =>
      ∫ u : EuclideanSpace ℝ ι, ‖Φ u*tupleFourierCoefficient δ d.val (fourierContour L u)‖) := by
    simp_rw [norm_mul, tupleFourierCoefficient_contour_norm, integral_mul_const]
    exact hs.mul_left _
  have he := (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq
  simp only [integral_sourceFourier_tupleCoefficient, Φ] at he
  rw [analyticDensity, he]
  apply integral_congr_ae
  filter_upwards [] with u
  exact tsum_mul_left

theorem allowed_residue_iff {ι : Type*} [Fintype ι] (d b : ι → ℕ) :
    (∀ p : Nat.Primes, (tuplePrimeSubset d p).Nonempty →
      tuplePrimeSubset d p∈residueFamily (fun i => (b i:ℤ)) p) ↔ localCompatible d b := by
  constructor
  · intro h p hp _ i j hi hj
    have hm := h ⟨p,hp⟩ ⟨i,by simp [tuplePrimeSubset,hi]⟩
    rw [residueFamily, mem_fiberSubsetFamily_image] at hm
    have he := hm.2 i (by simp [tuplePrimeSubset,hi]) j (by simp [tuplePrimeSubset,hj])
    change b i % p = b j % p
    exact_mod_cast he
  · intro h p hp
    rw [residueFamily, mem_fiberSubsetFamily_image]
    refine ⟨hp,?_⟩
    intro i hi j hj
    have hi' : p.val∣d i := by simpa [tuplePrimeSubset] using hi
    have hj' : p.val∣d j := by simpa [tuplePrimeSubset] using hj
    have hq : p.val∣tupleModulus d := hi'.trans (Finset.dvd_lcm (Finset.mem_univ i))
    have he : b i % p.val=b j % p.val := h p.val p.property hq i j hi' hj'
    exact_mod_cast he

theorem allowed_marked_residue_iff {ι : Type*} [Fintype ι] (d b : ι → ℕ) (a : ℕ) :
    (∀ p : Nat.Primes, (tuplePrimeSubset d p).Nonempty →
      tuplePrimeSubset d p∈markedResidueFamily (fun i => (b i:ℤ)) p a) ↔
      markedLocalCompatible d b a := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · apply (allowed_residue_iff d b).mp
      intro p hp
      have hm := (mem_markedResidueFamily _ _ _ _).mp (h p hp)
      rw [residueFamily,mem_fiberSubsetFamily_image]
      exact ⟨hm.1,hm.2.1⟩
    · intro p hp _ i hi he
      have hm := (mem_markedResidueFamily _ _ _ _).mp
        (h ⟨p,hp⟩ ⟨i,by simp [tuplePrimeSubset,hi]⟩)
      apply hm.2.2 i (by simp [tuplePrimeSubset,hi])
      change b i % p=a % p at he
      exact_mod_cast he
  · rintro ⟨h,hmark⟩ p hp
    rw [mem_markedResidueFamily]
    have hu := (allowed_residue_iff d b).mpr h p hp
    rw [residueFamily,mem_fiberSubsetFamily_image] at hu
    refine ⟨hu.1,hu.2,?_⟩
    intro i hi he
    have hi' : p.val∣d i := by simpa [tuplePrimeSubset] using hi
    apply hmark p.val p.property (hi'.trans (Finset.dvd_lcm (Finset.mem_univ i))) i hi'
    change b i % p.val=a % p.val
    exact_mod_cast he

theorem analyticDensity_eq_unmarked_tsum {n : ℕ} (X : ℕ)
    (F : (Fin n → ℝ) → ℝ) (b : Fin n → ℕ) :
    analyticDensity 0 (residueFamily (fun i => (b i:ℤ))) (Real.log X)
      (fun v => (F v.ofLp:ℂ)) =
      ∑' d : Fin n → ℕ, ((divisorCoefficient X F d * tupleDensity d b : ℝ):ℂ) := by
  let P := fun d : Fin n → ℕ => (∀ i, Squarefree (d i)) ∧
    ∀ p : Nat.Primes, (tuplePrimeSubset d p).Nonempty →
      tuplePrimeSubset d p∈residueFamily (fun i => (b i:ℤ)) p
  change (∑' d : {d // P d}, tuplePrimeDensity 0 d.val *
    (∏ i, (ArithmeticFunction.moebius (d.val i):ℂ)) *
      (F (divisorLogVector (Real.log X) d.val).ofLp:ℂ)) = _
  refine (tsum_subtype {d | P d} (fun d => tuplePrimeDensity 0 d *
    (∏ i, (ArithmeticFunction.moebius (d i):ℂ)) *
      (F (divisorLogVector (Real.log X) d).ofLp:ℂ))).trans ?_
  apply tsum_congr
  intro d
  by_cases hd : P d
  · rw [Set.indicator_of_mem (show d ∈ {d | P d} from hd), tuplePrimeDensity_zero hd.1]
    have hc := (tupleCompatible_iff_localCompatible hd.1).mpr ((allowed_residue_iff d b).mp hd.2)
    simp only [divisorCoefficient,tupleDensity,ite_eq_left hc,Complex.ofReal_mul,
      Complex.ofReal_prod,Complex.ofReal_intCast,Complex.ofReal_inv,Complex.ofReal_natCast]
    change (tupleModulus d : ℂ)⁻¹ * (∏ i, (ArithmeticFunction.moebius (d i):ℂ)) *
      (F (logCoordinates X d):ℂ) = _
    ring
  · rw [Set.indicator_of_notMem (show d ∉ {d | P d} from hd)]
    have hv : divisorCoefficient X F d * tupleDensity d b = 0 := by
      by_contra hv
      have hf := (divisorCoefficient_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).1).1
      have hc : tupleCompatible d b := by
        by_contra hc
        exact (mul_ne_zero_iff.mp hv).2 (by simp [tupleDensity,hc])
      exact hd ⟨hf,(allowed_residue_iff d b).mpr
        ((tupleCompatible_iff_localCompatible hf).mp hc)⟩
    rw [hv,Complex.ofReal_zero]

theorem analyticDensity_eq_marked_tsum {n : ℕ} (X : ℕ)
    (F : (Fin n → ℝ) → ℝ) (b : Fin n → ℕ) (a : ℕ) :
    analyticDensity 1 (fun p => markedResidueFamily (fun i => (b i:ℤ)) p a) (Real.log X)
      (fun v => (F v.ofLp:ℂ)) =
      ∑' d : Fin n → ℕ, ((divisorCoefficient X F d * markedTupleDensity d b a : ℝ):ℂ) := by
  let P := fun d : Fin n → ℕ => (∀ i, Squarefree (d i)) ∧
    ∀ p : Nat.Primes, (tuplePrimeSubset d p).Nonempty →
      tuplePrimeSubset d p∈markedResidueFamily (fun i => (b i:ℤ)) p a
  change (∑' d : {d // P d}, tuplePrimeDensity 1 d.val *
    (∏ i, (ArithmeticFunction.moebius (d.val i):ℂ)) *
      (F (divisorLogVector (Real.log X) d.val).ofLp:ℂ)) = _
  refine (tsum_subtype {d | P d} (fun d => tuplePrimeDensity 1 d *
    (∏ i, (ArithmeticFunction.moebius (d i):ℂ)) *
      (F (divisorLogVector (Real.log X) d).ofLp:ℂ))).trans ?_
  apply tsum_congr
  intro d
  by_cases hd : P d
  · rw [Set.indicator_of_mem (show d ∈ {d | P d} from hd), tuplePrimeDensity_one hd.1]
    have hc := (markedTupleCompatible_iff_local hd.1).mpr ((allowed_marked_residue_iff d b a).mp hd.2)
    simp only [divisorCoefficient,markedTupleDensity,ite_eq_left hc,Complex.ofReal_mul,
      Complex.ofReal_prod,Complex.ofReal_intCast,Complex.ofReal_inv,Complex.ofReal_natCast]
    change ((tupleModulus d).totient : ℂ)⁻¹ * (∏ i, (ArithmeticFunction.moebius (d i):ℂ)) *
      (F (logCoordinates X d):ℂ) = _
    ring
  · rw [Set.indicator_of_notMem (show d ∉ {d | P d} from hd)]
    have hv : divisorCoefficient X F d * markedTupleDensity d b a = 0 := by
      by_contra hv
      have hf := (divisorCoefficient_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).1).1
      have hc : markedTupleCompatible d b a := by
        by_contra hc
        exact (mul_ne_zero_iff.mp hv).2 (by simp [markedTupleDensity,hc])
      exact hd ⟨hf,(allowed_marked_residue_iff d b a).mpr
        ((markedTupleCompatible_iff_local hf).mp hc)⟩
    rw [hv,Complex.ofReal_zero]

theorem divisorCoefficient_support {n X : ℕ} (hX : 2≤X)
    {F : (Fin n → ℝ) → ℝ} {rho : ℝ} (hbudget : HasBudget F rho)
    {d : Fin n → ℕ} (hd : divisorCoefficient X F d≠0) :
    d ∈ positiveProductTuples n ⌊Real.exp (rho * Real.log (X : ℝ))⌋₊ := by
  obtain ⟨hsq,hF⟩ := divisorCoefficient_ne_zero_iff.mp hd
  have hp : ∀ i, 0<d i := fun i => Nat.pos_of_ne_zero (hsq i).ne_zero
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro i
    exact Finset.mem_Icc.mpr ⟨hp i,divisor_coordinate_bound hX hbudget hp hF i⟩
  · exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr (divisor_product_bound hX hbudget hp hF)

theorem analyticDensity_eq_unmarkedDensitySum {n X : ℕ} (hX : 2≤X)
    {F : (Fin n → ℝ) → ℝ} {rho : ℝ} (hbudget : HasBudget F rho) (b : Fin n → ℕ) :
    analyticDensity 0 (residueFamily (fun i => (b i:ℤ))) (Real.log X)
      (fun v => (F v.ofLp:ℂ)) = (unmarkedDensitySum X F rho b : ℂ) := by
  rw [analyticDensity_eq_unmarked_tsum,unmarkedDensitySum,Complex.ofReal_sum]
  apply tsum_eq_sum
  intro d hd
  have hc : divisorCoefficient X F d=0 := by
    by_contra hc
    exact hd (divisorCoefficient_support hX hbudget hc)
  simp only [hc,zero_mul,Complex.ofReal_zero]

theorem analyticDensity_eq_markedDensitySum {n X : ℕ} (hX : 2≤X)
    {F : (Fin n → ℝ) → ℝ} {rho : ℝ} (hbudget : HasBudget F rho) (b : Fin n → ℕ) (a : ℕ) :
    analyticDensity 1 (fun p => markedResidueFamily (fun i => (b i:ℤ)) p a) (Real.log X)
      (fun v => (F v.ofLp:ℂ)) = (markedDensitySum X F rho b a : ℂ) := by
  rw [analyticDensity_eq_marked_tsum,markedDensitySum,Complex.ofReal_sum]
  apply tsum_eq_sum
  intro d hd
  have hc : divisorCoefficient X F d=0 := by
    by_contra hc
    exact hd (Finset.mem_filter.mpr ⟨divisorCoefficient_support hX hbudget hc,
      (divisorCoefficient_ne_zero_iff.mp hc).1⟩)
  simp only [hc,zero_mul,Complex.ofReal_zero]

theorem schwartz_integral_tail_bound {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (K : EuclideanSpace ℝ ι → ℂ)
    {R B : ℝ} (hR : 0<R) (hB : 0≤B) (hKm : AEStronglyMeasurable K volume)
    (hK : ∀ u, ‖K u‖≤B) (k : ℕ) :
    ‖∫ u in {u | R<‖u‖}, Φ u*K u‖ ≤
      (B/R^k) * ∫ u, ‖u‖^k*‖Φ u‖ := by
  let S : Set (EuclideanSpace ℝ ι) := {u | R<‖u‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hp : Integrable (fun u => Φ u*K u) :=
    Φ.integrable.mul_bdd hKm (Filter.Eventually.of_forall hK)
  have ht : Integrable (fun u : EuclideanSpace ℝ ι => ‖u‖^k*‖Φ u‖) :=
    SchwartzMap.integrable_pow_mul volume Φ k
  have hm : ∀ᵐ u ∂volume.restrict S,
      ‖Φ u*K u‖ ≤ (B/R^k)*(‖u‖^k*‖Φ u‖) := by
    filter_upwards [ae_restrict_mem hS] with u hu
    have hpow : R^k≤‖u‖^k := pow_le_pow_left₀ hR.le hu.le k
    rw [norm_mul]
    have hpower : 1≤‖u‖^k/R^k := (one_le_div (pow_pos hR k)).mpr hpow
    calc
      ‖Φ u‖*‖K u‖ ≤ ‖Φ u‖*B := mul_le_mul_of_nonneg_left (hK u) (norm_nonneg _)
      _ ≤ (‖Φ u‖*B)*(‖u‖^k/R^k) := le_mul_of_one_le_right (by positivity) hpower
      _ = (B/R^k)*(‖u‖^k*‖Φ u‖) := by ring
  calc
    _ ≤ ∫ u in S, ‖Φ u*K u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in S, (B/R^k)*(‖u‖^k*‖Φ u‖) :=
      integral_mono_ae hp.integrableOn.norm ((ht.const_mul _).integrableOn) hm
    _ ≤ ∫ u, (B/R^k)*(‖u‖^k*‖Φ u‖) :=
      setIntegral_le_integral (ht.const_mul _) (by filter_upwards [] with u; positivity)
    _ = _ := integral_const_mul _ _

theorem continuous_tupleFourier_tsum {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) {L : ℝ} (hL : 0<L)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R) :
    Continuous (fun u : EuclideanSpace ℝ ι =>
      ∑' d : AllowedDivisorTuple A, tupleFourierCoefficient δ d.val (fourierContour L u)) := by
  refine continuous_tsum (fun d => continuous_tupleFourierCoefficient_contour δ d.val L)
    (tupleFourier_summable_norm hδ A (fun _ => (L⁻¹:ℝ)) (inv_pos.mpr hL) hA hR
      (fun _ => by simp)) ?_
  intro d u
  exact (tupleFourierCoefficient_contour_norm δ d.val L u).le

theorem tupleFourier_tsum_norm_bound {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) {L : ℝ} (hL : 0<L)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R) (u : EuclideanSpace ℝ ι) :
    ‖∑' d : AllowedDivisorTuple A, tupleFourierCoefficient δ d.val (fourierContour L u)‖ ≤
    Real.exp ((2*R)*Real.log (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re) := by
  exact (norm_tsum_le_tsum_norm (tupleFourier_summable_norm hδ A _ (inv_pos.mpr hL)
    hA hR (by intro i; simp))).trans
    (tupleFourier_norm_tsum_le hδ A _ (inv_pos.mpr hL) hA hR (by intro i; simp))

theorem tupleFourier_schwartz_tail {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) {L U : ℝ} (hL : 0<L) (hU : 0<U)
    (hA : ∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : Nat.Primes, (A p).card≤R)
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (k : ℕ) :
    ‖∫ u in {u | U<‖u‖}, Φ u *
      (∑' d : AllowedDivisorTuple A, tupleFourierCoefficient δ d.val (fourierContour L u))‖ ≤
      (Real.exp ((2*R)*Real.log (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re)/U^k) *
        ∫ u, ‖u‖^k*‖Φ u‖ := by
  apply schwartz_integral_tail_bound Φ _ hU (Real.exp_pos _).le
    (continuous_tupleFourier_tsum hδ A hL hA hR).aestronglyMeasurable
    (tupleFourier_tsum_norm_bound hδ A hL hA hR)

theorem zeta_contour_majorant_polynomial :
    ∃ L₀>0, ∀ L : ℝ, L₀≤L → ∀ R : ℕ,
      Real.exp ((2*R)*Real.log (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re) ≤ ((3/2)*L)^(2*R) := by
  obtain ⟨c,hc,ε,hε,hpole⟩ := zeta_pole_two_sided
  refine ⟨1+ε⁻¹,by positivity,fun L hL R => ?_⟩
  have hL0 : 0<L := lt_of_lt_of_le (by positivity) hL
  have heL : L⁻¹<ε := (inv_lt_comm₀ hL0 hε).mpr (by linarith)
  have hnorm : ‖(L⁻¹:ℂ)‖=L⁻¹ := by
    rw [show (L⁻¹:ℂ)=((L⁻¹:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL0)]
  have hb := (hpole (L⁻¹:ℂ) (inv_ne_zero (by exact_mod_cast hL0.ne')) (by rw [hnorm]; exact heL)).2.2
  rw [norm_mul,hnorm] at hb
  have hz : (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re ≤ (3/2)*L := by
    have hcast : ((1+L⁻¹:ℝ):ℂ)=1+(L⁻¹:ℂ) := by simp
    rw [hcast]
    apply (Complex.re_le_norm _).trans
    calc
      _ = L * (L⁻¹ * ‖riemannZeta (1+(L⁻¹:ℂ))‖) := by field_simp
      _ ≤ L*(3/2) := mul_le_mul_of_nonneg_left hb hL0.le
      _ = _ := by ring
  have hzpos : 0<(riemannZeta ((1+L⁻¹:ℝ):ℂ)).re :=
    riemannZeta_re_pos_of_one_lt (by linarith [inv_pos.mpr hL0])
  calc
    _ = (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re^(2*R) := by
      rw [show (2:ℝ)*R=((2*R:ℕ):ℝ) by norm_cast,Real.exp_nat_mul,Real.exp_log hzpos]
    _ ≤ _ := pow_le_pow_left₀ hzpos.le hz _

theorem tupleFourier_sqrt_tail_power_saving {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (R N : ℕ) :
    ∃ L₀>0, ∀ L : ℝ, L₀≤L → ∀ δ : ℕ, δ≤1 →
      ∀ A : ℕ → Finset (Finset ι),
      (∀ p : Nat.Primes, ∀ S∈A p, S.Nonempty) →
      (∀ p : Nat.Primes, (A p).card≤R) →
      ‖∫ u in {u | Real.sqrt L<‖u‖}, Φ u *
        (∑' d : AllowedDivisorTuple A, tupleFourierCoefficient δ d.val (fourierContour L u))‖ ≤
        ((3/2:ℝ)^(2*R) * ∫ u, ‖u‖^(2*(2*R+N))*‖Φ u‖) / L^N := by
  obtain ⟨L₀,hL₀,hz⟩ := zeta_contour_majorant_polynomial
  refine ⟨L₀,hL₀,fun L hL δ hδ A hA hR => ?_⟩
  have hL0 : 0<L := hL₀.trans_le hL
  have hI : 0≤∫ u, ‖u‖^(2*(2*R+N))*‖Φ u‖ :=
    integral_nonneg (fun _ => by positivity)
  have hs : (Real.sqrt L)^(2*(2*R+N))=L^(2*R+N) := by
    rw [pow_mul,Real.sq_sqrt hL0.le]
  calc
    _ ≤ (Real.exp ((2*R)*Real.log (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re)/
        (Real.sqrt L)^(2*(2*R+N))) * ∫ u, ‖u‖^(2*(2*R+N))*‖Φ u‖ :=
      tupleFourier_schwartz_tail hδ A hL0 (Real.sqrt_pos.mpr hL0) hA hR Φ _
    _ ≤ (((3/2)*L)^(2*R)/(Real.sqrt L)^(2*(2*R+N))) *
        ∫ u, ‖u‖^(2*(2*R+N))*‖Φ u‖ := by
      gcongr
      exact hz L hL R
    _ = _ := by
      rw [hs,mul_pow,pow_add]
      field_simp

theorem nonemptySubsets_singleton {ι : Type*} (i : ι) :
    nonemptySubsets {i} = {{i}} := by
  classical
  ext S
  simp [nonemptySubsets,Finset.subset_singleton_iff]
  aesop

theorem nonemptySubsets_pair {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i≠j) :
    nonemptySubsets {i,j} = {{i},{j},{i,j}} := by
  classical
  ext S
  simp only [nonemptySubsets, Finset.mem_erase, Finset.mem_powerset,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hne,he⟩
    have h : S=∅ ∨ S={i} ∨ S={j} ∨ S={i,j} := by
      have hp := Finset.mem_powerset.mpr he
      simp [Finset.powerset_insert] at hp
      aesop
    exact h.resolve_left (hne)
  · rintro (rfl|rfl|rfl) <;> simp

theorem fiberKernel_singleton {ι : Type*} (i : ι) (w : ι → ℂ) :
    fiberKernel {i} w = w i := by
  simp [fiberKernel,nonemptySubsets_singleton]

theorem fiberKernel_pair {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i≠j) (w : ι → ℂ) :
    fiberKernel {i,j} w = w i*w j/(w i+w j) := by
  rw [fiberKernel,nonemptySubsets_pair hij]
  have h1 : ({j} : Finset ι)≠{i,j} := by simp [Finset.ext_iff,hij]
  have h2 : ({i} : Finset ι)≠{j} := by simp [hij]
  have h3 : ({i} : Finset ι)≠{i,j} := by simp [Finset.ext_iff,hij.symm]
  simp [h1,h2,h3,hij,div_eq_mul_inv]
  ring

theorem integral_exp_neg_complex_Ioi {w : ℂ} (hw : 0<w.re) :
    (∫ y : ℝ in Ioi 0, Complex.exp (-w*(y:ℂ))) = w⁻¹ := by
  simpa using integral_exp_mul_complex_Ioi (a := -w) (by simpa using hw) 0

theorem fiberKernel_pair_laplace {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i≠j)
    (u : ι → ℝ) :
    fiberKernel {i,j} (fun i => frequencyW (u i)) =
    frequencyW (u i)*frequencyW (u j) *
      ∫ y : ℝ in Ioi 0, Complex.exp (-(frequencyW (u i)+frequencyW (u j))*(y:ℂ)) := by
  rw [fiberKernel_pair hij,integral_exp_neg_complex_Ioi (by simp [frequencyW])]
  rfl

@[simp] theorem primeReciprocalPrefix_eq (y : ℕ) :
    primeReciprocalPrefix y = ∑ p∈Nat.primesLE y, (1:ℝ)/p := by
  simp only [primeReciprocalPrefix,primePrefix,one_div]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (p:ℝ)⁻¹) (fun p hp => (Nat.mem_primesLE.mp hp).2)

theorem genericEulerConstant_mono : Monotone genericEulerConstant := by
  intro m n hmn
  unfold genericEulerConstant
  gcongr
  norm_num

theorem primeReciprocalPrefix_nonneg (y : ℕ) : 0≤primeReciprocalPrefix y := by
  unfold primeReciprocalPrefix
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem exp_sub_one_le_two_mul {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    Real.exp x-1≤2*x := by
  have h := Real.norm_exp_sub_one_sub_id_le (x:=x) (by simpa only [Real.norm_eq_abs,abs_of_nonneg hx] using hx1)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx] at h
  have hh := (abs_le.mp h).2
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]

noncomputable def uniformEulerError (R : ℕ) (s : ℝ) (y : ℕ) : ℝ :=
  Real.exp (4*R*primeReciprocalPrefix y)*
    (Real.exp (2*R)*6*R*Real.log y*(y:ℝ)^(-s)*primeReciprocalPrefix y+
      2*(Real.exp (genericEulerConstant R/(y:ℝ))-1))

theorem eulerGlobal_uniform_error {ι : Type*} [Fintype ι] {δ : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι))
    (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) {y R : ℕ} (hy : 2≤y)
    (hA : ∀ p : Nat.Primes, (A p).card≤R) (hB : B.card≤R)
    (hgen : ∀ p : Nat.Primes, y<(p:ℕ) → A p=B) {s : ℝ}
    (hzsmall : ∑ i, ‖z i‖ ≤ (y:ℝ)^(-s)) :
    ‖eulerGlobal δ A B z-eulerGlobal δ A B (fun _ => 0)‖ ≤ uniformEulerError R s y := by
  apply (eulerGlobal_comparison hδ A B z hz hy hA hB hgen).trans
  unfold uniformEulerError
  have hlog : 0≤Real.log (y:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤y))
  have hr := primeReciprocalPrefix_nonneg y
  have hK := genericEulerConstant_mono hB
  gcongr

end LargePrimeGaps

end OAI

end
