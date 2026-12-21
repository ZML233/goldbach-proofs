import Conjectures.Cuts.Refute400895c1c96b4519222533ca.QuadPurge
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGrowthBridge

/- The additive indecomposability of the primes, §3 (OpenAI).
   Assemble the public OAI.Ostmann common-centre and kernel-counting
   estimates with the one-sum-per-prime exclusion for root populations. -/

namespace E432
open Filter OAI.Ostmann
open scoped ComplexConjugate FourierTransform SchwartzMap Asymptotics

def QuadNoPop : Prop := ∀ a : ℝ, 0 < a →
    ∃ η L₀ : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧ 0 < L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ (S T : Finset ℤ) (f g : ℤ → ℤ)
        (r s : ℤ → ℕ) (m : ℕ) (h : ℤ),
        0 < m → (m : ℝ) ≤ Real.exp (η * L) → h.natAbs.Coprime m →
        ((S.image f).card : ℝ) ≤ Real.exp (3 * (η / 100) * L) →
        ((T.image g).card : ℝ) ≤ Real.exp (3 * (η / 100) * L) →
        (∀ x ∈ S, f x ≠ 0 ∧ Squarefree (f x).natAbs ∧
          f x * (r x : ℤ) ^ 2 = (m : ℤ) * x - h) →
        (∀ y ∈ T, g y ≠ 0 ∧ Squarefree (g y).natAbs ∧
          g y * (s y : ℤ) ^ 2 = (m : ℤ) * y - h) →
        (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        (∀ x ∈ T, ∀ y ∈ T, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        QuadSeparated S T →
        a * Real.exp (L / 2) / L ^ 6 ≤ S.card →
        a * Real.exp (L / 2) / L ^ 6 ≤ T.card → False

lemma quad_center_impossible (hroot : QuadNoPop) (sieve : PublishedQuadraticLargeSieve)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ η L₀ : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧ 0 < L₀ ∧
      ∀ᶠ T : ℝ in atTop, ∀ (L J : ℝ) (P : Finset ℕ) (k Z M m : ℕ)
        (h : ℤ) (ε δ : ℕ → ℝ) (t : ℕ → ℤ) (S U : Finset ℤ),
        T ^ (3 / 2 : ℝ) ≤ L → L ≤ 2 * T ^ 2 → L₀ ≤ L →
        2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
        0 < J → Real.exp T ≤ Cpop * T * J →
        J * Real.exp (-T / (k - 1 : ℕ)) ≤ P.card →
        Real.exp (3 * T / 5) ≤ P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
        1 ≤ Z → 1 ≤ M → M ≤ Z ^ k → ((Z : ℝ) ^ k) ≤ Real.exp (2 * L) →
        ∀ hP : ∀ p ∈ P, p.Prime,
        (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
        (∀ p ∈ P, ε p = 1 ∨ ε p = -1) → (∀ p ∈ P, δ p = 1 ∨ δ p = -1) →
        (∀ p ∈ P, T ≤ Real.log (p : ℝ)) → (∀ p ∈ P, m < p) →
        (∀ (p : ℕ) (hp : p ∈ P), let _ : Fact p.Prime := ⟨hP p hp⟩
          (t p : ZMod p) = (h : ZMod p) / (m : ZMod p)) →
        0 < m → (m : ℝ) ≤ Real.exp (η * L) → h.natAbs.Coprime m →
        (∀ x ∈ S, |(m : ℤ) * x - h| ≤ M) → (∀ x ∈ U, |(m : ℤ) * x - h| ≤ M) →
        (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ x ∈ S, orientedQuadraticValue ε t x p) →
        (∀ p ∈ P, (U.card : ℝ) * c ≤ ∑ x ∈ U, orientedQuadraticValue δ t x p) →
        (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        (∀ x ∈ U, ∀ y ∈ U, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        QuadSeparated S U →
        a * Real.exp (L / 2) / L ^ 6 ≤ S.card →
        a * Real.exp (L / 2) / L ^ 6 ≤ U.card → False := by
  obtain ⟨η, L₀, hη, hη', h₀, hforbid⟩ := hroot (a * c / 2) (by positivity)
  refine ⟨η, L₀, hη, hη', h₀, ?_⟩
  filter_upwards [eventual_affine_kernel_count sieve Cpop hCpop (η / 100) (c / 2)
    (by positivity) (by positivity), eventual_center_divisor_budget c hc] with T hb hd
  intro L J P k Z M m h ε δ t S U hTL hLT hL hk hk' hJ hJ' hJP hPbig hZ hZ₀ hM₀ hM
    hZk hP hodd hpZ hε hδ hlog hmp ht hm hm' hcop hS hU hε' hδ' hdS hdU hsep hSc hUc
  have hcp : 0 < P.card := by exact_mod_cast (Real.exp_pos _).trans_le hPbig
  have hbudget : 4 * L ≤ c / 2 / 2 * P.card * T := by
    rw [show c / 2 / 2 = c / 4 by ring]
    exact hd L P.card hLT hPbig
  obtain ⟨S', hss, hs', hs⟩ :=
    commonCenter_biased_population P hP S ε t m h c hc.le hm hcp hε hmp ht hε'
  obtain ⟨U', huu, hu', hu⟩ :=
    commonCenter_biased_population P hP U δ t m h c hc.le hm hcp hδ hmp ht hδ'
  obtain ⟨f, r, hf, hf'⟩ := hb L J P k Z M m h (commonCenterOrientation ε m) S'
    hTL hk hk' hJ hJ' hJP hPbig hZ hZ₀ hM₀ hM hZk hP hodd hpZ
    (fun p hp => commonCenterOrientation_norm ε m p (hε p hp)) hlog hbudget
    (fun x hx => hS x (hss hx)) hs
  obtain ⟨g, s, hg, hg'⟩ := hb L J P k Z M m h (commonCenterOrientation δ m) U'
    hTL hk hk' hJ hJ' hJP hPbig hZ hZ₀ hM₀ hM hZk hP hodd hpZ
    (fun p hp => commonCenterOrientation_norm δ m p (hδ p hp)) hlog hbudget
    (fun x hx => hU x (huu hx)) hu
  refine hforbid L hL S' U' f g r s m h hm hm' hcop hf hg ?_ ?_
    (fun x hx y hy => hdS x (hss hx) y (hss hy))
    (fun x hx y hy => hdU x (huu hx) y (huu hy)) (hsep.mono hss huu) ?_ ?_
  · intro x hx
    obtain ⟨h₁, _, h₂, h₃, _⟩ := hf' x hx
    exact ⟨h₁, h₂, h₃⟩
  · intro x hx
    obtain ⟨h₁, _, h₂, h₃, _⟩ := hg' x hx
    exact ⟨h₁, h₂, h₃⟩
  · refine le_trans ?_ hs'
    rw [show a * c / 2 * Real.exp (L / 2) / L ^ 6 =
      a * Real.exp (L / 2) / L ^ 6 * c / 2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSc hc.le) (by norm_num)
  · refine le_trans ?_ hu'
    rw [show a * c / 2 * Real.exp (L / 2) / L ^ 6 =
      a * Real.exp (L / 2) / L ^ 6 * c / 2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hUc hc.le) (by norm_num)

lemma quad_sqrt_scale (L : ℝ) : Real.sqrt (Real.exp L) = Real.exp (L / 2) := by
  have he : Real.exp L = Real.exp (L / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, Real.sqrt_sq (Real.exp_pos _).le]

lemma quad_size_to_center (a L T : ℝ) (S : Finset ℤ) (ha : 0 < a) (hT : 1 ≤ T)
    (hL : T ^ (3 / 2 : ℝ) ≤ L)
    (hs : a * Real.sqrt (Real.exp L) / T ^ 6 ≤ S.card) :
    a * Real.exp (L / 2) / L ^ 6 ≤ S.card := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hTL : T ≤ L := by
    refine le_trans ?_ hL
    simpa using Real.rpow_le_rpow_of_exponent_le hT
      (by norm_num : (1 : ℝ) ≤ 3 / 2)
  rw [quad_sqrt_scale] at hs
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hT0.le hTL 6)).trans hs

lemma quad_span (S : Finset ℤ) (b L : ℝ)
    (hs : ∀ x ∈ S, b ≤ (x : ℝ) ∧ (x : ℝ) ≤ b + Real.exp L) :
    ∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L := by
  intro x hx y hy
  obtain ⟨h₁, h₂⟩ := hs x hx
  obtain ⟨h₃, h₄⟩ := hs y hy
  rw [Int.cast_sub, abs_le]
  constructor <;> linarith

lemma quad_original_impossible (hroot : QuadNoPop) (hBonami : PublishedBonamiBound)
    (sieve : PublishedQuadraticLargeSieve)
    (cψ a c C B : ℝ) (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c)
    (hC : 500 ≤ C) (hB : 3 ≤ B) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, B ^ 2 < |x| → 𝓕 ψ x = 0) (hCψ : (𝓕 ψ 0).re ≤ C) :
    ∃ η L₀ : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧ 0 < L₀ ∧
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime),
      ∀ _hP : ∀ p ∈ P, p.Prime, (∀ p ∈ P, Odd p) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (L X : ℝ),
      X = Real.exp L → T ^ (3 / 2 : ℝ) ≤ L → L ≤ 2 * T ^ 2 → L₀ ≤ L →
      1 ≤ X → B ^ 2 < X / Q.toList.prod →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 6 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k l N Z : ℕ, 10 ≤ k → Even k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) →
      2 ≤ Q.toList.prod →
      Real.exp T ≤ C * T * P.card → (P.card : ℝ) ≤ Real.exp (T + 1) →
      X ≤ Real.exp (((k - 10 : ℕ) : ℝ) * T) →
      (∀ M ∈ primeSubsetProducts P k, Q.toList.prod.Coprime M) →
      (∀ p ∈ P, p ≤ Z) → (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → (Z : ℝ) ≤ Real.exp (T + 1) → (Z : ℝ) ^ k ≤ Real.exp (2 * L) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      1 ≤ N → (N : ℝ) ≤ Real.exp (14 * T) →
      (∀ M ∈ primeSubsetProducts P k,
        B ^ 2 * ((M : ℝ) / X) * Q.toList.prod ≤ N ∧
        Real.exp (10 * T) ≤ (M : ℝ) / X ∧ (M : ℝ) / X ≤ Real.exp (14 * T)) →
      ∀ (U : Finset ℤ), (∀ n ∈ U, -X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 0) →
      a * Real.sqrt X / T ^ 6 ≤ (U.card : ℝ) →
      ∀ δ : ℕ → ℝ, (∀ p ∈ P, δ p = 1 ∨ δ p = -1) →
      (∀ p ∈ P, (U.card : ℝ) * c ≤ ∑ n ∈ U, orientedQuadraticValue δ t n p) →
      QuadSeparated S U → False := by
  obtain ⟨η, L₀, hη, hη', h₀, hcount⟩ :=
    quad_center_impossible hroot sieve C hC a c ha hc
  refine ⟨η, L₀, hη, hη', h₀, ?_⟩
  filter_upwards [hcount, eventual_commonCenter_denominator η hη,
    eventual_original_tail_commonCenter hBonami cψ a c C B hcψ ha hc hC hB ψ hreal
      hψ0 hψ1 hsupp hCψ, eventually_ge_atTop 3] with T hcnt hden hfull hT
  intro Q P hQ hP hodd D L X hXL hTL hLT hL hX hBq S hS hs hD hmem ε t hε hSε
    k l N Z hk hke hkP hkl hku hQl hQm hQu hq hQprod hQp hcp hpu hXu hcop hpZ hpL hZ
    hZu hZk hl hll hlu hN hNu hfreq U hU hu δ hδ hUδ hsep
  obtain ⟨b, _, n, hn, h, m, hm, hm', hcop', hh, hr, hr', ht⟩ :=
    hfull Q P hQ hP hodd D X hX hBq S hS hs hD hmem ε t hε hSε k l N Z hk hke hkP
      hkl hku hQl hQm hQu hq hQprod hQp hcp hpu hXu hcop hpZ hpL hZ hZu hl hll hlu hN hNu hfreq
  let R := matchingPrimes P b t n
  have hsub : R ⊆ P := fun _ hp => (Finset.mem_filter.mp hp).1
  have hpos : 0 < R.card := by exact_mod_cast (Real.exp_pos _).trans_le hr
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  have hJ : 0 < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p, hsub hp⟩
  have hEZ := (hpL p (hsub hp)).trans (Nat.cast_le.mpr (hpZ p (hsub hp)))
  have hT₁ : 1 ≤ T := le_trans (by norm_num) hT
  have hmax := (commonCenter_original_cutoffs T X k hT₁ hX hXu).2.1
  have hmh := (Nat.cast_le.mpr hm').trans (hden L hTL)
  have hh' : |h| ≤ (⌈X * Real.exp (13 * T / 100)⌉₊ : ℤ) := by
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    exact hh.trans (abs_le.mpr ⟨hn₁, Int.le_of_lt_add_one hn₂⟩)
  have hbound := fun x hx => commonCenter_endpoint_power_bound T X k Z m h x hT hX
    hk hXu hm' hh' hx hEZ
  have h₁ : 1 ≤ Z ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (Nat.ne_of_gt hZ))
  refine hcnt L P.card R k Z (Z ^ k) m h ε δ t S U hTL hLT hL (le_trans (by decide) hk)
    hku hJ hcp hr' hr hZu hZ h₁ le_rfl hZk (fun q hq' => hP q (hsub hq'))
    (fun q hq' => hodd q (hsub hq')) (fun q hq' => hpZ q (hsub hq'))
    (fun q hq' => hε q (hsub hq')) (fun q hq' => hδ q (hsub hq')) ?_ ?_ ht hm hmh hcop'
    ?_ ?_ (fun q hq' => hSε q (hsub hq')) (fun q hq' => hUδ q (hsub hq')) ?_ ?_ hsep ?_ ?_
  · intro q hq'
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (hpL q (hsub hq')))).mpr
      (hpL q (hsub hq'))
  · intro q hq'
    exact hm'.trans_lt (commonCenter_denominator_lt_primes T _ q hT hmax (hpL q (hsub hq')))
  · intro x hx
    apply hbound
    rw [abs_of_nonneg (hS x hx).1]
    exact (hS x hx).2
  · intro x hx
    apply hbound
    rw [abs_of_nonpos (hU x hx).2]
    exact neg_le.mp (hU x hx).1
  · apply quad_span S 0 L
    simpa only [zero_add, hXL] using hS
  · apply quad_span U (-Real.exp L) L
    simpa only [neg_add_cancel, hXL] using hU
  · apply quad_size_to_center a L T S ha hT₁ hTL
    rwa [← hXL]
  · apply quad_size_to_center a L T U ha hT₁ hTL
    rwa [← hXL]

lemma quad_dyadic_impossible (hroot : QuadNoPop) (hBonami : PublishedBonamiBound)
    (sieve : PublishedQuadraticLargeSieve)
    (cψ a c C B : ℝ) (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c)
    (hC : 500 ≤ C) (hB : 3 ≤ B) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, B ^ 2 < |x| → 𝓕 ψ x = 0) (hCψ : (𝓕 ψ 0).re ≤ C) :
    ∃ L₀ : ℝ, ∀ᶠ V : ℝ in atTop, ∀ L : ℝ, L₀ ≤ L →
      V ^ (8 / 5 : ℝ) / 2 ≤ L → L ≤ (9 / 5 : ℝ) * V ^ (8 / 5 : ℝ) →
      ∀ (z : ℕ) (Q P : Finset ℕ), 2 ≤ z → Real.log (z : ℝ) = V →
      (∀ p ∈ Q, p.Prime ∧ 1000000 ≤ p) →
      (∀ p ∈ P, p.Prime ∧ Odd p) →
      (∀ p ∈ P, z ≤ p ∧ p < 2 * z) → (z : ℝ) ≤ C * V * P.card →
      V ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ V ^ (9999999 / 10000000 : ℝ) →
      2 ≤ Q.toList.prod → (Q.toList.prod : ℝ) ≤ Real.exp (V / 50) →
      (∀ p ∈ Q, ∀ q ∈ P, p < q) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (S U : Finset ℤ),
      (∀ x ∈ S, 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ Real.exp L) →
      (∀ y ∈ U, -Real.exp L ≤ (y : ℝ) ∧ (y : ℝ) ≤ 0) →
      a * Real.exp (L / 2) / L ^ 3 ≤ (S.card : ℝ) →
      a * Real.exp (L / 2) / L ^ 3 ≤ (U.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε δ : ℕ → ℝ) (t : ℕ → ℤ),
      (∀ p ∈ P, ε p = 1 ∨ ε p = -1) → (∀ p ∈ P, δ p = 1 ∨ δ p = -1) →
      (∀ p ∈ P, S.card * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      (∀ p ∈ P, U.card * c ≤ ∑ n ∈ U, orientedQuadraticValue δ t n p) →
      QuadSeparated S U → False := by
  obtain ⟨_, L₀, _, _, _, hall⟩ :=
    quad_original_impossible hroot hBonami sieve cψ (a / 8) c C B hcψ (by positivity)
      hc hC hB ψ hreal hψ0 hψ1 hsupp hCψ
  refine ⟨L₀, ?_⟩
  have hC₀ : 0 < C := lt_of_lt_of_le (by norm_num) hC
  filter_upwards [hall, eventual_original_local_scales, eventual_originalMomentOrder_population C hC₀,
    eventually_ge_atTop 2, eventually_ge_atTop (25 * B ^ 2 / 12)] with V horig hscale hpop hV hBV
  intro L hL hlo hhi z Q P hz hlog hQ hP hblock hcp hQl hQm hQu hQp hQprod hsep
    D S U hS hU hs hu hD hmem ε δ t hε hδ hSε hUδ hsu
  obtain ⟨hVL, hLV, h13, hkl, hku, hklog, hl, hll, hlu⟩ := hscale L hlo hhi
  have hV₀ : 0 < V := lt_of_lt_of_le (by norm_num) hV
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) h13
  have hz₀ : 0 < z := lt_of_lt_of_le (by decide) hz
  have hze : Real.exp V = z := hlog ▸ Real.exp_log (by exact_mod_cast hz₀ : (0 : ℝ) < z)
  have hlow : Real.exp V ≤ C * V * P.card := hze.trans_le hcp
  have hcard := hpop L P.card hlo hhi hlow
  have hQ' := fun p hp => (hQ p hp).1
  have hP' := fun p hp => (hP p hp).1
  obtain ⟨hk, hkX, _⟩ := originalMomentOrder_scale L V hL₀.le hV₀
  obtain ⟨hN, hNu⟩ := originalFrequencyCutoff_bounds V hV
  have hQ₀ : (0 : ℝ) < Q.toList.prod := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hQp
  have hBe : B ^ 2 ≤ Real.exp (12 * V / 25) := by
    linarith only [hBV, Real.add_one_le_exp (12 * V / 25)]
  have hZ : ((2 * z : ℕ) : ℝ) ≤ Real.exp (V + 1) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.exp_add, hze, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (by positivity)
  have hsize := local_tail_size_transfer a L V ha.le hL₀ hLV
  have hM := original_prime_product_scale P z L V hz₀ hV₀ hlog hL₀.le hP'
    (fun p hp => ⟨(hblock p hp).1, (hblock p hp).2.le⟩) hklog
  refine horig Q P hQ' hP' (fun p hp => (hP p hp).2) D L (Real.exp L)
    rfl hVL hLV hL (Real.one_le_exp hL₀.le) (original_tail_weight_cutoff L V B _
      hV₀ h13 hQ₀ hQprod hBe) S hS ?_ hD hmem ε t hε hSε
    (originalMomentOrder L V) (originalHolderOrder V) (originalFrequencyCutoff V) (2 * z)
    hk (originalMomentOrder_even L V) hcard hkl hku hQl hQm hQu
    (fun p hp => (hQ p hp).2) hQprod hQp hlow ?_ (Real.exp_le_exp.mpr hkX)
    (separated_prime_products_coprime Q P hQ' hP' hsep _) (fun p hp => (hblock p hp).2.le)
    ?_ (by omega) hZ (original_upper_endpoint_power z L V hz₀ hV₀ hlog hL₀.le hklog h13)
    hl hll hlu hN hNu ?_ U hU ?_ δ hδ hUδ hsu
  · rw [quad_sqrt_scale]
    exact hsize.trans hs
  · have hpc : (P.card : ℝ) ≤ z := Nat.cast_le.mpr (dyadic_block_card_le P z hblock)
    exact (hpc.trans_eq hze.symm).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one))
  · intro p hp
    exact hze.trans_le (Nat.cast_le.mpr (hblock p hp).1)
  · intro M hM'
    obtain ⟨h₁, h₂⟩ := hM M hM'
    exact ⟨originalFrequencyCutoff_covers V B _ _ (by positivity) hQ₀.le h₂ hQprod hBe, h₁,
      h₂.trans (Real.exp_le_exp.mpr (by linarith only [hV₀]))⟩
  · rw [quad_sqrt_scale]
    exact hsize.trans hu

end E432
