import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLogDerivativeSeparated
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.HighTypical

/- Following OpenAI, The additive indecomposability of the primes (2026), §4.
   We use the public OAI.Ostmann results for endpoint tests and separated character shells. -/

namespace E432
open OAI.Ostmann Filter

open scoped SchwartzMap FourierTransform

private theorem highTailLevel (P0 : PublishedProgressionInput)
    {CM : ℝ} (hM : MertensLowerBound CM) {Aset Bset : Set ℕ} {ae : ℝ}
    (h : Candidate Aset Bset) (hae : 0 < ae) (ht : Tails Aset Bset ae)
    (c₀ δ : ℝ) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 20000 ≤ n + 1 →
      C₀ ≤ Real.exp (((n + 1 : ℕ) : ℝ) / 10000) →
    ∀
    (a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε β Ccode A : ℝ)
    (_ha : 0 < a) (_hb : 0 < b) (_hz : 1 < z)
    (_hCmass : 0 < Cmass) (_hCtotal : 0 ≤ Ctotal) (_hc : 1 ≤ c)
    (_hs : 0 < s) (_hγ : 0 < γ) (_hH : 0 ≤ H) (_hα : 0 < α)
    (_hgapInitial : 2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
      (Aend + 2 * Bword + 1) + 2) ≤ B) (_hB : 0 ≤ B)
    (_hB₁ : 0 ≤ B₁) (_hB₁eq : B₁ = Aend + 2 * Bword + 3)
    (_hBstrong : 2 * B₁ + 5 ≤ B) (_hBpos : 1 ≤ B) (_ha1 : a ≤ 1)
    (_hβg : 0 < βg) (_hγw : 0 ≤ γw) (_hαw : α < βw) (_hsw : γs < βw)
    (_hαa : α < βa) (_hwa : γw < βa) (_hwg : γw ≤ βg)
    (_hβw : βw < νw) (_hβa : βa < νa) (_hε : 0 < ε)
    (_hbudgetAll : 4 * Cmass *
      (characterTargetLabelBound c₀ δ (n + 1) + (n + 2) + (n + 2) : ℕ) ≤ z)
    (_hgapFinal : 2 * B₁ +
      ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + ε) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a)
    (_hentropy : (βg + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + ε) +
      (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1)
    (_hβ : 0 ≤ β) (_hβgap : β < βg)
    (_hβmass : β + 1 ≤ Cmass)
    (_hcover : characterCellCoveringError c₀ δ (n + 1) ≤ c)
    (_hCcode : 0 ≤ Ccode) (_hArate : A + (β + 1) + 4 * Ccode + 4 ≤ Aend)
    (_hBrate : (β + 1) - 2 * Real.log δ ≤ Bword) (_hγδ : γ ≤ δ / 2)
    (_hAtail : 3 * β + 1 ≤ A) (_hcb : c₀ ≤ b)
    (ψ : 𝓢(ℝ, ℂ)) (_hψ : ∀ x, 0 ≤ (ψ x).re) (_hreal : ∀ x, (ψ x).im = 0)
    (_heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v)
    (_hψK : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (_hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (_hψlower : ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ (ψ t).re),
    ∀ᶠ L : ℝ in atTop,
    let m := ⌊z * L⌋₊
    ∀ (Ulate τ bmax : ℝ) (P U T₀ : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime)
      (Q : Fin (m + 1) → Finset ℕ) (D : ℕ),
    α * L ≤ Ulate → Ulate ≤ β * L → Ulate ≤ Real.log τ →
    Real.log τ ≤ Ulate + 2 * ((n + 1 : ℕ) : ℝ) / 10000 → 0 < τ → 2 ≤ τ →
    Q 0 = T₀ → (∀ i : Fin m, Q i.succ = U) → (∀ i, Q i ⊆ P) →
    a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ → b ≤ ∑ p ∈ T₀, (p : ℝ)⁻¹ →
    (∑ p : P, (p : ℝ)⁻¹) ≤ Ctotal * L →
    (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
    (∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
    Disjoint U T₀ → (m : ℝ) * bmax ≤ τ →
    (∀ p ∈ T₀, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ) →
    (∀ p ∈ U, Real.log (p : ℝ) ≤ bmax) →
    ∀ (l h : ℝ),
    (∀ p ∈ U, l < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ h) →
    h ≤ Ulate →
    (D + 1 : ℕ) ≤ Real.exp (Ccode * L) → 5 * (n + 1) ≤ D →
    (∀ p ∈ P, primeLogIndex p ≤ D) →
    (∀ u v : ℝ, Ulate ≤ u → v ≤ Ulate + 5 * (n + 1) →
      ((n + 1 : ℕ) : ℝ) / 10000 ≤ v - u →
      ∃ j : ℕ, u ≤ Ulate + j ∧ Ulate + j + 1 ≤ v ∧
        c₀ ≤ ∑ p ∈ loglogShell P (Ulate + j), (p : ℝ)⁻¹) →
    ∀ u : Fin (n + 1) × Bool → ℝ,
    (∀ j, α * L ≤ u j ∧ u j ≤ β * L) → (∀ j, u j + 1 ≤ l ∨ h ≤ u j) →
    (∀ j, u (j, false) + 1 ≤ γs * L) → (∀ j, νa * L ≤ u (j, true)) →
    (∀ j, 3 * Real.exp (u (j, false)) + 3 * Real.exp (u (j, true)) ≤ 4 * τ) →
    (∀ j, c₀ ≤ ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) →
    ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
    ∀ (center : ∀ p : ℕ, ZMod p) (ζ : ℂ), ‖ζ‖ = 1 →
    ∀ X : ℕ, (X : ℝ) = Real.exp (1000 * (4 : ℝ) ^ (n + 1) * τ) →
    (∀ p ∈ P, 2 * δ ≤ residueTestMean (tailSupport Aset 0 p)
      (realTranslatedCharacterTest χ center ζ p)) → False := by
  obtain ⟨C₀, hC₀, htest⟩ := P0.eventual_tested_character_shell_contradiction c₀ δ hc₀ hδ hδ1
  refine ⟨C₀, hC₀, ?_⟩
  intro n hn hdepth a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa γw νw νa ε β
    Ccode A ha hb hz hCmass hCtotal hc hs hγ hH hα hinit hB hB₁ heq hstrong hpos ha1
    hβg hγw hαw hsw hαa hwa hwg hβw hβa hε hbudget hfinal hent hβ hβgap hmass
    hcover hcode harate hbrate hγδ hat hcb ψ hψ hrψ hevψ hψK hsupp hψlow
  have hx := htest n hn hdepth a b z Cmass Ctotal Aend Bword B B₁ c s γ H α K βg βw γs βa
    γw νw νa ε β Ccode A ha hb hz hCmass hCtotal hc hs hγ hH hα hinit hB hB₁ heq hstrong
    hpos ha1 hβg hγw hαw hsw hαa hwa hwg hβw hβa hε hbudget hfinal hent hβ hβgap hmass
    hcover hcode harate hbrate hγδ ψ hψ hrψ hevψ hψK hsupp
  let F := 1000 * (4 : ℝ) ^ (n + 1)
  let D₀ := Real.log F + 2 * ((n+1 : ℕ) : ℝ) / 10000
  have hF : 16 ≤ F := by
    unfold F
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n := n + 1)]
  obtain ⟨L₀, t₀, htyp⟩ := high_typical_shells hM h hae ht (n+1) α β D₀ (2*δ) c₀ hα
    (by positivity) hc₀
  have he₁ : Tendsto (fun L : ℝ => a * L) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  have he₂ : Tendsto (fun L : ℝ => Real.exp (α * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα)
  filter_upwards [hx, eventual_character_length_bounds z hz, eventually_ge_atTop L₀,
    he₁.eventually (eventually_ge_atTop c₀), he₂.eventually (eventually_ge_atTop t₀),
    eventual_character_tail_count_rate (ae/2) β D₀ (by positivity) hβ]
    with L hcon hlen hL hcL htL hrate
  intro m Ulate τ bmax P U T₀ hP Q D hlate hlate' hut hτu hτ hτ2 hQ0 hQsucc hQP hmu hmt
    htot hpr hbulk hdis hmtau htop hupp l r hinterval hrl hdexp hd5 hind hrich u hu hus
    hul hur hsum hcm χ hχ center ζ hζ X hX hbias
  let T := F * τ
  have hTbig : 16 * τ ≤ T := mul_le_mul_of_nonneg_right hF hτ.le
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hTbig
  have ht₀ : t₀ ≤ T := htL.trans (((Real.le_log_iff_exp_le hτ).mp
    (hlate.trans hut)).trans (by linarith only [hTbig, hτ]))
  have hlogT : Real.log T ≤ β * L + D₀ := by
    unfold T D₀
    rw [Real.log_mul (show F ≠ 0 by linarith only [hF]) hτ.ne']
    linarith only [hlate', hτu]
  have hlogp : ∀ p ∈ P, Real.exp (α * L) ≤ Real.log (p : ℝ) := by
    intro p hp
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (hP p hp).pos)).2 (hpr p hp).1
  have hm : 1 ≤ m := hlen.2.1
  have hsubU : U ⊆ P := by
    rw [← hQsucc (⟨0, hm⟩ : Fin m)]
    exact hQP _
  have hsubT : T₀ ⊆ P := hQ0 ▸ hQP 0
  have huL : ∀ p ∈ U, Real.log (p : ℝ) ≤ T / 4 := by
    intro p hp
    have hp0 : (1 : ℝ) < p := by exact_mod_cast (hP p (hsubU hp)).one_lt
    have hbp := (Real.log_pos hp0).le.trans (hupp p hp)
    have hbm := le_mul_of_one_le_left hbp (show (1:ℝ) ≤ m by exact_mod_cast hm)
    exact (hupp p hp).trans (hbm.trans (hmtau.trans (by linarith only [hTbig, hτ])))
  have hvL : ∀ p ∈ T₀, Real.log (p : ℝ) ≤ T / 4 := fun p hp =>
    (htop p hp).2.trans (by linarith only [hTbig, hτ])
  have hwL : ∀ j p, p ∈ loglogShell P (u j) → Real.log (p : ℝ) ≤ T / 4 := by
    rintro ⟨j, v⟩ p hp
    have hl := (character_top_shell_log_bounds P hP (u (j, v)) p hp).2
    refine hl.trans ?_
    cases v
    · linarith only [hsum j, hTbig, Real.exp_pos (u (j, true))]
    · linarith only [hsum j, hTbig, Real.exp_pos (u (j, false))]
  obtain ⟨E, hE, hcard, hdeal⟩ := htyp L T hL ht₀ hlogT X hX P U T₀ Ulate u χ center ζ
    hζ hP hlogp hsubU hsubT (hcL.trans hmu) (hcb.trans hmt) hcm huL hvL hwL hbias
  rw [show 2 * δ / 2 = δ by ring] at hdeal
  refine hcon Ulate τ bmax P U T₀ hP Q D hlate hlate' hut hτu hτ hτ2 hQ0 hQsucc hQP hmu hmt
    htot hpr hbulk hdis hmtau htop hupp l r hinterval hrl hdexp hd5 hind hrich u hu hus
    hul hur hsum hcm χ hχ center ζ hζ E ?_ ?_ ?_ ?_ ?_
  · refine le_trans ?_ (hrate m T E hlen.2.2.1 hT hlogT hcard)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hat) (Nat.cast_nonneg m))) (by positivity)
  · intro x hx'
    apply hψlow
    classical
    have hxx : x ≤ X := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hE hx')).1).2
    exact ⟨by positivity, (div_le_one (Real.exp_pos _)).mpr
      ((Nat.cast_le.mpr hxx).trans hX.le)⟩
  · intro x hx' i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hQ0]
      exact (hdeal x hx').2.1
    · rw [hQsucc j]
      exact (hdeal x hx').1
  · exact fun x hx' => (hdeal x hx').2.2.2
  · exact fun x hx' => (hdeal x hx').2.2.1


private theorem highConcrete (P0 : PublishedProgressionInput)
    {CM : ℝ} (hM : MertensEstimate CM) {Aset Bset : Set ℕ} {ae : ℝ}
    (h : Candidate Aset Bset) (hae : 0 < ae) (ht : Tails Aset Bset ae)
    (α β c₀ δ : ℝ) (hα : 0 < α) (hαβ : α < β) (hc₀ : 0 < c₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let Ctotal := (Real.exp 1 + 1) * (β - α + 1)
    let Aend := 8 * β + 10
    let Bword := β + 1 - 2 * Real.log δ
    let B₁ := Aend + 2 * Bword + 3
    let Cdy := β + Real.log ((Real.log 2)⁻¹ + 1)
    let Cfinal := β + 1 + Real.log ((Real.log 2)⁻¹ + 1) + max (Real.log 3) 0 + 1
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (q n : ℕ), 0 < q → 20000 ≤ n + 1 →
      C₀ ≤ Real.exp (((n + 1 : ℕ) : ℝ) / 10000) →
      ∀ (i j k : Fin q), i.val + 1 < j.val → j.val + 1 < k.val →
      ∀ (a z B : ℝ), 0 < a → a ≤ 1 → 1 < z → 1 ≤ B → 2 * B₁ + 5 ≤ B →
      2 * ((2 * Real.log (3 / a) + 3 + 2 * Ctotal) +
        (Aend + 2 * Bword + 1) + 2) ≤ B →
      2 * B₁ + (Cdy / a + max (Real.log 3) 0 + 1) + Real.log 2 + 6 ≤ B + 20 * Real.log a →
      Cfinal + (B + 20 * Real.log z + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1 →
      4 * (β + 1) * (characterTargetLabelBound c₀ δ (n + 1) + (n + 2) + (n + 2) : ℕ) ≤ z →
      ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, α * L < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ β * L) →
      let γs := characterBandPoint α β q (i.val + 1)
      let νw := characterBandPoint α β q j.val
      let γw := characterBandPoint α β q (j.val + 1)
      let νa := characterBandPoint α β q k.val
      a * L ≤ weightedIntervalMass P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
        (νw * L) (γw * L) →
      ∀ us Ulate v : ℝ, characterBandPoint α β q i.val * L ≤ us → us + 1 ≤ γs * L →
      νa * L ≤ Ulate → Ulate + 5 * (n + 1) ≤ characterBandPoint α β q (k.val + 1) * L →
      Ulate + ((n + 1 : ℕ) : ℝ) / 10000 ≤ v → v + 1 ≤ Ulate + 2 * ((n + 1 : ℕ) : ℝ) / 10000 →
      c₀ ≤ ∑ p ∈ loglogShell P us, (p : ℝ)⁻¹ → c₀ ≤ ∑ p ∈ loglogShell P v, (p : ℝ)⁻¹ →
      (∀ x y : ℝ, Ulate ≤ x → y ≤ Ulate + 5 * (n + 1) →
        ((n + 1 : ℕ) : ℝ) / 10000 ≤ y - x →
        ∃ t : ℕ, x ≤ Ulate + t ∧ Ulate + t + 1 ≤ y ∧
          c₀ ≤ ∑ p ∈ loglogShell P (Ulate + t), (p : ℝ)⁻¹) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (center : ∀ p : ℕ, ZMod p) (ζ : ℂ), ‖ζ‖ = 1 →
      (∀ p ∈ P, 2 * δ ≤ residueTestMean (tailSupport Aset 0 p)
        (realTranslatedCharacterTest χ center ζ p)) → False := by
  intro Ctotal Aend Bword B₁ Cdy Cfinal
  obtain ⟨C₀, hC₀, hlevel⟩ := highTailLevel P0 hM.lower h hae ht c₀ δ hc₀ hδ hδ1
  refine ⟨C₀, hC₀, ?_⟩
  intro q n hq hn hdepth i j k hij hjk a z B ha ha1 hz hB hstrong hinit hfinal hent hbudget
  let γs := characterBandPoint α β q (i.val + 1)
  let νw := characterBandPoint α β q j.val
  let γw := characterBandPoint α β q (j.val + 1)
  let νa := characterBandPoint α β q k.val
  let βw := (γs + νw) / 2
  let βa := (γw + νa) / 2
  let c := max 1 (characterCellCoveringError c₀ δ (n+1))
  obtain ⟨s, ψ, hs, hconj, hnonneg, hlow, hsupp, heven⟩ := exists_positive_even_fourier_cutoff
  let K := SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ))
  have hK : K ≤ Real.exp K := by linarith only [Real.add_one_le_exp K]
  have hβ := hα.trans hαβ
  have hf := character_three_band_margins α β q hα hαβ hq i j k hij hjk
  obtain ⟨hα2, hαw, hsw, hβw, hαa, hwa, hβa, hγw, hwg, _⟩ := hf
  have hγw' : γw ≤ β := (characterBandPoint_bounds α β q (j.val+1) hαβ hq j.isLt).2
  have hdy : (γw + Real.log ((Real.log 2)⁻¹ + 1)) / a ≤ Cdy / a :=
    div_le_div_of_nonneg_right (add_le_add_left hγw' _) ha.le
  have hfin : 2 * B₁ + ((γw + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + 1)
      + Real.log 2 + 6 ≤ B + 20 * Real.log a := by linarith only [hfinal, hdy]
  have hB₁ : 0 ≤ B₁ := by
    unfold B₁ Aend Bword
    linarith only [hβ, Real.log_nonpos hδ.le hδ1]
  have hct : 0 ≤ Ctotal := mul_nonneg (by positivity)
    (by linarith only [hαβ])
  have htst := hlevel n hn hdepth a c₀ z (β+1) Ctotal Aend Bword B B₁ c s (δ/2)
    (3 ^ 2) (α/2) K (β+1) βw γs βa γw νw νa 1 β (β+1) (3*β+1)
    ha hc₀ hz (by positivity) hct (le_max_left _ _) hs (by positivity) (by positivity) hα2
    hinit (zero_le_one.trans hB) hB₁ rfl hstrong hB ha1 (by positivity) hγw hαw hsw hαa
    hwa hwg hβw hβa zero_lt_one hbudget hfin hent hβ.le (by linarith) le_rfl
    (le_max_right _ _) (by positivity) (by unfold Aend; linarith only) le_rfl le_rfl le_rfl
    le_rfl ψ hnonneg (fun x => Complex.conj_eq_iff_im.mp (hconj x)) heven hK hsupp hlow
  have hgeo := eventual_character_selected_shell_geometry α β z hα hαβ
    (zero_le_one.trans hz.le) q (n + 1) hq hn i j k hij hjk
  filter_upwards [htst, hgeo, eventual_character_length_bounds z hz,
    eventual_character_prime_total hM α β hα hαβ, eventual_character_index_cutoff β hβ (n+1)]
    with L htest hgeom hlen hsum hindex
  intro P hP hpr γs' νw' γw' νa' hmass us Ulate v hsi hsu hku hk' hlu huv hsmall htop
    hrich χ hχ center ζ hζ hbias
  let m := ⌊z * L⌋₊
  let U := P.filter fun p : ℕ => νw * L < Real.log (Real.log p) ∧ Real.log (Real.log p) ≤ γw * L
  let T₀ := loglogShell P v
  let Q : Fin (m+1) → Finset ℕ := Fin.cases T₀ (fun _ => U)
  let u : Fin (n+1) × Bool → ℝ := fun j => if j.2 then v else us
  let τ := characterRoundedTau (n+1) v
  have hL := hlen.1
  obtain ⟨hv, husv, huslo, hvlo, hushi, hvhi, huL, hLU, hlogτ, hlogτ', hpair, hcover⟩ :=
    hgeom us Ulate v hsi hsu hku (by simpa only [Nat.cast_add, Nat.cast_one] using hk') hlu huv
  have hv' : Ulate + 1 ≤ v := by
    have hn' : (20000 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith only [hn', hlu]
  obtain ⟨_, hX, hτ, _⟩ := character_rounded_endpoint_bounds (n+1) v Ulate hv hv'
  have hrU : ∀ p ∈ U, νw * L < Real.log (Real.log p) ∧ Real.log (Real.log p) ≤ γw * L :=
    fun _ hp => (Finset.mem_filter.mp hp).2
  have hUP : U ⊆ P := Finset.filter_subset _ _
  have hTP : T₀ ⊆ P := Finset.filter_subset _ _
  have hUpr : ∀ p ∈ U, Real.exp (Real.exp (νw * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp (γw * L)) := by
    intro p hp
    have hp' := hP p (hUP hp)
    exact ⟨prime_of_loglog_lower p hp' _ (hrU p hp).1.le, prime_of_loglog_upper p hp' _ (hrU p hp).2⟩
  have hwlate : γw * L ≤ Ulate :=
    (mul_le_mul_of_nonneg_right (lt_trans hwa hβa).le hL.le).trans hku
  have hdis : Disjoint U T₀ := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    exact (not_lt.mpr (((hrU p hp).2.trans hwlate).trans (show Ulate ≤ v by linarith only [hv'])))
      (Finset.mem_filter.mp hp').2.1
  have hQP : ∀ i, Q i ⊆ P := by
    intro r
    exact Fin.cases hTP (fun _ => hUP) r
  have hαL : (α / 2) * L ≤ α * L :=
    mul_le_mul_of_nonneg_right (by linarith only [hα]) hL.le
  have hulow : (α / 2) * L ≤ Ulate := hαL.trans huL
  have hiu : us + 1 ≤ νw * L :=
    hsu.trans (mul_le_mul_of_nonneg_right (lt_trans hsw hβw).le hL.le)
  refine htest Ulate τ (Real.exp (γw * L)) P U T₀ hP Q (characterIndexCutoff β L)
    hulow hLU hlogτ hlogτ' (lt_of_lt_of_le (by norm_num) hτ) hτ rfl (fun _ => rfl)
    hQP hmass htop (hsum P hP hpr) (character_ambient_prime_ranges α β L hα hL.le P hP hpr)
    hUpr hdis (hcover m hlen.2.2.2.1) (character_rounded_top_shell (n+1) v Ulate hv hv' P hP)
    ?_ (νw*L) (γw*L) hrU hwlate hindex.2 hindex.1 ?_ hrich u ?_ ?_ ?_ ?_ ?_ ?_
    χ hχ center ζ hζ (characterRoundedEndpoint (n+1) v) hX hbias
  · intro p hp
    exact (Real.log_le_iff_le_exp (Real.log_pos (by exact_mod_cast (hP p (hUP hp)).one_lt))).mp
      (hrU p hp).2
  · exact fun p hp => primeLogIndex_le_characterIndexCutoff β L p (hP p hp) (hpr p hp).2
  · rintro ⟨r, _ | _⟩
    · exact ⟨hαL.trans huslo, hushi⟩
    · exact ⟨hαL.trans hvlo, hvhi⟩
  · rintro ⟨r, _ | _⟩
    · exact Or.inl hiu
    · exact Or.inr (hwlate.trans (show Ulate ≤ v by linarith only [hv']))
  · exact fun _ => hsu
  · exact fun _ => hku.trans (show Ulate ≤ v by linarith only [hv'])
  · exact fun _ => hpair
  · rintro ⟨r, _ | _⟩
    · exact hsmall
    · exact htop

private def highBan (Aset : Set ℕ) (α β c₀ δ a : ℝ) (q m : ℕ)
    (i j k : Fin q) (L : ℝ) : Prop :=
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, α * L < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ β * L) →
      let γs := characterBandPoint α β q (i.val + 1)
      let νw := characterBandPoint α β q j.val
      let γw := characterBandPoint α β q (j.val + 1)
      let νa := characterBandPoint α β q k.val
      a * L ≤ weightedIntervalMass P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
        (νw * L) (γw * L) →
      ∀ us Ulate v : ℝ, characterBandPoint α β q i.val * L ≤ us → us + 1 ≤ γs * L →
      νa * L ≤ Ulate → Ulate + 5 * (m : ℝ) ≤ characterBandPoint α β q (k.val + 1) * L →
      Ulate + (m : ℝ) / 10000 ≤ v → v + 1 ≤ Ulate + 2 * (m : ℝ) / 10000 →
      c₀ ≤ ∑ p ∈ loglogShell P us, (p : ℝ)⁻¹ → c₀ ≤ ∑ p ∈ loglogShell P v, (p : ℝ)⁻¹ →
      (∀ x y : ℝ, Ulate ≤ x → y ≤ Ulate + 5 * (m : ℝ) →
        (m : ℝ) / 10000 ≤ y - x →
        ∃ t : ℕ, x ≤ Ulate + t ∧ Ulate + t + 1 ≤ y ∧
          c₀ ≤ ∑ p ∈ loglogShell P (Ulate + t), (p : ℝ)⁻¹) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (center : ∀ p : ℕ, ZMod p) (ζ : ℂ), ‖ζ‖ = 1 →
      (∀ p ∈ P, 2 * δ ≤ residueTestMean (tailSupport Aset 0 p)
        (realTranslatedCharacterTest χ center ζ p)) → False
private theorem highStep (α β L : ℝ) (q t : ℕ) :
    characterBandPoint α β q t * L + (β-α) / q * L =
      characterBandPoint α β q (t+1) * L := by
  unfold characterBandPoint
  rw [Nat.cast_add, Nat.cast_one]
  ring

private theorem highMassEq (α β L : ℝ) (P : Finset ℕ)
    (hb : ∀ p ∈ P, α*L < Real.log (Real.log (p : ℝ)) ∧
      Real.log (Real.log (p : ℝ)) ≤ β * L) :
    weightedIntervalMass P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
      (α*L) (β*L) = ∑ p ∈ P, (p : ℝ)⁻¹ := by
  unfold weightedIntervalMass
  rw [Finset.filter_true_of_mem hb]

private theorem highDepthChoice (α β c : ℝ) (h : α < β) (hc : 0 < c) :
    ∃ Kmin : ℕ, ∀ k : ℕ, Kmin ≤ k →
      4 ≤ (1/10000 : ℝ) * k ∧
      64 * (Real.exp 1 + 1) ≤ (c / (2 * (β-α))) * (1/10000 : ℝ) * k := by
  have hpos : 0 < β-α := sub_pos.mpr h
  have h₁ : Tendsto (fun m : ℕ => (1/10000 : ℝ) * m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h₂ : Tendsto (fun m : ℕ => c / (2 * (β - α)) * (1/10000 : ℝ) * m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  exact eventually_atTop.mp ((h₁.eventually (eventually_ge_atTop 4)).and
    (h₂.eventually (eventually_ge_atTop _)))

private theorem highLatePoint (m : ℕ) (U c : ℝ) (P : Finset ℕ)
    (hr : ∀ x y : ℝ, U ≤ x → y ≤ U + 5 * (m : ℝ) → (m : ℝ)/10000 ≤ y-x →
      ∃ t : ℕ, x ≤ U + t ∧ U + t + 1 ≤ y ∧
        c ≤ ∑ p ∈ loglogShell P (U+t), (p : ℝ)⁻¹) :
    ∃ v : ℝ, U + (m : ℝ)/10000 ≤ v ∧ v+1 ≤ U + 2*(m : ℝ)/10000 ∧
      c ≤ ∑ p ∈ loglogShell P v, (p : ℝ)⁻¹ := by
  obtain ⟨t, hlo, hhi, ht⟩ := hr (U + m/10000) (U + 2*m/10000)
    (by linarith only [Nat.cast_nonneg (α := ℝ) m])
    (by linarith only [Nat.cast_nonneg (α := ℝ) m]) (by linarith only)
  exact ⟨U+t, hlo, hhi, ht⟩
theorem high_positive_character_mass_exclusion (P0 : PublishedProgressionInput)
    {CM : ℝ} (hM : MertensEstimate CM) {Aset Bset : Set ℕ} {ae : ℝ}
    (h : Candidate Aset Bset) (hae : 0 < ae) (ht : Tails Aset Bset ae)
    (α β c δ : ℝ) (hα : 0 < α) (hαβ : α < β) (hc : 0 < c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, α * L < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ β * L) →
      c * L ≤ ∑ p ∈ P, (p : ℝ)⁻¹ →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (center : ∀ p : ℕ, ZMod p) (ζ : ℂ), ‖ζ‖ = 1 →
      (∀ p ∈ P, 2 * δ ≤ residueTestMean (tailSupport Aset 0 p)
        (realTranslatedCharacterTest χ center ζ p)) → False := by
  obtain ⟨q, hq, H, hsel⟩ := exists_character_band_selection hM α β c hα hαβ hc
  have hba := sub_pos.mpr hαβ
  let c₀ := c / (32 * (β-α))
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  let a := min 1 (c / (2 * (q : ℝ)))
  have ha : 0 < a := by unfold a; positivity
  let Ctotal := (Real.exp 1 + 1) * (β-α+1)
  obtain ⟨C₀, hC₀, hban⟩ := highConcrete P0 hM h hae ht α β c₀ δ hα hαβ hc₀ hδ hδ1
  obtain ⟨Kmin, hmin⟩ := highDepthChoice α β c hαβ hc
  obtain ⟨_, _, B, hB, hstrong, hinit, hfinal, K, hKmin, hK, hfix⟩ :=
    exists_character_fixed_parameters a β c₀ δ Ctotal C₀ (hα.trans hαβ)
      hc₀ hδ hδ1 hC₀ Kmin
  have hbase := hsel K (by omega) (hmin K hKmin).1 (hmin K hKmin).2
  have hfixed : ∀ m : ℕ, K ≤ m → ∀ i j k : Fin q, i.val + 1 < j.val → j.val + 1 < k.val →
      ∀ᶠ L : ℝ in atTop, highBan Aset α β c₀ δ a q m i j k L := by
    rintro (_|n) hm i j k hij hjk
    · omega
    obtain ⟨hz, hexp, hent, hbud⟩ := hfix (n+1) hm
    have hf := hban q n hq (hK.trans hm) hexp i j k hij hjk a (cellRoleScale (n+1)) B
      ha (min_le_left _ _) hz hB hstrong hinit hfinal (by
        rw [Nat.add_sub_cancel] at hent
        exact hent) hbud
    simpa only [highBan, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hf
  have hall : ∀ᶠ L : ℝ in atTop, ∀ t : Fin (H+1), ∀ i j k : Fin q,
      i.val + 1 < j.val → j.val + 1 < k.val →
      highBan Aset α β c₀ δ a q (K * 200000^t.val) i j k L := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun i => eventually_all.mpr
      fun j => eventually_all.mpr fun k => ?_
    by_cases hij : i.val + 1 < j.val
    · by_cases hjk : j.val + 1 < k.val
      · exact (hfixed _ (Nat.le_mul_of_pos_right K (pow_pos (by norm_num) t.val)) i j k hij hjk).mono
          fun _ hx _ _ => hx
      · exact Eventually.of_forall fun _ _ hk => (hjk hk).elim
    · exact Eventually.of_forall fun _ hi => (hij hi).elim
  filter_upwards [hbase, hall, eventually_ge_atTop (0 : ℝ)] with L hbase' hall' hL
  intro P hP hb hmass
  obtain ⟨i, j, k, hij, hjk, hu, us, hus, hs', hcS, t, htH, U, hU, hUk, hrich⟩ :=
    hbase' P hP (by rw [highMassEq α β L P hb]; exact hmass)
  rw [highStep] at hu hs' hUk
  have hmid : a * L ≤ c * L / (2 * q) := by
    calc
      _ ≤ c / (2 * q) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL
      _ = _ := by ring
  obtain ⟨v, hv, hv', hcT⟩ := highLatePoint _ _ _ _ hrich
  exact hall' ⟨t, Nat.lt_succ_of_le htH⟩ i j k hij hjk P hP hb (hmid.trans hu)
    us U v hus hs' hU hUk hv hv' hcS hcT hrich

end E432
