import Conjectures.Erdos.P931.Power01
import Conjectures.Erdos.P931.Slopes05

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- DPar31 -/
section
noncomputable section

namespace JSP773.DPar

open Finset Polynomial JSP773.DSec1 JSP773.DFinal JSP773.DThm

variable {𝕜 : Type*} [Field 𝕜]

lemma shiftX_coeff (S : ℕ → 𝕜[X]) (t : 𝕜) (A a' r : ℕ) :
    (shiftX S t A a').coeff r
      = ∑ a ∈ range A, (a.choose a' : 𝕜) * t ^ (a - a') * (S a).coeff r := by
  rw [shiftX, finsetSum_coeff]
  exact Finset.sum_congr rfl fun a _ => by rw [Polynomial.coeff_C_mul]

lemma shift_coeff_diag (R' : ℕ → ℕ → 𝕜[X]) (t₁ t₂ : 𝕜) {A B a' b' r : ℕ}
    (ha' : a' < A) (hb' : b' < B)
    (h : ∀ a b, a < A → b < B → a' ≤ a → b' ≤ b → (a, b) ≠ (a', b') → (R' a b).coeff r = 0) :
    (shift R' t₁ t₂ A B a' b').coeff r = (R' a' b').coeff r := by
  classical
  rw [shift, finsetSum_coeff, Finset.sum_eq_single a']
  · rw [finsetSum_coeff, Finset.sum_eq_single b']
    · simp
    · intro b hb hne
      rw [Polynomial.coeff_C_mul]
      rcases Nat.lt_or_ge b b' with hlt | hge
      · rw [Nat.choose_eq_zero_of_lt hlt]; simp
      · rw [h a' b ha' (Finset.mem_range.1 hb) le_rfl hge (by simp [hne]), mul_zero]
    · intro hcon
      exact absurd (Finset.mem_range.2 hb') hcon
  · intro a ha hne
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Polynomial.coeff_C_mul]
    rcases Nat.lt_or_ge a a' with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt]; simp
    · rcases Nat.lt_or_ge b b' with hlt2 | hge2
      · rw [Nat.choose_eq_zero_of_lt hlt2]; simp
      · rw [h a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hge hge2
          (by simp [hne]), mul_zero]
  · intro hcon
    exact absurd (Finset.mem_range.2 ha') hcon

lemma dvd_of_weight_eq {m n P Q : ℕ} (hn : 1 ≤ n) (hPQ : Nat.Coprime P Q)
    (hρ : (m : ℤ) * P = (n : ℤ) * Q) {x y : ℤ} (h : (m : ℤ) * x = (n : ℤ) * y) :
    (P : ℤ) ∣ x := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have key : (n : ℤ) * ((Q : ℤ) * x) = (n : ℤ) * ((P : ℤ) * y) := by
    calc (n : ℤ) * ((Q : ℤ) * x) = ((m : ℤ) * P) * x := by rw [hρ]; ring
      _ = (P : ℤ) * ((m : ℤ) * x) := by ring
      _ = (P : ℤ) * ((n : ℤ) * y) := by rw [h]
      _ = (n : ℤ) * ((P : ℤ) * y) := by ring
  have key' : (Q : ℤ) * x = (P : ℤ) * y := mul_left_cancel₀ (ne_of_gt hn0) key
  have hcop : IsCoprime (P : ℤ) (Q : ℤ) := Nat.isCoprime_iff_coprime.mpr hPQ
  exact hcop.dvd_of_dvd_mul_left ⟨y, key'⟩

lemma two_mul_dvd_of_weight_eq {m n P Q : ℕ} (hn : 1 ≤ n) (hPQ : Nat.Coprime P Q)
    (hρ : (m : ℤ) * P = (n : ℤ) * Q) {x y : ℤ} (hx : (2 : ℤ) ∣ x) (hy : (2 : ℤ) ∣ y)
    (h : (m : ℤ) * x = (n : ℤ) * y) : ((2 * P : ℕ) : ℤ) ∣ x := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have h' : (m : ℤ) * u = (n : ℤ) * v := by linarith
  obtain ⟨c, hc⟩ := dvd_of_weight_eq hn hPQ hρ h'
  exact ⟨c, by push_cast; rw [hc]; ring⟩

theorem slice_card_le_sub_parity2 {k ℓ m n A₀ B₀ P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q)
    {E r : ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    (hT : ∀ z ∈ T, (z.1 < A₀ ∧ z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E)
    (hparX : ∀ z ∈ T, ∀ z' ∈ T, z.1 % 2 = z'.1 % 2)
    (hparY : ∀ z ∈ T, ∀ z' ∈ T, z.2.1 % 2 = z'.2.1 % 2) :
    T.card ≤ (A₀ - 1) / (2 * P) + 1 := by

  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with hP0 | hP0
    · exfalso
      have hQ1 : Q = 1 := by
        have hgcd := hPQ
        unfold Nat.Coprime at hgcd
        rw [hP0, Nat.gcd_zero_left] at hgcd
        exact hgcd
      rw [hP0, hQ1] at hρ
      have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      simp at hρ
      omega
    · exact hP0
  obtain ⟨hA, hinj, hw⟩ := slice_data (A₀ := A₀) (B₀ := B₀) hm hn hT
  refine card_le_of_spacing (by omega) hA hinj (fun z hz z' hz' => ?_)
  have hx : ((2 : ℤ)) ∣ ((z.1 : ℤ) - (z'.1 : ℤ)) := by
    have hmod : Nat.ModEq 2 z.1 z'.1 := hparX z hz z' hz'
    exact dvd_sub_comm.1 (Nat.modEq_iff_dvd.1 hmod)
  have hy : ((2 : ℤ)) ∣ ((z'.2.1 : ℤ) - (z.2.1 : ℤ)) := by
    have hmod : Nat.ModEq 2 z'.2.1 z.2.1 := hparY z' hz' z hz
    exact dvd_sub_comm.1 (Nat.modEq_iff_dvd.1 hmod)
  have hmn : (m : ℤ) * ((z.1 : ℤ) - (z'.1 : ℤ)) = (n : ℤ) * ((z'.2.1 : ℤ) - (z.2.1 : ℤ)) := by
    have := hw z hz z' hz'
    linarith
  exact two_mul_dvd_of_weight_eq hn hPQ hρ hx hy hmn

variable [CharZero 𝕜]

theorem cond3_of_class_overflow_fam (cA cB : 𝕜) {k ℓ A B u v : ℕ} (hA : 0 < A) (hB : 0 < B)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card) :
    ∃ g : ℕ × ℕ × ℕ → 𝕜, (∃ p ∈ Sset, g p ≠ 0) ∧
      (∀ a b, (shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b).natDegree ≤ 3) ∧
      (∃ a < A, ∃ b < B, shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b ≠ 0) ∧
      Cond3 (fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b)
        cA cB k ℓ A B 3 1 1 := by
  classical
  obtain ⟨g, hrel, p, hpS, hgp⟩ :=
    exists_grid_relation_colC (cA := cA) (cB := cB) k ℓ u v hu hv hcard
  refine ⟨g, ⟨p, hpS, hgp⟩, ?_, ?_, ?_⟩
  · intro a b
    refine shift_natDegree_le (fun a' b' => ?_) _ _ _ _ _ _
    have := natDegree_famOf_lt (w := 4) (by norm_num) Sset g hr a' b'
    omega
  · by_contra hcon
    refine famOf_ne_zero hpS hgp
      (ne_zero_of_centred (c := ctr k) (c' := ctr ℓ) (hbox p hpS).1 (hbox p hpS).2 fun a b => ?_)
    by_cases hab : a < A ∧ b < B
    · by_contra hne
      exact hcon ⟨a, hab.1, b, hab.2, hne⟩
    · exact shift_out_of_range _ _ _ hab
  · rw [cond3_three_iff _ cA cB k ℓ A B hA hB]
    intro i hi j hj
    rw [shift_centred, eval_shift_famOf Sset g hbox, ← hrel i hi j hj]
    exact Finset.sum_congr rfl fun q _ => by simp only [colC]

lemma supp_shift_famOf {Sset : Finset (ℕ × ℕ × ℕ)} {g : ℕ × ℕ × ℕ → 𝕜} {A B : ℕ} {t₁ t₂ : 𝕜}
    {a b r : ℕ} (hne : (shift (famOf Sset g) t₁ t₂ A B a b).coeff r ≠ 0) :
    ∃ c ∈ Sset, a ≤ c.1 ∧ b ≤ c.2.1 ∧ r = c.2.2 ∧ g c ≠ 0 := by
  classical
  obtain ⟨a', b', _, _, hle1, hle2, hne'⟩ := shift_support hne
  refine ⟨(a', b', r), ?_, hle1, hle2, rfl, ?_⟩
  · by_contra hmem
    exact hne' (coeff_famOf_eq_zero Sset g hmem)
  · by_contra hz
    refine hne' ?_
    by_cases hmem : (a', b', r) ∈ Sset
    · rw [coeff_famOf Sset g hmem]
      exact hz
    · exact coeff_famOf_eq_zero Sset g hmem

lemma coeff_shift_famOf_max {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Sset : Finset (ℕ × ℕ × ℕ)} {g : ℕ × ℕ × ℕ → 𝕜} {A B : ℕ} (t₁ t₂ : 𝕜)
    (hbox : ∀ q ∈ Sset, q.1 < A ∧ q.2.1 < B)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ Sset) (hg : g c ≠ 0)
    (hmax : ∀ q ∈ Sset, g q ≠ 0 → expo k ℓ m n 3 q ≤ expo k ℓ m n 3 c) :
    (shift (famOf Sset g) t₁ t₂ A B c.1 c.2.1).coeff c.2.2 ≠ 0 := by
  classical
  rw [shift_coeff_diag _ t₁ t₂ (hbox c hc).1 (hbox c hc).2 ?_]
  · rw [coeff_famOf Sset g (by simpa using hc)]
    exact hg
  · intro a b _ _ hge1 hge2 hab
    by_contra hz
    have hmem : (a, b, c.2.2) ∈ Sset := by
      by_contra hmem
      exact hz (coeff_famOf_eq_zero Sset g hmem)
    have hgz : g (a, b, c.2.2) ≠ 0 := by
      rw [coeff_famOf Sset g hmem] at hz
      exact hz
    have h1 := hmax (a, b, c.2.2) hmem hgz
    have h2 : expo k ℓ m n 3 (c.1, c.2.1, c.2.2) ≤ expo k ℓ m n 3 (a, b, c.2.2) :=
      expo_mono k ℓ m n 3 hge1 hge2
    have h3 : expo k ℓ m n 3 (a, b, c.2.2) = expo k ℓ m n 3 (c.1, c.2.1, c.2.2) := by
      have : expo k ℓ m n 3 (c.1, c.2.1, c.2.2) = expo k ℓ m n 3 c := by
        congr 1
      omega
    obtain ⟨he1, he2⟩ := expo_eq_imp hm hn hge1 hge2 h3.symm
    exact hab (by rw [he1, he2])

theorem two_mul_le_max_of_row {k ℓ m n P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) {E r B₀ : ℕ}
    {F : Finset (ℕ × ℕ × ℕ)}
    (hF : ∀ z ∈ F, (z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E)
    (hparX : ∀ z ∈ F, ∀ z' ∈ F, z.1 % 2 = z'.1 % 2)
    (hparY : ∀ z ∈ F, ∀ z' ∈ F, z.2.1 % 2 = z'.2.1 % 2)
    {z₀ : ℕ × ℕ × ℕ} (hz₀ : z₀ ∈ F) (hmax : ∀ z ∈ F, z.1 ≤ z₀.1) :
    2 * P * (F.card - 1) ≤ z₀.1 := by
  have h := slice_card_le_sub_parity2 (A₀ := z₀.1 + 1) (B₀ := B₀) (P := P) (Q := Q)
    hm hn hPQ hρ (T := F) (E := E) (r := r)
    (fun z hz => ⟨⟨by have := hmax z hz; omega, (hF z hz).1.1, (hF z hz).1.2⟩, (hF z hz).2⟩)
    hparX hparY
  have h' : F.card ≤ z₀.1 / (2 * P) + 1 := by
    have he : z₀.1 + 1 - 1 = z₀.1 := by omega
    rwa [he] at h
  have h1 : F.card - 1 ≤ z₀.1 / (2 * P) := Nat.sub_le_iff_le_add.2 h'
  calc 2 * P * (F.card - 1) ≤ 2 * P * (z₀.1 / (2 * P)) := Nat.mul_le_mul_left _ h1
    _ = z₀.1 / (2 * P) * (2 * P) := by ring
    _ ≤ z₀.1 := Nat.div_mul_le_self _ _

theorem exclusion_wt [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v P Q : ℕ} (hAk : A₀ ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (f.natDegree : ℤ) * P = (g.natDegree : ℤ) * Q)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hmn : f.natDegree ≠ g.natDegree)
    {dom : ℕ × ℕ × ℕ → Prop} {R : ℕ → ℕ → 𝕜[X]}
    (hRdeg : ∀ a b, (R a b).natDegree ≤ 3)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ 3 1 1)
    (hsupp : ∀ a b r, (R a b).coeff r ≠ 0 →
      ∃ c ∈ Sset, a ≤ c.1 ∧ b ≤ c.2.1 ∧ r = c.2.2 ∧ dom c)
    (hcstar : ∃ c ∈ Sset, (R c.1 c.2.1).coeff c.2.2 ≠ 0 ∧
      ∀ q ∈ Sset, dom q → expo k ℓ f.natDegree g.natDegree 3 q
        ≤ expo k ℓ f.natDegree g.natDegree 3 c)
    (hwt : ∀ p ∈ Sset, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 → i + j ≤ p.2.2 + s →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p) :
    False := by
  classical
  obtain ⟨a₁, ha₁, b₁, hb₁, hRne⟩ := hRne
  obtain ⟨cs, hcsS, hcsne, hcsmax⟩ := hcstar

  have hbox' : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  have hmemq : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < 3 + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree),
      hmemq _ _ _ (by have := hRdeg a₁ b₁; omega) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := f.natDegree) (n := g.natDegree) (w := 3) R hex
  have hmax : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree 3 (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne

  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree 3 p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < 3 + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree 3 p = E₀) := by
    intro p
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 h1
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
      exact ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1, Finset.mem_range.1 hy2⟩, h2⟩
    · rintro ⟨⟨hx, hy1, hy2⟩, h2⟩
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx,
        Finset.mem_product.2 ⟨Finset.mem_range.2 hy1, Finset.mem_range.2 hy2⟩⟩, h2⟩
  have hGmem : ∀ p ∈ G, p.2.2 ≤ 3 ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ f.natDegree g.natDegree 3 p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree 3 (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < 3 + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩

  have hcsE : expo k ℓ f.natDegree g.natDegree 3 cs ≤ E₀ := by
    exact hmax cs.1 cs.2.1 cs.2.2 (by have := hr3 cs hcsS; omega) hcsne
  have hGS : ∀ z ∈ G, z ∈ Sset := by
    rintro ⟨za, zb, zr⟩ hz
    obtain ⟨hzr, hzne, hzE⟩ := hGmem _ hz
    obtain ⟨c, hcS, h1, h2, h3, hdc⟩ := hsupp za zb zr hzne
    have hzc : expo k ℓ f.natDegree g.natDegree 3 (za, zb, zr)
        ≤ expo k ℓ f.natDegree g.natDegree 3 c := by
      have h := expo_mono k ℓ f.natDegree g.natDegree 3 (r := zr) h1 h2
      rwa [show (c.1, c.2.1, zr) = c by rw [h3]] at h
    have hce : expo k ℓ f.natDegree g.natDegree 3 c
        = expo k ℓ f.natDegree g.natDegree 3 (za, zb, zr) := by
      have h4 := hcsmax c hcS hdc
      omega
    obtain ⟨he1, he2⟩ := expo_eq_imp (k := k) (ℓ := ℓ) (w := 3) hf hg h1 h2
      (by rw [← hce]; rw [show (c.1, c.2.1, zr) = c by rw [h3]])
    have hzc2 : (za, zb, zr) = c := by rw [he1, he2, h3]
    rw [hzc2]; exact hcS

  obtain ⟨p₁, hp₁, hp₁max⟩ := Finset.exists_max_image G (fun p => p.2.2) ⟨q₀, hq₀G⟩
  set F := G.filter (fun p => p.2.2 = p₁.2.2) with hFdef
  have hFmem : ∀ z : ℕ × ℕ × ℕ, z ∈ F ↔ z ∈ G ∧ z.2.2 = p₁.2.2 := by
    intro z; rw [hFdef, Finset.mem_filter]
  have hFne : F.Nonempty := ⟨p₁, (hFmem p₁).2 ⟨hp₁, rfl⟩⟩
  obtain ⟨p₂, hp₂F, hp₂max⟩ := Finset.exists_max_image F (fun p => p.1) hFne
  have hp₂G : p₂ ∈ G := ((hFmem p₂).1 hp₂F).1
  have hp₂r : p₂.2.2 = p₁.2.2 := ((hFmem p₂).1 hp₂F).2

  have hspace : 2 * P * (F.card - 1) ≤ p₂.1 := by
    refine two_mul_le_max_of_row (k := k) (ℓ := ℓ) (E := E₀) (r := p₁.2.2) (B₀ := B₀)
      hf hg hPQ hPQρ ?_ ?_ ?_ hp₂F hp₂max
    · intro z hz
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      exact ⟨⟨hGB z hzG, (hGmem z hzG).1⟩, hzr, (hGmem z hzG).2.2⟩
    · intro z hz z' hz'
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      obtain ⟨hz'G, hz'r⟩ := (hFmem z').1 hz'
      have e1 := hu z (hGS z hzG)
      have e2 := hu z' (hGS z' hz'G)
      rw [hzr] at e1; rw [hz'r] at e2
      omega
    · intro z hz z' hz'
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      obtain ⟨hz'G, hz'r⟩ := (hFmem z').1 hz'
      have e1 := hv z (hGS z hzG)
      have e2 := hv z' (hGS z' hz'G)
      rw [hzr] at e1; rw [hz'r] at e2
      omega
  have hFpos : 1 ≤ F.card := Finset.card_pos.2 hFne

  have hBcol : ∀ p ∈ G, ∀ j : ℕ, p.2.1 + j * (3 + 1 - 1) < widths B₀ 3 1 j := by
    intro p hp j
    have h1 := hGB p hp
    simp only [widths]
    have h2 : j * (3 + 1) = j * 3 + j := by ring
    omega
  have hT := iterFamXY_cond3 (R := R) (cA := cA) hcB hAg hBg hRdeg
    (fun i => widths_step A₀ 3 1 i) (fun j => widths_step B₀ 3 1 j)
    hlast_three hlastY_three (by rw [widths_zero, widths_zero]; exact hT0)

  have hcutq : ∀ i j : ℕ, j ≤ p₁.2.2 → i + j + 1 ≤ p₁.2.2 + F.card →
      ((i * (3 + 1 - 1) * f.natDegree + j * (3 + 1 - 1) * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p₂ := by
    intro i j hj hij
    have heq : ((i * (3 + 1 - 1) * f.natDegree + j * (3 + 1 - 1) * g.natDegree : ℕ) : ℤ)
        = ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ) := by norm_num
    rw [heq]
    exact hwt p₂ (hGS p₂ hp₂G) (F.card - 1) hspace i j (by omega) (by omega)
  have hcard₀ : (G.filter (fun p => p.2.2 = p₁.2.2)).card ≤ F.card := by rw [hFdef]
  have hinjG := hinj_of_expo (𝕜 := 𝕜) hAg hf hg
    (fun p hp => lt_of_lt_of_le (hGA p hp) hAk) (fun p hp => (hGmem p hp).2.2)
    (fun p hp => (hGmem p hp).1)
  have hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      ∀ q ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := fun p hp q hq h =>
    hinjG p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 h
  have hm0 : ((f.natDegree : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρne : (g.natDegree : 𝕜) / (f.natDegree : 𝕜) - 1 ≠ 0 := by
    intro h
    have h' : (g.natDegree : 𝕜) / (f.natDegree : 𝕜) = 1 := eq_of_sub_eq_zero h
    field_simp at h'
    exact hmn (Nat.cast_injective h').symm
  exact exclusion_of_tower hf hg hcA hcB (by norm_num) hRdeg le_rfl le_rfl (by norm_num)
    (by norm_num) hlone hT hmax hG hGmem (hAcol_widths hGA) hBcol hp₂G
    hcutq hρne
    (hlin_of_level (𝕜 := 𝕜) (E₀ := E₀) hAg hBg hf hg
      (ρ := (g.natDegree : 𝕜) / (f.natDegree : 𝕜))
      (κ := ((E₀ : 𝕜) - 3 * ((g.natDegree : 𝕜) - 1 + k * f.natDegree)) / (f.natDegree : 𝕜))
      (by field_simp) (by push_cast; field_simp)
      (fun p hp => (hGmem p hp).1) (fun p hp => (hGmem p hp).2.2))
    hp₁max hcard₀ hinj₀ hp₂G hp₂r

theorem no_relation_three_wt [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v P Q : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (f.natDegree : ℤ) * P = (g.natDegree : ℤ) * Q)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hwt : ∀ p ∈ Sset, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 → i + j ≤ p.2.2 + s →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p) :
    False := by
  classical
  obtain ⟨gc, ⟨pS, hpS, hgpS⟩, hRdeg, hRne, hT0⟩ :=
    cond3_of_class_overflow_fam cA cB hA₀ hB₀ Sset hbox hr3 hu hv hcard
  have hdomne : (Sset.filter (fun q => gc q ≠ 0)).Nonempty :=
    ⟨pS, Finset.mem_filter.2 ⟨hpS, hgpS⟩⟩
  obtain ⟨cs, hcsmem, hcsmax⟩ := Finset.exists_max_image (Sset.filter (fun q => gc q ≠ 0))
    (fun q => expo k ℓ f.natDegree g.natDegree 3 q) hdomne
  obtain ⟨hcsS, hcsg⟩ := Finset.mem_filter.1 hcsmem
  exact exclusion_wt hf hg hcA hcB hAg hBg hlone hAk hPQ hPQρ Sset hbox hr3 hu hv hmn
    (dom := fun c => gc c ≠ 0) hRdeg hRne hT0
    (fun a b r hne => supp_shift_famOf hne)
    ⟨cs, hcsS, coeff_shift_famOf_max hf hg _ _ hbox hcsS hcsg
      (fun q hq hgq => hcsmax q (Finset.mem_filter.2 ⟨hq, hgq⟩)),
     fun q hq hgq => hcsmax q (Finset.mem_filter.2 ⟨hq, hgq⟩)⟩
    hwt

theorem hwt_of_cutMons {k ℓ m n Na Nb P : ℕ} {α ρ : ℝ} {T : Fin 4 → ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hP : 0 < P) (hαdef : α = 1 + 3 / (2 * (P : ℝ)))
    (hρdef : ρ = (n : ℝ) / m)
    (hTle : ∀ r : Fin 4, T r ≤ ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ) :
    ∀ pt ∈ cutMons α ρ T Na Nb, ∀ s : ℕ, 2 * P * s ≤ pt.1 → ∀ i j : ℕ, j ≤ pt.2.2 →
      i + j ≤ pt.2.2 + s →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 pt := by
  intro pt hpt s hs i j hj hij
  obtain ⟨r, hrval, hcut⟩ := mem_cutMons_cut hpt
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP

  obtain ⟨d, hd⟩ : ∃ d, pt.2.2 = j + d := ⟨pt.2.2 - j, by omega⟩
  have hid : i ≤ d + s := by omega
  have hexp : i * 3 * m + j * 3 * n ≤ s * 3 * m + pt.2.2 * 3 * n := by
    have h1 : i * (3 * m) ≤ (d + s) * (3 * m) := Nat.mul_le_mul_right _ hid
    have h2 : (d + s) * (3 * m) = d * (3 * m) + s * (3 * m) := by ring
    have h3 : d * (3 * m) ≤ d * (3 * n) := Nat.mul_le_mul_left _ (by omega)
    have h4 : d * (3 * n) + j * (3 * n) = pt.2.2 * (3 * n) := by rw [hd]; ring
    have e1 : i * 3 * m = i * (3 * m) := by ring
    have e2 : j * 3 * n = j * (3 * n) := by ring
    have e3 : s * 3 * m = s * (3 * m) := by ring
    have e4 : pt.2.2 * 3 * n = pt.2.2 * (3 * n) := by ring
    omega

  have hcut' : α * pt.1 + ρ * pt.2.1
      < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ := by
    have := hTle r
    rw [hrval] at this
    linarith

  have hsR : (2 * (P : ℝ) * s) ≤ (pt.1 : ℝ) := by
    have : ((2 * P * s : ℕ) : ℝ) ≤ ((pt.1 : ℕ) : ℝ) := by exact_mod_cast hs
    push_cast at this; linarith
  have hαa : (pt.1 : ℝ) + 3 * s ≤ α * pt.1 := by
    have hc : (0 : ℝ) < 3 / (2 * (P : ℝ)) := by positivity
    have h1 : (3 / (2 * (P : ℝ))) * (2 * (P : ℝ) * s) ≤ (3 / (2 * (P : ℝ))) * pt.1 :=
      mul_le_mul_of_nonneg_left hsR hc.le
    have h2 : (3 / (2 * (P : ℝ))) * (2 * (P : ℝ) * s) = 3 * s := by
      field_simp
    rw [hαdef]
    nlinarith [h1, h2]
  have hmρ : (m : ℝ) * ρ = n := by rw [hρdef]; field_simp
  have hkey : (m : ℝ) * pt.1 + (n : ℝ) * pt.2.1 + 3 * (s : ℝ) * m + 3 * (pt.2.2 : ℝ) * n
      < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) := by
    have h := mul_lt_mul_of_pos_left hcut' hmR
    have e1 : (m : ℝ) * (((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ)
        = ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) - 3 * (pt.2.2 : ℝ) * ((m : ℝ) * ρ) := by
      field_simp
    rw [e1, hmρ] at h
    nlinarith [mul_le_mul_of_nonneg_left hαa hmR.le, hmρ]

  have hZ : ((m * pt.1 + n * pt.2.1 + s * 3 * m + pt.2.2 * 3 * n : ℕ) : ℤ)
      < DmR k ℓ m n pt.2.2 := by
    have : ((m * pt.1 + n * pt.2.1 + s * 3 * m + pt.2.2 * 3 * n : ℕ) : ℝ)
        < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hpteta : pt = (pt.1, pt.2.1, pt.2.2) := rfl
  rw [hpteta, slack_three]
  have hexpZ : ((i * 3 * m + j * 3 * n : ℕ) : ℤ) ≤ ((s * 3 * m + pt.2.2 * 3 * n : ℕ) : ℤ) := by
    exact_mod_cast hexp
  push_cast at hZ hexpZ ⊢
  linarith

theorem excluded_of_cut_count_wt [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb P Q : ℕ} (hNa : 0 < Na) (hNb : 0 < Nb) (hAk : Na ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (f.natDegree : ℤ) * P = (g.natDegree : ℤ) * Q)
    (hgt : k * ℓ < (cutMons α ρ T Na Nb).card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hwt : ∀ p ∈ cutMons α ρ T Na Nb, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 →
      i + j ≤ p.2.2 + s →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p) :
    False := by
  classical
  obtain ⟨u, hu2, v, hv2, hcard⟩ := exists_overflow_class (k' := k) (ℓ' := ℓ) hgt
  have hu' : u % 2 = u := Nat.mod_eq_of_lt (Finset.mem_range.1 hu2)
  have hv' : v % 2 = v := Nat.mod_eq_of_lt (Finset.mem_range.1 hv2)
  refine no_relation_three_wt hf hg hcA hcB hAg hBg hlone hNa hNb hAk hPQ hPQρ
    ((cutMons α ρ T Na Nb).filter fun p => clsX k p = u ∧ clsY ℓ p = v)
    ?_ ?_ ?_ ?_ hcard hmn ?_
  · intro p hp
    have h := mem_cutMons (Finset.mem_filter.1 hp).1
    exact ⟨h.1, h.2.1⟩
  · intro p hp
    exact (mem_cutMons (Finset.mem_filter.1 hp).1).2.2
  · intro p hp
    rw [hu']
    exact (Finset.mem_filter.1 hp).2.1
  · intro p hp
    rw [hv']
    exact (Finset.mem_filter.1 hp).2.2
  · intro p hp
    exact hwt p (Finset.mem_filter.1 hp).1

theorem excluded_of_108_wt [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    {Na Nb : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb)
    (hNa0 : 0 < Na) (hNb0 : 0 < Nb) (hAk : Na ≤ k)
    (hcop : Nat.Coprime pn qn)
    (hPQρ : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    (hmn : f.natDegree ≠ g.natDegree)
    (hwt : ∀ pt ∈ cutMons α ρ T Na Nb, ∀ s : ℕ, 2 * pn * s ≤ pt.1 → ∀ i j : ℕ, j ≤ pt.2.2 →
      i + j ≤ pt.2.2 + s →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 pt) :
    False := by
  have hppos : 0 < pn := by omega
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hk108 : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12 : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast nine_of_108 hp2 hqp hl108
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have hmul : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12 hρpos.le
    linarith
  exact excluded_of_cut_count_wt hf hg hcA hcB hAg hBg hlone hNa0 hNb0 hAk hcop hPQρ
    (kl_lt_card_cutMons_of_pos hpR hqR hkR hρdef hαdef hk3 hl12 hkρ h9 hT hTpos hNa hNb)
    hmn hwt

theorem excluded_of_cond1_all [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)

    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False := by
  classical
  set m := f.natDegree with hmdef
  set n := g.natDegree with hndef
  have hm : 1 ≤ m := hf
  have hn : 1 ≤ n := hg
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega

  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  set α : ℝ := 1 + 3 / (2 * (pn : ℝ)) with hαdef
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by
    rw [hαdef]; have : (0 : ℝ) < 3 / (2 * pn) := by positivity
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]

  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108

  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ with hTdef
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU

  have hNa : ∀ r, ⌈T r / α⌉₊ ≤ k := by
    intro r
    refine Nat.ceil_le.2 ?_
    rcases le_or_gt (T r) 0 with h | h
    · have : T r / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hαpos.le
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      calc T r / α ≤ 0 := by assumption
        _ ≤ (k : ℝ) := this
    · have hle : T r / α ≤ T r := by
        rw [div_le_iff₀ hαpos]; nlinarith [h, hα1]
      exact le_trans hle (hTb r).1

  have hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ ℓ := by
    intro r
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hρpos]
    have := (hTb r).2
    rw [hTdef]
    simpa [mul_comm] using this

  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]

  have hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  refine excluded_of_108_wt (Na := k) (Nb := ℓ) hf hg hcA hcB hAg hBg hlone
    hp2 hq1 hqp hl108 hlk hρdef hαdef hkρ hT hNa hNb hkpos (by omega) le_rfl
    hcop hrho (by omega) ?_
  exact hwt_of_cutMons (by omega) (le_of_lt hmn) hppos hαdef hρmn (fun r => le_rfl)

end JSP773.DPar
end
end

/- DGen31 -/
section
noncomputable section

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

def TowerExcl3 (cA cB : 𝕜) (k ℓ Ag Bg m n A₀ B₀ s₀ : ℕ) : Prop :=
  ∀ (R : ℕ → ℕ → 𝕜[X]), (∀ a b, (R a b).natDegree ≤ 3) →
    (∀ i j, Cond3 (iterFamXY R Ag Bg 3 1 (widths A₀ 3 1) (widths B₀ 3 1) i j) cA cB k ℓ
      (widths A₀ 3 1 i) (widths B₀ 3 1 j) 3 1 1) →
    ∀ (E₀ : ℕ) (G : Finset (ℕ × ℕ × ℕ)) (r₀ : ℕ),
    (∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 → expo k ℓ m n 3 (a, b, r) ≤ E₀) →
    (∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 → expo k ℓ m n 3 (a, b, r) = E₀ → (a, b, r) ∈ G) →
    (∀ p ∈ G, p.2.2 ≤ 3 ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n 3 p = E₀) →
    (∀ p ∈ G, ∀ i', p.1 + i' * (3 + 1 - 1) < widths A₀ 3 1 i') →
    (∀ p ∈ G, ∀ j', p.2.1 + j' * (3 + 1 - 1) < widths B₀ 3 1 j') →
    ∀ p₀ ∈ G,
    (∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ((i * (3 + 1 - 1) * m + j * (3 + 1 - 1) * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 p₀) →
    ∀ κ ρ : 𝕜, ρ - 1 ≠ 0 →
    (∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜)) →
    (∀ p ∈ G, p.2.2 ≤ r₀) →
    (G.filter (fun p => p.2.2 = r₀)).card ≤ s₀ →
    (∀ p ∈ G.filter (fun p => p.2.2 = r₀), ∀ q ∈ G.filter (fun p => p.2.2 = r₀),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) →
    ∀ p₁ ∈ G, p₁.2.2 = r₀ → False

def TowerExclAll (cA cB : 𝕜) (k ℓ Ag Bg m n : ℕ) : Prop :=
  ∀ A₀ B₀ s₀, TowerExcl3 cA cB k ℓ Ag Bg m n A₀ B₀ s₀

theorem towerExcl_three {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    : TowerExclAll cA cB k ℓ Ag Bg f.natDegree g.natDegree := by
  intro A₀ B₀ s₀ R hR hT E₀ G r₀ hmax hG hGmem hA hB p₀ hp₀ hcut κ ρ hρ hlin hle₀ hcard₀ hinj₀ p₁ hp₁ hp₁r
  exact exclusion_of_tower hf hg hcA hcB (by norm_num) hR le_rfl le_rfl (by norm_num)
    (by norm_num) hlone hT hmax hG hGmem hA hB hp₀ hcut hρ hlin hle₀ hcard₀ hinj₀ hp₁ hp₁r

theorem no_relation_three_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : m ≠ n)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ m n 3 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  obtain ⟨R, hRdeg, ⟨a₁, ha₁, b₁, hb₁, hRne⟩, hT0, hsupp⟩ :=
    cond3_of_class_overflow cA cB hA₀ hB₀ Sset hbox hr3 hu hv hcard
  have hR : ∀ a b, (R a b).natDegree ≤ 3 := hRdeg

  have hbox' : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  have hmemq : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < 3 + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree),
      hmemq _ _ _ (by have := hRdeg a₁ b₁; omega) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := m) (n := n) (w := 3) R hex
  have hmax : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ m n 3 (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne

  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n 3 p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < 3 + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n 3 p = E₀) := by
    intro p
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 h1
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
      exact ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1, Finset.mem_range.1 hy2⟩, h2⟩
    · rintro ⟨⟨hx, hy1, hy2⟩, h2⟩
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx,
        Finset.mem_product.2 ⟨Finset.mem_range.2 hy1, Finset.mem_range.2 hy2⟩⟩, h2⟩
  have hGmem : ∀ p ∈ G, p.2.2 ≤ 3 ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ m n 3 p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ m n 3 (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < 3 + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩

  obtain ⟨p₁, hp₁, hp₁max⟩ := Finset.exists_max_image G (fun p => p.2.2) ⟨q₀, hq₀G⟩
  have hBcol : ∀ p ∈ G, ∀ j : ℕ, p.2.1 + j * (3 + 1 - 1) < widths B₀ 3 1 j := by
    intro p hp j
    have h1 := hGB p hp
    simp only [widths]
    have h2 : j * (3 + 1) = j * 3 + j := by ring
    omega

  have hT := iterFamXY_cond3 (R := R) (cA := cA) hcB hAg hBg hR
    (fun i => widths_step A₀ 3 1 i) (fun j => widths_step B₀ 3 1 j)
    hlast_three hlastY_three (by rw [widths_zero, widths_zero]; exact hT0)

  have hcutq : ∀ i j : ℕ, j ≤ p₁.2.2 → i + j + 1 ≤ p₁.2.2 + s₀ →
      ((i * (3 + 1 - 1) * m + j * (3 + 1 - 1) * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 q₀ := by
    intro i j hj hij
    obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp p₁.1 p₁.2.1 p₁.2.2 (hGmem p₁ hp₁).2.1
    have hs := slack_anti k ℓ m n 3 1 1 (r := p₁.2.2) h1 h2
    have hp' : (p.1, p.2.1, p₁.2.2) = p := by rw [h3]
    rw [hp'] at hs
    have hlev : slack k ℓ m n 3 1 1 p₁
        = slack k ℓ m n 3 1 1 q₀ :=
      slack_eq_of_level hm hn (by norm_num) (by norm_num)
        (hGmem p₁ hp₁).1 (hGmem q₀ hq₀G).1
        (by rw [(hGmem p₁ hp₁).2.2, (hGmem q₀ hq₀G).2.2])
    have hjp : j ≤ p.2.2 := h3 ▸ hj
    have hijp : i + j + 1 ≤ p.2.2 + s₀ := h3 ▸ hij
    have hlt := hcut p hpS i j hjp hijp
    have heq : ((i * (3 + 1 - 1) * m + j * (3 + 1 - 1) * n : ℕ) : ℤ)
        = ((i * 3 * m + j * 3 * n : ℕ) : ℤ) := by norm_num
    rw [heq, ← hlev]
    exact lt_of_lt_of_le hlt hs

  have hcard₀ : (G.filter (fun p => p.2.2 = p₁.2.2)).card ≤ s₀ := by
    refine le_trans (Finset.card_le_card ?_) (hslice E₀ p₁.2.2)
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨⟨h1, h2, h3⟩, _, h5⟩ := (hGiff q).1 hq.1
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 h1,
      Finset.mem_product.2 ⟨Finset.mem_range.2 h2, Finset.mem_range.2 h3⟩⟩, hq.2, h5⟩
  have hinjG := hinj_of_expo (𝕜 := 𝕜) hAg hm hn
    (fun p hp => lt_of_lt_of_le (hGA p hp) hAk) (fun p hp => (hGmem p hp).2.2)
    (fun p hp => (hGmem p hp).1)
  have hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = p₁.2.2), ∀ q ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := fun p hp q hq h =>
    hinjG p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 h

  have hm0 : ((m : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρne : (n : 𝕜) / (m : 𝕜) - 1 ≠ 0 := by
    intro h
    have h' : (n : 𝕜) / (m : 𝕜) = 1 := eq_of_sub_eq_zero h
    field_simp at h'
    exact hmn (Nat.cast_injective h').symm
  exact hexcl A₀ B₀ s₀ R hR hT E₀ G p₁.2.2 hmax hG hGmem (hAcol_widths hGA) hBcol q₀ hq₀G
    hcutq _ ((n : 𝕜) / (m : 𝕜)) hρne
    (hlin_of_level (𝕜 := 𝕜) (E₀ := E₀) hAg hBg hm hn
      (ρ := (n : 𝕜) / (m : 𝕜))
      (κ := ((E₀ : 𝕜) - 3 * ((n : 𝕜) - 1 + k * m)) / (m : 𝕜))
      (by field_simp) (by push_cast; field_simp)
      (fun p hp => (hGmem p hp).1) (fun p hp => (hGmem p hp).2.2))
    hp₁max hcard₀ hinj₀ p₁ hp₁ rfl

end JSP773.DSec1
end
end

/- DGen31b -/
section
noncomputable section

namespace JSP773.DSec1

open Finset Polynomial JSP773.DFinal JSP773.DThm JSP773.DClip

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem excluded_of_cut_count_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb s₀ : ℕ} (hNa : 0 < Na) (hNb : 0 < Nb) (hAk : Na ≤ k)
    (hgt : k * ℓ < (cutMons α ρ T Na Nb).card)
    (hmn : m ≠ n)
    (hslice : ∀ E r : ℕ, ((range Na ×ˢ (range Nb ×ˢ range (3 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ m n 3 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  obtain ⟨u, hu2, v, hv2, hcard⟩ := exists_overflow_class (k' := k) (ℓ' := ℓ) hgt
  have hu' : u % 2 = u := Nat.mod_eq_of_lt (Finset.mem_range.1 hu2)
  have hv' : v % 2 = v := Nat.mod_eq_of_lt (Finset.mem_range.1 hv2)
  refine no_relation_three_gen hm hn hcA hcB hAg hBg hNa hNb hAk
    ((cutMons α ρ T Na Nb).filter fun p => clsX k p = u ∧ clsY ℓ p = v)
    ?_ ?_ ?_ ?_ hcard hmn hslice ?_ hexcl
  · intro p hp
    have h := mem_cutMons (Finset.mem_filter.1 hp).1
    exact ⟨h.1, h.2.1⟩
  · intro p hp
    exact (mem_cutMons (Finset.mem_filter.1 hp).1).2.2
  · intro p hp
    rw [hu']
    exact (Finset.mem_filter.1 hp).2.1
  · intro p hp
    rw [hv']
    exact (Finset.mem_filter.1 hp).2.2
  · intro p hp
    exact hcut p (Finset.mem_filter.1 hp).1

theorem excluded_of_108_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    {Na Nb s₀ : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb)
    (hNa0 : 0 < Na) (hNb0 : 0 < Nb) (hAk : Na ≤ k)
    (hmn : m ≠ n)
    (hslice : ∀ E r : ℕ, ((range Na ×ˢ (range Nb ×ˢ range (3 + 1))).filter
        (fun pt => pt.2.2 = r ∧ expo k ℓ m n 3 pt = E)).card ≤ s₀)
    (hcut : ∀ pt ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 pt)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  have hppos : 0 < pn := by omega
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hk108 : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12 : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast nine_of_108 hp2 hqp hl108
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have hmul : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12 hρpos.le
    linarith
  exact excluded_of_cut_count_gen (s₀ := s₀) hm hn hcA hcB hAg hBg hNa0 hNb0 hAk
    (kl_lt_card_cutMons_of_pos hpR hqR hkR hρdef hαdef hk3 hl12 hkρ h9 hT hTpos hNa hNb)
    hmn hslice hcut hexcl

theorem excluded_of_108_all_k_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hlong : (k - 1) * n < k * m)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega

  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]
      nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this

  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
    have h1 : (1 : ℕ) ≤ k := by omega
    push_cast [Nat.cast_sub h1]; ring
  have hlongZ : ((k : ℤ) - 1) * n < (k : ℤ) * m := by
    have : ((k - 1 : ℕ) : ℤ) * n < (k : ℤ) * m := by exact_mod_cast hlong
    rwa [hk1] at this
  have key2 : ((k : ℤ) - 1) * pn < (k : ℤ) * qn := by
    have e1 : (k : ℤ) * ((m : ℤ) * pn) = (k : ℤ) * ((n : ℤ) * qn) := by rw [hrho]
    have h1 : (((k : ℤ) - 1) * n) * pn < ((k : ℤ) * m) * pn :=
      mul_lt_mul_of_pos_right hlongZ hpZ
    have key : (((k : ℤ) - 1) * pn) * n < ((k : ℤ) * qn) * n := by nlinarith [h1, e1]
    nlinarith [key, hnZ]

  have hkp : k < pn := by
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hmul : (k : ℤ) * qn ≤ (k : ℤ) * ((pn : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0
    have : (k : ℤ) < pn := by nlinarith [key2, hmul]
    exact_mod_cast this

  have hkρZ : (pn : ℤ) * ((ℓ : ℤ) - 12) ≤ (k : ℤ) * qn := by
    have hlkZ : (ℓ : ℤ) - 12 ≤ (k : ℤ) - 1 := by
      have : (ℓ : ℤ) ≤ (k : ℤ) := by exact_mod_cast hlk
      linarith
    nlinarith [key2, hpZ, hlkZ]

  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  set α : ℝ := 1 + 3 / (2 * (pn : ℝ)) with hαdef
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by rw [hαdef]; have : (0:ℝ) < 3 / (2 * pn) := by positivity
                               linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_le_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 12) ≤ (k : ℝ) * (qn : ℝ) := by exact_mod_cast hkρZ
    linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]
  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ with hTdef
  set Nb : ℕ := (Finset.univ.sup fun r : Fin 4 => ⌈T r / ρ⌉₊) + 1 with hNbdef
  have hNb0 : 0 < Nb := by rw [hNbdef]; omega
  have hNbge : ∀ r : Fin 4, T r ≤ ρ * Nb := by
    intro r
    have hceil : ⌈T r / ρ⌉₊ ≤ Nb := by
      refine le_trans (Finset.le_sup (f := fun r : Fin 4 => ⌈T r / ρ⌉₊) (Finset.mem_univ r)) ?_
      rw [hNbdef]; omega
    calc T r ≤ ρ * (⌈T r / ρ⌉₊ : ℝ) := le_mul_ceil hρpos
      _ ≤ ρ * (Nb : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hρpos.le
          exact_mod_cast hceil

  have hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  have hk108 : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12 : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hkR : (0 : ℝ) < (k : ℝ) := by linarith
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12 hρpos.le
    linarith
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast nine_of_108 hp2 hqp hl108

  have hMc : (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) / 2 ≤ α * (k : ℝ) := by
    have h1 : ((ℓ : ℝ) - 12) * ρ ≤ (k : ℝ) := by linarith [hkρ]
    nlinarith
  have hgt : k * ℓ < (cutMons α ρ T k Nb).card := by
    refine kl_lt_card_cutMons_clip (p := (pn : ℝ)) (q := (qn : ℝ)) hpR hqR hkR hρdef hαdef
      hk3 hl12 ?_ h9 hT hTpos hkpos ?_ hNbge
    · linarith [hkρ]
    · exact_mod_cast hMc

  exact excluded_of_cut_count_gen (s₀ := 1) hm hn hcA hcB hAg hBg hkpos hNb0 le_rfl hgt
    (by omega)
    (fun E r => hslice_of_narrow (P := pn) (Q := qn) hm hn hppos hcop hrho (by omega) E r)
    (hcut_of_cutMons (by omega) (le_of_lt hmn) hα1 hρmn (fun r => le_rfl)) hexcl

theorem excluded_of_cond1_narrow_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)

    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)

    (hkp : k ≤ pn)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega

  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  set α : ℝ := 1 + 3 / (2 * (pn : ℝ)) with hαdef
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by
    rw [hαdef]; have : (0 : ℝ) < 3 / (2 * pn) := by positivity
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]

  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108

  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ with hTdef
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU

  have hNa : ∀ r, ⌈T r / α⌉₊ ≤ k := by
    intro r
    refine Nat.ceil_le.2 ?_
    rcases le_or_gt (T r) 0 with h | h
    · have : T r / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hαpos.le
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      calc T r / α ≤ 0 := by assumption
        _ ≤ (k : ℝ) := this
    · have hle : T r / α ≤ T r := by
        rw [div_le_iff₀ hαpos]; nlinarith [h, hα1]
      exact le_trans hle (hTb r).1

  have hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ ℓ := by
    intro r
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hρpos]
    have := (hTb r).2
    rw [hTdef]
    simpa [mul_comm] using this

  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]

  have hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  refine excluded_of_108_gen (s₀ := 1) (Na := k) (Nb := ℓ) hm hn hcA hcB hAg hBg
    hp2 hq1 hqp hl108 hlk hρdef hαdef hkρ hT hNa hNb hkpos (by omega) le_rfl
    (by omega) ?_ ?_ hexcl
  · exact fun E r => hslice_of_narrow (P := pn) (Q := qn) hm hn hppos hcop hrho hkp E r
  · exact hcut_of_cutMons (by omega) (le_of_lt hmn) hα1 hρmn (fun r => le_rfl)

theorem excluded_of_cond1_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hSpos : 12 * (((k - 1) / pn : ℕ) : ℝ) < 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    (hbig : 8 * α * ρ * ((k : ℝ) * (ℓ : ℝ))
      ≤ (2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (((k - 1) / pn : ℕ) : ℝ)) ^ 2)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by
    rw [hαdef]; have : (0 : ℝ) < 3 / (2 * pn) := by positivity
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]
  have hρ1 : (1 : ℝ) ≤ ρ := by
    rw [hρmn, le_div_iff₀ hmR]
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hmn
    linarith
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU

  set s₁ : ℕ := (k - 1) / pn with hs1def
  have hs1nn : (0 : ℝ) ≤ (s₁ : ℝ) := Nat.cast_nonneg _
  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ - 3 * (s₁ : ℝ)
    with hTdef
  have hTsum : ∑ r, T r
      = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (s₁ : ℝ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  have hTpos : 0 < ∑ r : Fin 4, T r := by rw [hTsum]; linarith
  have hTl : ∀ r, T r ≤ ρ * (ℓ : ℝ) := by
    intro r
    have h := (hTb r).2
    rw [hTdef]
    simp only
    linarith

  have hMc : (∑ r : Fin 4, T r) / 4 ≤ α * k := by
    rw [hTsum]
    have : (k : ℝ) ≤ α * k := by nlinarith [hkR, hα1]
    linarith
  have harea : (k : ℝ) * (ℓ : ℝ) ≤ ((∑ r : Fin 4, T r) / 2) ^ 2 / (2 * α * ρ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α * ρ), hTsum]
    linarith only [hbig]
  have hgt : k * ℓ < (cutMons α ρ T k ℓ).card := by
    refine Shift.kl_lt_card_cutMons_area (k' := k) (ℓ' := ℓ) hρpos hαpos hTpos hkpos hMc
      (fun r => by push_cast; linarith [hTl r]) ?_
    push_cast
    exact harea
  have hslice : ∀ E r : ℕ, ((range k ×ˢ (range ℓ ×ˢ range (3 + 1))).filter
      (fun pt => pt.2.2 = r ∧ expo k ℓ m n 3 pt = E)).card ≤ s₁ + 1 := by
    intro E r
    have := slice_card_le (k := k) (ℓ := ℓ) (m := m) (n := n) (A₀ := k) (B₀ := ℓ)
      (P := pn) (Q := qn) hm hn hppos hcop hrho E r
    rw [hs1def]
    exact this
  have hcut : ∀ pt ∈ cutMons α ρ T k ℓ, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + (s₁ + 1) →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 pt := by
    refine Shift.hcut_of_cutMons_shift (s₀ := s₁ + 1) (by omega) (le_of_lt hmn) hα1 hρ1 hρmn ?_
    intro r
    rw [hTdef]
    push_cast
    linarith
  exact excluded_of_cut_count_gen (s₀ := s₁ + 1) hm hn hcA hcB hAg hBg hkpos
    (by omega) le_rfl hgt (by omega) hslice hcut hexcl

theorem excluded_of_cond1_p16_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hp16 : 16 ≤ pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hppos : 0 < pn := by omega
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  have hρ1 : (1 : ℝ) ≤ ρ := by
    rw [hρdef, le_div_iff₀ hqR]
    have : (qn : ℝ) ≤ (pn : ℝ) := by exact_mod_cast le_of_lt hqp
    linarith
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  obtain ⟨hSpos, hbig⟩ :=
    big_of_p16 (k := k) (ℓ := ℓ) (pn := pn) (ρ := ρ) (α := 1 + 3 / (2 * (pn : ℝ)))
      hl108 hkN hp16 hρ1 rfl hL
  exact excluded_of_cond1_gen hm hn hcA hcB hAg hBg (by omega) hq1 hqp hcop hl108 hlk hrho
    hA hB hρdef rfl (by linarith [hSpos]) hbig hexcl

section Weighted
open JSP773.DPar

theorem exclusion_wt_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {A₀ B₀ u v P Q : ℕ} (hAk : A₀ ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (m : ℤ) * P = (n : ℤ) * Q)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hmn : m ≠ n)
    {dom : ℕ × ℕ × ℕ → Prop} {R : ℕ → ℕ → 𝕜[X]}
    (hRdeg : ∀ a b, (R a b).natDegree ≤ 3)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ 3 1 1)
    (hsupp : ∀ a b r, (R a b).coeff r ≠ 0 →
      ∃ c ∈ Sset, a ≤ c.1 ∧ b ≤ c.2.1 ∧ r = c.2.2 ∧ dom c)
    (hcstar : ∃ c ∈ Sset, (R c.1 c.2.1).coeff c.2.2 ≠ 0 ∧
      ∀ q ∈ Sset, dom q → expo k ℓ m n 3 q
        ≤ expo k ℓ m n 3 c)
    (hwt : ∀ p ∈ Sset, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 → i + j ≤ p.2.2 + s →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  obtain ⟨a₁, ha₁, b₁, hb₁, hRne⟩ := hRne
  obtain ⟨cs, hcsS, hcsne, hcsmax⟩ := hcstar

  have hbox' : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  have hmemq : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < 3 + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree),
      hmemq _ _ _ (by have := hRdeg a₁ b₁; omega) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := m) (n := n) (w := 3) R hex
  have hmax : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ m n 3 (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne

  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n 3 p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < 3 + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n 3 p = E₀) := by
    intro p
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 h1
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
      exact ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1, Finset.mem_range.1 hy2⟩, h2⟩
    · rintro ⟨⟨hx, hy1, hy2⟩, h2⟩
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx,
        Finset.mem_product.2 ⟨Finset.mem_range.2 hy1, Finset.mem_range.2 hy2⟩⟩, h2⟩
  have hGmem : ∀ p ∈ G, p.2.2 ≤ 3 ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ m n 3 p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ m n 3 (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < 3 + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩

  have hcsE : expo k ℓ m n 3 cs ≤ E₀ := by
    exact hmax cs.1 cs.2.1 cs.2.2 (by have := hr3 cs hcsS; omega) hcsne
  have hGS : ∀ z ∈ G, z ∈ Sset := by
    rintro ⟨za, zb, zr⟩ hz
    obtain ⟨hzr, hzne, hzE⟩ := hGmem _ hz
    obtain ⟨c, hcS, h1, h2, h3, hdc⟩ := hsupp za zb zr hzne
    have hzc : expo k ℓ m n 3 (za, zb, zr)
        ≤ expo k ℓ m n 3 c := by
      have h := expo_mono k ℓ m n 3 (r := zr) h1 h2
      rwa [show (c.1, c.2.1, zr) = c by rw [h3]] at h
    have hce : expo k ℓ m n 3 c
        = expo k ℓ m n 3 (za, zb, zr) := by
      have h4 := hcsmax c hcS hdc
      omega
    obtain ⟨he1, he2⟩ := expo_eq_imp (k := k) (ℓ := ℓ) (w := 3) hm hn h1 h2
      (by rw [← hce]; rw [show (c.1, c.2.1, zr) = c by rw [h3]])
    have hzc2 : (za, zb, zr) = c := by rw [he1, he2, h3]
    rw [hzc2]; exact hcS

  obtain ⟨p₁, hp₁, hp₁max⟩ := Finset.exists_max_image G (fun p => p.2.2) ⟨q₀, hq₀G⟩
  set F := G.filter (fun p => p.2.2 = p₁.2.2) with hFdef
  have hFmem : ∀ z : ℕ × ℕ × ℕ, z ∈ F ↔ z ∈ G ∧ z.2.2 = p₁.2.2 := by
    intro z; rw [hFdef, Finset.mem_filter]
  have hFne : F.Nonempty := ⟨p₁, (hFmem p₁).2 ⟨hp₁, rfl⟩⟩
  obtain ⟨p₂, hp₂F, hp₂max⟩ := Finset.exists_max_image F (fun p => p.1) hFne
  have hp₂G : p₂ ∈ G := ((hFmem p₂).1 hp₂F).1
  have hp₂r : p₂.2.2 = p₁.2.2 := ((hFmem p₂).1 hp₂F).2

  have hspace : 2 * P * (F.card - 1) ≤ p₂.1 := by
    refine two_mul_le_max_of_row (k := k) (ℓ := ℓ) (E := E₀) (r := p₁.2.2) (B₀ := B₀)
      hm hn hPQ hPQρ ?_ ?_ ?_ hp₂F hp₂max
    · intro z hz
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      exact ⟨⟨hGB z hzG, (hGmem z hzG).1⟩, hzr, (hGmem z hzG).2.2⟩
    · intro z hz z' hz'
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      obtain ⟨hz'G, hz'r⟩ := (hFmem z').1 hz'
      have e1 := hu z (hGS z hzG)
      have e2 := hu z' (hGS z' hz'G)
      rw [hzr] at e1; rw [hz'r] at e2
      omega
    · intro z hz z' hz'
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      obtain ⟨hz'G, hz'r⟩ := (hFmem z').1 hz'
      have e1 := hv z (hGS z hzG)
      have e2 := hv z' (hGS z' hz'G)
      rw [hzr] at e1; rw [hz'r] at e2
      omega
  have hFpos : 1 ≤ F.card := Finset.card_pos.2 hFne

  have hBcol : ∀ p ∈ G, ∀ j : ℕ, p.2.1 + j * (3 + 1 - 1) < widths B₀ 3 1 j := by
    intro p hp j
    have h1 := hGB p hp
    simp only [widths]
    have h2 : j * (3 + 1) = j * 3 + j := by ring
    omega
  have hT := iterFamXY_cond3 (R := R) (cA := cA) hcB hAg hBg hRdeg
    (fun i => widths_step A₀ 3 1 i) (fun j => widths_step B₀ 3 1 j)
    hlast_three hlastY_three (by rw [widths_zero, widths_zero]; exact hT0)

  have hcutq : ∀ i j : ℕ, j ≤ p₁.2.2 → i + j + 1 ≤ p₁.2.2 + F.card →
      ((i * (3 + 1 - 1) * m + j * (3 + 1 - 1) * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p₂ := by
    intro i j hj hij
    have heq : ((i * (3 + 1 - 1) * m + j * (3 + 1 - 1) * n : ℕ) : ℤ)
        = ((i * 3 * m + j * 3 * n : ℕ) : ℤ) := by norm_num
    rw [heq]
    exact hwt p₂ (hGS p₂ hp₂G) (F.card - 1) hspace i j (by omega) (by omega)
  have hcard₀ : (G.filter (fun p => p.2.2 = p₁.2.2)).card ≤ F.card := by rw [hFdef]
  have hinjG := hinj_of_expo (𝕜 := 𝕜) hAg hm hn
    (fun p hp => lt_of_lt_of_le (hGA p hp) hAk) (fun p hp => (hGmem p hp).2.2)
    (fun p hp => (hGmem p hp).1)
  have hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      ∀ q ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := fun p hp q hq h =>
    hinjG p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 h
  have hm0 : ((m : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρne : (n : 𝕜) / (m : 𝕜) - 1 ≠ 0 := by
    intro h
    have h' : (n : 𝕜) / (m : 𝕜) = 1 := eq_of_sub_eq_zero h
    field_simp at h'
    exact hmn (Nat.cast_injective h').symm
  exact hexcl A₀ B₀ F.card R hRdeg hT E₀ G p₁.2.2 hmax hG hGmem
    (hAcol_widths hGA) hBcol p₂ hp₂G hcutq
    (((E₀ : 𝕜) - 3 * ((n : 𝕜) - 1 + k * m)) / (m : 𝕜)) ((n : 𝕜) / (m : 𝕜)) hρne
    (hlin_of_level (𝕜 := 𝕜) (E₀ := E₀) hAg hBg hm hn
      (ρ := (n : 𝕜) / (m : 𝕜))
      (κ := ((E₀ : 𝕜) - 3 * ((n : 𝕜) - 1 + k * m)) / (m : 𝕜))
      (by field_simp) (by push_cast; field_simp)
      (fun p hp => (hGmem p hp).1) (fun p hp => (hGmem p hp).2.2))
    hp₁max hcard₀ hinj₀ p₂ hp₂G hp₂r

theorem no_relation_three_wt_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {A₀ B₀ u v P Q : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (m : ℤ) * P = (n : ℤ) * Q)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : m ≠ n)
    (hwt : ∀ p ∈ Sset, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 → i + j ≤ p.2.2 + s →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  obtain ⟨gc, ⟨pS, hpS, hgpS⟩, hRdeg, hRne, hT0⟩ :=
    cond3_of_class_overflow_fam cA cB hA₀ hB₀ Sset hbox hr3 hu hv hcard
  have hdomne : (Sset.filter (fun q => gc q ≠ 0)).Nonempty :=
    ⟨pS, Finset.mem_filter.2 ⟨hpS, hgpS⟩⟩
  obtain ⟨cs, hcsmem, hcsmax⟩ := Finset.exists_max_image (Sset.filter (fun q => gc q ≠ 0))
    (fun q => expo k ℓ m n 3 q) hdomne
  obtain ⟨hcsS, hcsg⟩ := Finset.mem_filter.1 hcsmem
  exact exclusion_wt_gen hm hn hcA hcB hAg hBg hAk hPQ hPQρ Sset hbox hr3 hu hv hmn
    (dom := fun c => gc c ≠ 0) hRdeg hRne hT0
    (fun a b r hne => supp_shift_famOf hne)
    ⟨cs, hcsS, coeff_shift_famOf_max hm hn _ _ hbox hcsS hcsg
      (fun q hq hgq => hcsmax q (Finset.mem_filter.2 ⟨hq, hgq⟩)),
     fun q hq hgq => hcsmax q (Finset.mem_filter.2 ⟨hq, hgq⟩)⟩
    hwt hexcl

theorem excluded_of_cut_count_wt_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb P Q : ℕ} (hNa : 0 < Na) (hNb : 0 < Nb) (hAk : Na ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (m : ℤ) * P = (n : ℤ) * Q)
    (hgt : k * ℓ < (cutMons α ρ T Na Nb).card)
    (hmn : m ≠ n)
    (hwt : ∀ p ∈ cutMons α ρ T Na Nb, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 →
      i + j ≤ p.2.2 + s →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  obtain ⟨u, hu2, v, hv2, hcard⟩ := exists_overflow_class (k' := k) (ℓ' := ℓ) hgt
  have hu' : u % 2 = u := Nat.mod_eq_of_lt (Finset.mem_range.1 hu2)
  have hv' : v % 2 = v := Nat.mod_eq_of_lt (Finset.mem_range.1 hv2)
  refine no_relation_three_wt_gen hm hn hcA hcB hAg hBg hNa hNb hAk hPQ hPQρ
    ((cutMons α ρ T Na Nb).filter fun p => clsX k p = u ∧ clsY ℓ p = v)
    ?_ ?_ ?_ ?_ hcard hmn ?_ hexcl
  · intro p hp
    have h := mem_cutMons (Finset.mem_filter.1 hp).1
    exact ⟨h.1, h.2.1⟩
  · intro p hp
    exact (mem_cutMons (Finset.mem_filter.1 hp).1).2.2
  · intro p hp
    rw [hu']
    exact (Finset.mem_filter.1 hp).2.1
  · intro p hp
    rw [hv']
    exact (Finset.mem_filter.1 hp).2.2
  · intro p hp
    exact hwt p (Finset.mem_filter.1 hp).1

theorem excluded_of_108_wt_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    {Na Nb : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb)
    (hNa0 : 0 < Na) (hNb0 : 0 < Nb) (hAk : Na ≤ k)
    (hcop : Nat.Coprime pn qn)
    (hPQρ : (m : ℤ) * pn = (n : ℤ) * qn)
    (hmn : m ≠ n)
    (hwt : ∀ pt ∈ cutMons α ρ T Na Nb, ∀ s : ℕ, 2 * pn * s ≤ pt.1 → ∀ i j : ℕ, j ≤ pt.2.2 →
      i + j ≤ pt.2.2 + s →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 pt)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  have hppos : 0 < pn := by omega
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hk108 : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12 : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast nine_of_108 hp2 hqp hl108
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have hmul : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12 hρpos.le
    linarith
  exact excluded_of_cut_count_wt_gen hm hn hcA hcB hAg hBg hNa0 hNb0 hAk hcop hPQρ
    (kl_lt_card_cutMons_of_pos hpR hqR hkR hρdef hαdef hk3 hl12 hkρ h9 hT hTpos hNa hNb)
    hmn hwt hexcl

theorem excluded_of_cond1_all_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)

    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega

  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  set α : ℝ := 1 + 3 / (2 * (pn : ℝ)) with hαdef
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by
    rw [hαdef]; have : (0 : ℝ) < 3 / (2 * pn) := by positivity
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]

  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108

  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ with hTdef
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU

  have hNa : ∀ r, ⌈T r / α⌉₊ ≤ k := by
    intro r
    refine Nat.ceil_le.2 ?_
    rcases le_or_gt (T r) 0 with h | h
    · have : T r / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hαpos.le
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      calc T r / α ≤ 0 := by assumption
        _ ≤ (k : ℝ) := this
    · have hle : T r / α ≤ T r := by
        rw [div_le_iff₀ hαpos]; nlinarith [h, hα1]
      exact le_trans hle (hTb r).1

  have hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ ℓ := by
    intro r
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hρpos]
    have := (hTb r).2
    rw [hTdef]
    simpa [mul_comm] using this

  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]

  have hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  refine excluded_of_108_wt_gen (Na := k) (Nb := ℓ) hm hn hcA hcB hAg hBg
    hp2 hq1 hqp hl108 hlk hρdef hαdef hkρ hT hNa hNb hkpos (by omega) le_rfl
    hcop hrho (by omega) ?_ hexcl
  exact hwt_of_cutMons (by omega) (le_of_lt hmn) hppos hαdef hρmn (fun r => le_rfl)

end Weighted

end JSP773.DSec1
end
end

/- DConsGen -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

def dVg (cf cg cα cβ : 𝕜) (F : ℕ → ℕ → ℕ → 𝕜[X]) (w : ℕ) (p : ℕ × ℕ × ℕ) : 𝕜 :=
  cf ^ p.1 * cg ^ p.2.1 *
    ((F 0 p.1 p.2.1).coeff p.2.2 * (cα ^ p.2.2 * cβ ^ (w - p.2.2)))

lemma group_sum_eq_gen {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {cf cg cα cβ : 𝕜} {L : ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i p, L i p = cf ^ p.1 * cg ^ p.2.1 *
      ((F i p.1 p.2.1).coeff p.2.2 * (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hfil : (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i)
      = G.image (fun p => (p.1 + i * (w + h - 1), p.2))) :
    ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i), L i p
      = cf ^ (i * (w + h - 1)) *
        ∑ p ∈ G, dVg cf cg cα cβ F w p *
          ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) := by
  rw [hfil, sum_image, mul_sum]
  · refine sum_congr rfl fun p hp => ?_
    rw [hL]
    have hco : (F i (p.1 + i * (w + h - 1)) p.2.1).coeff p.2.2
        = (∏ t ∈ range i, (((p.1 : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * p.2.2)
            + ((w : 𝕜) - h * Ag))) * (F 0 p.1 p.2.1).coeff p.2.2 :=
      dx_iter_top hF (hr p hp) hwh (fun j => hmaxcol p hp j) (fun j => hAcol p hp j) i
    rw [hco, xwt_eq, pow_add, dVg]
    ring
  · intro p _ q _ hpq
    obtain ⟨a₁, rest₁⟩ := p
    obtain ⟨a₂, rest₂⟩ := q
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨by omega, hpq.2⟩

theorem consequence_one_gen {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {cf cg cα cβ : 𝕜} (hcf : cf ≠ 0) (hcg : cg ≠ 0) (hcα : cα ≠ 0) (hcβ : cβ ≠ 0)
    {L : ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i p, L i p = cf ^ p.1 * cg ^ p.2.1 *
      ((F i p.1 p.2.1).coeff p.2.2 * (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {s : ℕ} (hcard : G.card ≤ s)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hfil : ∀ i < s, (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i)
      = G.image (fun p => (p.1 + i * (w + h - 1), p.2)))
    (hvan : ∀ i < s,
      ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i), L i p = 0)
    (hinj : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, (F 0 p.1 p.2.1).coeff p.2.2 = 0 := by
  have hrel : ∀ i < s, ∑ p ∈ G, dVg cf cg cα cβ F w p *
      ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) = 0 := by
    intro i hi
    have hzero := hvan i hi
    rw [group_sum_eq_gen hF hwh hL i hr hmaxcol hAcol (hfil i hi)] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hcf)
  intro p hp
  have hd : dVg cf cg cα cβ F w p = 0 :=
    eq_zero_of_shift_relations_one (α := fun q => (alphaV Ag q : 𝕜))
      (d := fun q => dVg cf cg cα cβ F w q) (c := (w : 𝕜) + h - 1) (K := shiftK Ag w h)
      hcard hinj hrel p hp
  rw [dVg] at hd
  rcases mul_eq_zero.mp hd with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 (pow_ne_zero _ hcf)
    · exact absurd h6 (pow_ne_zero _ hcg)
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd h7 (pow_ne_zero _ hcα)
      · exact absurd h7 (pow_ne_zero _ hcβ)

end JSP773.DSec1
end
end

/- DConsGenXY -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

lemma group_sum_eq_xy_gen {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h) {cf cg cα cβ : 𝕜} {L : ℕ → ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i j p, L i j p = cf ^ p.1 * cg ^ p.2.1 *
      ((iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 *
        (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i j : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0)
    (hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    (hsub : G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2)))
      ⊆ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter (fun p => ex i j p = E i j))
    (hzero : ∀ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
          (fun p => ex i j p = E i j),
        p ∉ G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2))) →
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0) :
    ∑ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter (fun p => ex i j p = E i j),
      L i j p
      = cf ^ (i * (w + h - 1)) * cg ^ (j * (w + h - 1)) *
        ∑ p ∈ G, dVg cf cg cα cβ (fun _ => R) w p *
          ((∏ u ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * u + shiftK Ag w h))) *
            ∏ v ∈ range j, (betaV Bg p + (((w : 𝕜) + h - 1) * v + shiftKY Bg w h))) := by
  rw [← Finset.sum_subset hsub (fun q hq hnot => by
        rw [hL, hzero q hq hnot]; ring),
      Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [hL]
    have hco := iterFamXY_corner (R := R) (Ag := Ag) (Bg := Bg) (A := A) (B := B)
      (hr p hp) hwh (hcol p hp) (hrow p hp) (fun i' => hA p hp i') (fun j' => hB p hp j') i j
    rw [hco, xwt_eq, ywt_eq, pow_add, pow_add]
    simp only [dVg]
    ring
  · intro p _ q _ hpq
    obtain ⟨a₁, b₁, r₁⟩ := p
    obtain ⟨a₂, b₂, r₂⟩ := q
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨by omega, by omega, hpq.2.2⟩

theorem consequence_two_of_tower_gen {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h)
    {cf cg cα cβ : 𝕜} (hcf : cf ≠ 0) (hcg : cg ≠ 0) (hcα : cα ≠ 0) (hcβ : cβ ≠ 0)
    {L : ℕ → ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i j p, L i j p = cf ^ p.1 * cg ^ p.2.1 *
      ((iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 *
        (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {r₀ s₀ : ℕ}
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0)
    (hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    (hsub : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2)))
        ⊆ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter (fun p => ex i j p = E i j))
    (hzero : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter (fun p => ex i j p = E i j),
        p ∉ G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2))) →
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0)
    (hvan : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∑ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter (fun p => ex i j p = E i j),
        L i j p = 0)
    {κ ρ : 𝕜} (hρ : ρ - 1 ≠ 0)
    (hlin : ∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜))
    (hle₀ : ∀ p ∈ G, p.2.2 ≤ r₀)
    (hcard₀ : (G.filter (fun p => p.2.2 = r₀)).card ≤ s₀)
    (hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = r₀), ∀ q ∈ G.filter (fun p => p.2.2 = r₀),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, p.2.2 = r₀ → (R p.1 p.2.1).coeff p.2.2 = 0 := by
  classical
  have hrel : ∀ i j : ℕ, (j ≤ r₀ ∧ i + j + 1 ≤ r₀ + s₀) →
      ∑ p ∈ G, dVg cf cg cα cβ (fun _ => R) w p *
        ((∏ u ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * u + shiftK Ag w h))) *
          ∏ v ∈ range j, (betaV Bg p + (((w : 𝕜) + h - 1) * v + shiftKY Bg w h))) = 0 := by
    rintro i j ⟨hj, hij⟩
    have hzero' := hvan i j hj hij
    rw [group_sum_eq_xy_gen hwh hL i j hr hcol hrow hA hB (hsub i j hj hij)
      (hzero i j hj hij)] at hzero'
    rcases mul_eq_zero.mp hzero' with h1 | h1
    · exact absurd h1 (mul_ne_zero (pow_ne_zero _ hcf) (pow_ne_zero _ hcg))
    · exact h1
  have hmom := moments_of_biv_shift_relations_gen (S := G)
    (α := fun p => (alphaV Ag p : 𝕜)) (β := fun p => (betaV Bg p : 𝕜))
    (d := fun p => dVg cf cg cα cβ (fun _ => R) w p)
    (c₁ := (w : 𝕜) + h - 1) (K₁ := shiftK Ag w h)
    (c₂ := (w : 𝕜) + h - 1) (K₂ := shiftKY Bg w h)
    (Allowed := fun i j => j ≤ r₀ ∧ i + j + 1 ≤ r₀ + s₀)
    (fun i j i' j' hi hj hij => ⟨le_trans hj hij.1, by omega⟩) hrel
  intro p hp hpr
  have hd : dVg cf cg cα cβ (fun _ => R) w p = 0 :=
    consequence_two (S := G) (α := fun q => (alphaV Ag q : 𝕜))
      (β := fun q => (betaV Bg q : 𝕜)) (d := fun q => dVg cf cg cα cβ (fun _ => R) w q)
      (rv := fun q => q.2.2) hρ hlin hle₀ hcard₀ hinj₀
      (fun i j hj hij => hmom i j ⟨hj, hij⟩) p hp hpr
  rw [dVg] at hd
  rcases mul_eq_zero.mp hd with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 (pow_ne_zero _ hcf)
    · exact absurd h6 (pow_ne_zero _ hcg)
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd h7 (pow_ne_zero _ hcα)
      · exact absurd h7 (pow_ne_zero _ hcβ)

end JSP773.DSec1
end
end

/- DTwoPoleCons2 -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem consequence_two_of_tower_two {F₀ G₀ : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0) {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h x y : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h) (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    (hT : ∀ i j, Cond3 (iterFamXY R Ag Bg w h A B i j) cA cB k ℓ (A i) (B j) w x y)
    {E : ℕ → ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {r₀ s₀ : ℕ}
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0)
    (hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    (hsub : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2)))
        ⊆ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
            (fun p => expoH k ℓ m n (A i) (B j) w p = E i j))
    (hzero : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
            (fun p => expoH k ℓ m n (A i) (B j) w p = E i j),
        p ∉ G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2))) →
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0)
    (hmaxE : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p ∈ range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)),
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expoH k ℓ m n (A i) (B j) w p ≤ E i j)
    (hwit : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p₀ ∈ range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)),
        (iterFamXY R Ag Bg w h A B i j p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 →
          expoH k ℓ m n (A i) (B j) w p₀ = E i j →
          0 < slack k ℓ m n w x y p₀)

    (hsl : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p ∈ range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)),
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
          0 ≤ slack k ℓ m n w x y p)
    {κ ρ : 𝕜} (hρ : ρ - 1 ≠ 0)
    (hlin : ∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜))
    (hle₀ : ∀ p ∈ G, p.2.2 ≤ r₀)
    (hcard₀ : (G.filter (fun p => p.2.2 = r₀)).card ≤ s₀)
    (hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = r₀), ∀ q ∈ G.filter (fun p => p.2.2 = r₀),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, p.2.2 = r₀ → (R p.1 p.2.1).coeff p.2.2 = 0 := by
  classical
  have hFne : F₀ ≠ 0 := fun hh => hF0 (by simp [hh])
  have hGne : G₀ ≠ 0 := fun hh => hG0 (by simp [hh])
  set gi : ℕ → 𝕜 := fun t : ℕ => (t : 𝕜) with hgi
  have hinjg : ∀ j : ℕ, Set.InjOn gi (range j : Set ℕ) :=
    fun _ i _ j _ hij => Nat.cast_injective hij
  set α := alphaL cA gi F₀ G₀ m n k ℓ with hαdef
  set β := betaL cB gi F₀ G₀ m n k ℓ with hβdef
  have hαne : α ≠ 0 := alphaL_ne_zero hm hn hF hF0 hG0 hcA
  have hβne : β ≠ 0 := betaL_ne_zero hm hn hG hF0 hG0 hcB
  have hL : ∀ i j p,
      (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff
      = F₀.leadingCoeff ^ p.1 * G₀.leadingCoeff ^ p.2.1 *
        ((iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 *
          (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2))) := by
    intro i j p
    rw [leadingCoeff_termH, (monic_X_pow (R := 𝕜) m).leadingCoeff,
      (monic_X_pow (R := 𝕜) n).leadingCoeff, one_pow, one_pow, mul_one, mul_one]
  have hvan : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∑ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
        (fun p => expoH k ℓ m n (A i) (B j) w p = E i j),
        (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n) α β
          p).leadingCoeff = 0 := by
    intro i j hj hij
    by_cases hex : ∃ p₀ ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
        (fun p => expoH k ℓ m n (A i) (B j) w p = E i j),
        (iterFamXY R Ag Bg w h A B i j p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0
    · obtain ⟨p₀, hp₀f, hc₀⟩ := hex
      have hp₀mem := (Finset.mem_filter.1 hp₀f).1
      have hE₀ := (Finset.mem_filter.1 hp₀f).2
      have hpos₀ := hwit i j hj hij p₀ hp₀mem hc₀ hE₀
      rw [hαdef, hβdef,
        ← phiH_coeff_top (xs := gi) (ys := gi) hm hn hF hG hF0 hG0 hcA hcB
          (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w (hmaxE i j hj hij)]
      exact least_slack_relation_two hm hn hk hl hF hG hF0 hG0 (hinjg k) (hinjg ℓ) hcA hcB
        (fun a b => iterFamY_natDegree_le (iterFam_natDegree_le hR Ag h A i) Bg h B j a b)
        hxw hyw hmatch (hT i j) (hsl i j hj hij) hp₀mem hc₀ hE₀ hpos₀ (hmaxE i j hj hij)
    · push_neg at hex
      refine Finset.sum_eq_zero fun p hp => ?_
      have hc : (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0 := hex p hp
      simp [termH, hc]
  exact consequence_two_of_tower_gen (cf := F₀.leadingCoeff) (cg := G₀.leadingCoeff)
    (cα := α.leadingCoeff) (cβ := β.leadingCoeff)
    (L := fun i j p => (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n)
      α β p).leadingCoeff)
    (ex := fun i j => expoH k ℓ m n (A i) (B j) w)
    hwh (leadingCoeff_ne_zero.mpr hFne) (leadingCoeff_ne_zero.mpr hGne)
    (leadingCoeff_ne_zero.mpr hαne) (leadingCoeff_ne_zero.mpr hβne) hL hr hcol hrow hA hB
    hsub hzero hvan hρ hlin hle₀ hcard₀ hinj₀

end JSP773.DSec1
end
end

/- DTwoPoleExcl -/
section
noncomputable section

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem exclusion_of_tower_two {F₀ G₀ : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h x y : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h) (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    (hT : ∀ i j, Cond3 (iterFamXY R Ag Bg w h A B i j) cA cB k ℓ (A i) (B j) w x y)
    {E₀ : ℕ} {G : Finset (ℕ × ℕ × ℕ)} {r₀ s₀ : ℕ}
    (hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ m n w (a, b, r) ≤ E₀)
    (hGset : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ m n w (a, b, r) = E₀ → (a, b, r) ∈ G)
    (hGmem : ∀ p ∈ G, p.2.2 ≤ w ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ m n w p = E₀)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ G)
    (hcut : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ((i * (w + h - 1) * m + j * (w + h - 1) * n : ℕ) : ℤ)
        < slack k ℓ m n w x y p₀)
    {κ ρ : 𝕜} (hρ : ρ - 1 ≠ 0)
    (hlin : ∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜))
    (hle₀ : ∀ p ∈ G, p.2.2 ≤ r₀)
    (hcard₀ : (G.filter (fun p => p.2.2 = r₀)).card ≤ s₀)
    (hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = r₀), ∀ q ∈ G.filter (fun p => p.2.2 = r₀),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q)
    {p₁ : ℕ × ℕ × ℕ} (hp₁ : p₁ ∈ G) (hp₁r : p₁.2.2 = r₀) : False := by
  classical
  have hcw : w + h = (w + h - 1) + 1 := by omega
  have hFne : F₀ ≠ 0 := fun hh => hF0 (by simp [hh])
  have hGne : G₀ ≠ 0 := fun hh => hG0 (by simp [hh])
  set gi : ℕ → 𝕜 := fun t : ℕ => (t : 𝕜) with hgi
  have hinjg : ∀ j : ℕ, Set.InjOn gi (range j : Set ℕ) :=
    fun _ i _ j _ hij => Nat.cast_injective hij
  set α := alphaL cA gi F₀ G₀ m n k ℓ with hαdef
  set β := betaL cB gi F₀ G₀ m n k ℓ with hβdef
  have hαne : α ≠ 0 := alphaL_ne_zero hm hn hF hF0 hG0 hcA
  have hβne : β ≠ 0 := betaL_ne_zero hm hn hG hF0 hG0 hcB
  have hrG : ∀ p ∈ G, p.2.2 ≤ w := fun p hp => (hGmem p hp).1
  have hEG : ∀ p ∈ G, expo k ℓ m n w p = E₀ := fun p hp => (hGmem p hp).2.2
  have hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0 := fun p hp =>
    hcol_of_maxE hm hn (hrG p hp) hmax (hEG p hp)
  have hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0 := fun p hp =>
    hrow_of_maxE hm hn (hrG p hp) hmax (hEG p hp)
  have hzero := fun (i j : ℕ) =>
    hzero_of_tower (A := A) (B := B) (Ag := Ag) (Bg := Bg) hcw hm hn hmax hGset i j
  have hL : ∀ i j p,
      (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff
      = F₀.leadingCoeff ^ p.1 * G₀.leadingCoeff ^ p.2.1 *
        ((iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 *
          (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2))) := by
    intro i j p
    rw [leadingCoeff_termH, (monic_X_pow (R := 𝕜) m).leadingCoeff,
      (monic_X_pow (R := 𝕜) n).leadingCoeff, one_pow, one_pow, mul_one, mul_one]

  have hvan : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∑ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = E₀ + i * (w + h - 1) * m + j * (w + h - 1) * n),
        (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n) α β
          p).leadingCoeff = 0 := by
    intro i j hj hij
    set c := w + h - 1 with hcdef
    set Eij := E₀ + i * c * m + j * c * n with hEij
    set box := range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)) with hbox
    have hmaxE : ∀ p ∈ box, (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
        expo k ℓ m n w p ≤ Eij :=
      hmaxE_of_tower (A := A) (B := B) (Ag := Ag) (Bg := Bg) hcw hmax i j
    by_cases hex : ∃ q ∈ box.filter (fun p => expo k ℓ m n w p = Eij),
        (iterFamXY R Ag Bg w h A B i j q.1 q.2.1).coeff q.2.2 ≠ 0
    · obtain ⟨q, hqf, hcq⟩ := hex
      have hqbox : q ∈ box := (Finset.mem_filter.1 hqf).1
      have hqE : expo k ℓ m n w q = Eij := (Finset.mem_filter.1 hqf).2
      have hqa : q.1 < A i := Finset.mem_range.1 (Finset.mem_product.1 hqbox).1
      have hqb : q.2.1 < B j := Finset.mem_range.1 (Finset.mem_product.1
        (Finset.mem_product.1 hqbox).2).1
      have hqr : q.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
        (Finset.mem_product.1 hqbox).2).2)

      have hidq := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hqr
      have hid₀ := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw (hrG p₀ hp₀)
      have hE₀' := hEG p₀ hp₀
      have hcij := hcut i j hj hij
      have hposq : 0 < slack k ℓ m n w x y q := by
        rw [hqE, hEij] at hidq
        push_cast at hidq hid₀ hcij ⊢
        omega

      have hslq : ∀ p ∈ box, (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
          0 ≤ slack k ℓ m n w x y p := by
        intro p hp hcp
        have hpr : p.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).2)
        have hidp := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hpr
        have hle := hmaxE p hp hcp
        rw [← hqE] at hle
        have hle' : ((expo k ℓ m n w p : ℕ) : ℤ) ≤ ((expo k ℓ m n w q : ℕ) : ℤ) := by
          exact_mod_cast hle
        omega

      have hmaxH : ∀ p ∈ box, (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expoH k ℓ m n (A i) (B j) w p ≤ expoH k ℓ m n (A i) (B j) w q := by
        intro p hp hcp
        have hpa : p.1 < A i := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        have hpb : p.2.1 < B j := Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).1
        have hpr : p.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).2)
        rw [expoH_le_iff_slack_le (x := x) (y := y) hk hl hxw hyw hpa hpb hpr hqa hqb hqr]
        have hidp := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hpr
        have hle := hmaxE p hp hcp
        rw [← hqE] at hle
        have hle' : ((expo k ℓ m n w p : ℕ) : ℤ) ≤ ((expo k ℓ m n w q : ℕ) : ℤ) := by
          exact_mod_cast hle
        omega
      have hfeq : box.filter (fun p => expo k ℓ m n w p = Eij)
          = box.filter (fun p => expoH k ℓ m n (A i) (B j) w p
              = expoH k ℓ m n (A i) (B j) w q) := by
        rw [hbox, filter_expoH_eq_filter_expo (x := x) (y := y) hm hn hk hl hxw hyw hqa hqb hqr]
        exact Finset.filter_congr fun p _ => by rw [hqE]
      rw [hfeq, hαdef, hβdef,
        ← phiH_coeff_top (xs := gi) (ys := gi) hm hn hF hG hF0 hG0 hcA hcB
          (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w hmaxH]
      exact least_slack_relation_two hm hn hk hl hF hG hF0 hG0 (hinjg k) (hinjg ℓ) hcA hcB
        (fun a b => iterFamY_natDegree_le (iterFam_natDegree_le hR Ag h A i) Bg h B j a b)
        hxw hyw hmatch (hT i j) hslq hqbox hcq rfl hposq hmaxH
    · push_neg at hex
      refine Finset.sum_eq_zero fun p hp => ?_
      have hc : (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0 := hex p hp
      simp [termH, hc]
  refine absurd ?_ ((hGmem p₁ hp₁).2.1)
  exact consequence_two_of_tower_gen (cf := F₀.leadingCoeff) (cg := G₀.leadingCoeff)
    (cα := α.leadingCoeff) (cβ := β.leadingCoeff)
    (L := fun i j p => (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n)
      α β p).leadingCoeff)
    (ex := fun _ _ => expo k ℓ m n w)
    (E := fun i j => E₀ + i * (w + h - 1) * m + j * (w + h - 1) * n)
    hwh (leadingCoeff_ne_zero.mpr hFne) (leadingCoeff_ne_zero.mpr hGne)
    (leadingCoeff_ne_zero.mpr hαne) (leadingCoeff_ne_zero.mpr hβne) hL hrG hcol hrow hA hB
    (fun i j _ _ => image_subset_level (A := A) (B := B) hrG hA hB hEG i j)
    (fun i j _ _ => hzero i j) hvan hρ hlin hle₀ hcard₀ hinj₀ p₁ hp₁ hp₁r

end JSP773.DSec1
end
end

/- DThm31Two -/
section
noncomputable section

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem towerExcl_three_two {F₀ G₀ : 𝕜[X]} {k ℓ m n Ag Bg : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0)) :
    TowerExclAll cA cB k ℓ Ag Bg m n := by
  intro A₀ B₀ s₀ R hR hT E₀ G r₀ hmax hGset hGmem hA hB p₀ hp₀ hcut κ ρ hρ hlin hle₀ hcard₀
    hinj₀ p₁ hp₁ hp₁r
  exact exclusion_of_tower_two hm hn hk hl hF hG hF0 hG0 hcA hcB (by norm_num) hR
    (by norm_num) (by norm_num) hmatch hT hmax hGset hGmem hA hB hp₀ hcut hρ hlin hle₀ hcard₀
    hinj₀ hp₁ hp₁r

theorem excluded_of_cond1_p16_two {F₀ G₀ : 𝕜[X]} {k ℓ m n Ag Bg : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hp16 : 16 ≤ pn) (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False :=
  excluded_of_cond1_p16_gen hm hn hcA hcB hAg hBg hq1 hqp hcop hp16 hl108 hlk hrho hA hB
    (towerExcl_three_two hm hn (by omega) (by omega) hF hG hF0 hG0 hcA hcB hmatch)

theorem excluded_of_cond1_all_two {F₀ G₀ : 𝕜[X]} {k ℓ m n Ag Bg : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False :=
  excluded_of_cond1_all_gen hm hn hcA hcB hAg hBg (by omega) hq1 hqp hcop hl108 hlk hrho hA hB
    (towerExcl_three_two hm hn (by omega) (by omega) hF hG hF0 hG0 hcA hcB hmatch)

theorem excluded_of_cond1_all_two_of_prod {F G : 𝕜[X]} {k ℓ m n Ag Bg : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False :=
  excluded_of_cond1_all_two hm hn (toInt_natDegree hm hF) (toInt_natDegree hn hG)
    (toInt_eval_zero hm hF0) (toInt_eval_zero hn hG0) hcA hcB hAg hBg
    (hmatch_int_of_prod hprod) hq1 hqp hcop hl108 hlk hrho hA hB

end JSP773.DSec1
end
end
