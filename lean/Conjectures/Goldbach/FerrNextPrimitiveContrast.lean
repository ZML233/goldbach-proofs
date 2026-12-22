import Mathlib

open Finset
open scoped Classical

namespace FerrNextPrimitiveContrastAux

lemma level_inversion {N d : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N)
    (P : Finset (ZMod N)ˣ) (u : (ZMod N)ˣ) :
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := (P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∑ χ ∈ D, star (χ (u : ZMod N)) * S χ) = (d.totient : ℂ) * (B : ℂ) := by
  intro X S D B
  have hbij : (∑ χ ∈ D, star (χ (u : ZMod N)) * S χ) =
      ∑ ψ : DirichletCharacter ℂ d,
        star (DirichletCharacter.changeLevel hd ψ (u : ZMod N)) *
          S (DirichletCharacter.changeLevel hd ψ) := by
    symm
    refine Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hd ψ) ?_ ?_ ?_ ?_
    · intro ψ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ψ.conductor_changeLevel hd]
      exact DirichletCharacter.conductor_dvd_level ψ
    · intro ψ₁ _ ψ₂ _ h
      exact DirichletCharacter.changeLevel_injective hd h
    · intro χ hχ
      have hdvd : χ.conductor ∣ d := (Finset.mem_filter.mp hχ).2
      have hfac : χ.FactorsThrough d :=
        (χ.mem_conductorSet_iff_conductor_dvd hd).mpr hdvd
      exact ⟨hfac.χ₀, Finset.mem_univ _, hfac.eq_changeLevel.symm⟩
    · intro _ _; rfl
  rw [hbij]
  have hval : ∀ (ψ : DirichletCharacter ℂ d) (a : (ZMod N)ˣ),
      DirichletCharacter.changeLevel hd ψ (a : ZMod N) = ψ (ZMod.castHom hd (ZMod d) (a : ZMod N)) :=
    fun ψ a => ψ.changeLevel_eq_cast_of_dvd hd a
  have hmod : ∀ a : (ZMod N)ˣ,
      (ZMod.castHom hd (ZMod d) (u : ZMod N) = ZMod.castHom hd (ZMod d) (a : ZMod N)) ↔
      (a : ZMod N).val % d = (u : ZMod N).val % d := by
    intro a
    have h1 : ∀ x : (ZMod N)ˣ, ZMod.castHom hd (ZMod d) (x : ZMod N) = ((x : ZMod N).val : ZMod d) := by
      intro x
      rw [← map_natCast (ZMod.castHom hd (ZMod d)), ZMod.natCast_zmod_val]
    rw [h1 u, h1 a, ZMod.natCast_eq_natCast_iff']
    exact eq_comm
  calc ∑ ψ : DirichletCharacter ℂ d,
          star (DirichletCharacter.changeLevel hd ψ (u : ZMod N)) *
            S (DirichletCharacter.changeLevel hd ψ)
      = ∑ ψ : DirichletCharacter ℂ d, ∑ a ∈ P,
          star (ψ (ZMod.castHom hd (ZMod d) (u : ZMod N))) *
            ψ (ZMod.castHom hd (ZMod d) (a : ZMod N)) := by
        refine Finset.sum_congr rfl fun ψ _ => ?_
        simp only [S, Finset.mul_sum, hval]
    _ = ∑ a ∈ P, ∑ ψ : DirichletCharacter ℂ d,
          star (ψ (ZMod.castHom hd (ZMod d) (u : ZMod N))) *
            ψ (ZMod.castHom hd (ZMod d) (a : ZMod N)) := Finset.sum_comm
    _ = ∑ a ∈ P, if (a : ZMod N).val % d = (u : ZMod N).val % d then (d.totient : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hu : IsUnit (ZMod.castHom hd (ZMod d) (u : ZMod N)) :=
          u.isUnit.map (ZMod.castHom hd (ZMod d))
        have hterm : ∀ ψ : DirichletCharacter ℂ d,
            star (ψ (ZMod.castHom hd (ZMod d) (u : ZMod N))) *
              ψ (ZMod.castHom hd (ZMod d) (a : ZMod N)) =
            ψ (ZMod.castHom hd (ZMod d) (u : ZMod N))⁻¹ *
              ψ (ZMod.castHom hd (ZMod d) (a : ZMod N)) := by
          intro ψ
          rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply]
          have hinv : Ring.inverse (ZMod.castHom hd (ZMod d) (u : ZMod N)) =
              (ZMod.castHom hd (ZMod d) (u : ZMod N))⁻¹ := by
            obtain ⟨v, hv⟩ := hu
            rw [← hv, Ring.inverse_unit, ZMod.inv_coe_unit]
          rw [hinv]
        simp_rw [hterm]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
        simp only [hmod a]
    _ = (d.totient : ℂ) * (B : ℂ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma dvd_prime_mul_cases {p q c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hc : c ∣ p * q) : c = 1 ∨ c = p ∨ c = q ∨ c = p * q := by
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun h =>
    hpq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
  have hmul : c = Nat.gcd c p * Nat.gcd c q := by
    calc c = Nat.gcd c (p * q) := (Nat.gcd_eq_left hc).symm
      _ = Nat.gcd c p * Nat.gcd c q := Nat.Coprime.gcd_mul c hcop
  have hgp : Nat.gcd c p = 1 ∨ Nat.gcd c p = p := hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right c p)
  have hgq : Nat.gcd c q = 1 ∨ Nat.gcd c q = q := hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right c q)
  rcases hgp with hp1 | hpp <;> rcases hgq with hq1 | hqq
  · left; rw [hmul, hp1, hq1, mul_one]
  · right; right; left; rw [hmul, hp1, hqq, one_mul]
  · right; left; rw [hmul, hpp, hq1, mul_one]
  · right; right; right; rw [hmul, hpp, hqq]

end FerrNextPrimitiveContrastAux

theorem Conjectures.Goldbach.FerrNextPrimitiveContrast : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := fun d : ℕ => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun (d : ℕ) (u : (ZMod N)ˣ) => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p*q ∣ N → ∀ u : (ZMod N)ˣ, (p*q).totient * B (p*q) u + P.card ≠ p.totient * B p u + q.totient * B q u → ∃ χ ∈ X, χ.conductor = p*q ∧ χ (-1) = 1 ∧ S χ ≠ 0)) := by
  classical
  intro N _ _ _ P X S D B p q hp hq hpq hpqN u hne
  have hBeq : ∀ d, B d u = (P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % d = (u : ZMod N).val % d)).card := by
    intro d
    symm
    refine Finset.card_bij (fun a _ => (a : ZMod N)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨by simp; exact ⟨a, ha.1, rfl⟩, ha.2⟩
    · intro a₁ _ a₂ _ h; exact Units.ext h
    · intro b hb
      simp only [Finset.mem_filter] at hb
      obtain ⟨a, haP, rfl⟩ : ∃ a ∈ P, (a : ZMod N) = b := by simpa using hb.1
      exact ⟨a, Finset.mem_filter.mpr ⟨haP, hb.2⟩, rfl⟩
  have hneg : ∀ χ : DirichletCharacter ℂ N, χ (-1) * S χ = S χ := by
    intro χ
    change χ (-1) * (∑ a ∈ P, χ (a : ZMod N)) = ∑ a ∈ P, χ (a : ZMod N)
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Units.val_neg] using ⟨ha.2.2, ha.2.1⟩
    · intro a₁ _ a₂ _ h; exact neg_injective h
    · intro a ha
      refine ⟨-a, ?_, neg_neg a⟩
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Units.val_neg] using ⟨ha.2.2, ha.2.1⟩
    · intro a _
      rw [← map_mul, Units.val_neg, neg_one_mul]
  have heven_of_ne : ∀ χ : DirichletCharacter ℂ N, S χ ≠ 0 → χ (-1) = 1 := by
    intro χ hS
    have h0 : (χ (-1) - 1) * S χ = 0 := by linear_combination hneg χ
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hS)
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p * q) := ⟨(mul_pos hp.pos hq.pos).ne'⟩
  have hpN : p ∣ N := dvd_trans (dvd_mul_right p q) hpqN
  have hqN : q ∣ N := dvd_trans (dvd_mul_left q p) hpqN
  let f : DirichletCharacter ℂ N → ℂ := fun χ => star (χ (u : ZMod N)) * S χ
  have hinv_pq : (∑ χ ∈ D (p * q), f χ) = ((p * q).totient * B (p * q) u : ℂ) := by
    have h1 := FerrNextPrimitiveContrastAux.level_inversion hpqN P u
    dsimp only at h1
    rw [← hBeq (p * q)] at h1
    simpa [f, D, S, Nat.cast_mul] using h1
  have hinv_p : (∑ χ ∈ D p, f χ) = (p.totient * B p u : ℂ) := by
    have h1 := FerrNextPrimitiveContrastAux.level_inversion hpN P u
    dsimp only at h1
    rw [← hBeq p] at h1
    simpa [f, D, S, Nat.cast_mul] using h1
  have hinv_q : (∑ χ ∈ D q, f χ) = (q.totient * B q u : ℂ) := by
    have h1 := FerrNextPrimitiveContrastAux.level_inversion hqN P u
    dsimp only at h1
    rw [← hBeq q] at h1
    simpa [f, D, S, Nat.cast_mul] using h1
  have hinv_1 : (∑ χ ∈ D 1, f χ) = (P.card : ℂ) := by
    have h1 := FerrNextPrimitiveContrastAux.level_inversion (one_dvd N) P u
    dsimp only at h1
    have hB1 : (P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % 1 = (u : ZMod N).val % 1)).card = P.card := by
      simp [Nat.mod_one]
    rw [hB1, Nat.totient_one, Nat.cast_one, one_mul] at h1
    simpa [f, D, S] using h1
  let Epq := X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor = p * q)
  have hie : (∑ χ ∈ Epq, f χ) =
      (∑ χ ∈ D (p * q), f χ) + (∑ χ ∈ D 1, f χ) - (∑ χ ∈ D p, f χ) - (∑ χ ∈ D q, f χ) := by
    have hpoint : ∀ χ ∈ X,
        (if χ ∈ Epq then f χ else 0) =
        (if χ ∈ D (p * q) then f χ else 0) + (if χ ∈ D 1 then f χ else 0) -
        (if χ ∈ D p then f χ else 0) - (if χ ∈ D q then f χ else 0) := by
      intro χ hχ
      have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun h =>
        hpq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
      by_cases hpq_d : χ.conductor ∣ p * q
      · rcases FerrNextPrimitiveContrastAux.dvd_prime_mul_cases hp hq hpq hpq_d with h1 | hcp | hcq | hcpq
        · have hne_pq : χ.conductor ≠ p * q := by
            rw [h1]; have := hp.two_le; have := hq.two_le; nlinarith
          have hmem_pq : χ ∈ D (p * q) := Finset.mem_filter.mpr ⟨hχ, hpq_d⟩
          have hmem_1 : χ ∈ D 1 := Finset.mem_filter.mpr ⟨hχ, by rw [h1]⟩
          have hmem_p : χ ∈ D p := Finset.mem_filter.mpr ⟨hχ, by rw [h1]; exact one_dvd p⟩
          have hmem_q : χ ∈ D q := Finset.mem_filter.mpr ⟨hχ, by rw [h1]; exact one_dvd q⟩
          have hnot_epq : χ ∉ Epq := fun h => hne_pq (Finset.mem_filter.mp h).2
          simp [hnot_epq, hmem_pq, hmem_1, hmem_p, hmem_q]
        · have hne_pq : χ.conductor ≠ p * q := by
            rw [hcp]; have := hq.two_le; have := hp.pos; nlinarith
          have hnot_1 : χ ∉ D 1 := fun h => hp.ne_one (Nat.dvd_one.mp (by rw [← hcp]; exact (Finset.mem_filter.mp h).2))
          have hnot_q : χ ∉ D q := fun h => hpq ((hq.eq_one_or_self_of_dvd p (by rw [← hcp]; exact (Finset.mem_filter.mp h).2)).resolve_left hp.ne_one)
          have hmem_pq : χ ∈ D (p * q) := Finset.mem_filter.mpr ⟨hχ, hpq_d⟩
          have hmem_p : χ ∈ D p := Finset.mem_filter.mpr ⟨hχ, by rw [hcp]⟩
          have hnot_epq : χ ∉ Epq := fun h => hne_pq (Finset.mem_filter.mp h).2
          simp [hnot_epq, hmem_pq, hnot_1, hmem_p, hnot_q]
        · have hne_pq : χ.conductor ≠ p * q := by
            rw [hcq]; have := hp.two_le; have := hq.pos; nlinarith
          have hnot_1 : χ ∉ D 1 := fun h => hq.ne_one (Nat.dvd_one.mp (by rw [← hcq]; exact (Finset.mem_filter.mp h).2))
          have hnot_p : χ ∉ D p := fun h => hpq.symm ((hp.eq_one_or_self_of_dvd q (by rw [← hcq]; exact (Finset.mem_filter.mp h).2)).resolve_left hq.ne_one)
          have hmem_pq : χ ∈ D (p * q) := Finset.mem_filter.mpr ⟨hχ, hpq_d⟩
          have hmem_q : χ ∈ D q := Finset.mem_filter.mpr ⟨hχ, by rw [hcq]⟩
          have hnot_epq : χ ∉ Epq := fun h => hne_pq (Finset.mem_filter.mp h).2
          simp [hnot_epq, hmem_pq, hnot_1, hnot_p, hmem_q]
        · have hmem_epq : χ ∈ Epq := Finset.mem_filter.mpr ⟨hχ, hcpq⟩
          have hmem_pq : χ ∈ D (p * q) := Finset.mem_filter.mpr ⟨hχ, hpq_d⟩
          have hnot_1 : χ ∉ D 1 := fun h => by
            have hd := (Finset.mem_filter.mp h).2
            rw [hcpq] at hd
            have := Nat.dvd_one.mp hd
            have := hp.two_le; have := hq.two_le; nlinarith
          have hnot_p : χ ∉ D p := fun h => by
            have hd := (Finset.mem_filter.mp h).2
            rw [hcpq] at hd
            have hle := Nat.le_of_dvd hp.pos hd
            have := hq.two_le; have := hp.pos; nlinarith
          have hnot_q : χ ∉ D q := fun h => by
            have hd := (Finset.mem_filter.mp h).2
            rw [hcpq] at hd
            have hle := Nat.le_of_dvd hq.pos hd
            have := hp.two_le; have := hq.pos; nlinarith
          simp [hmem_epq, hmem_pq, hnot_1, hnot_p, hnot_q]
      · have hnot_epq : χ ∉ Epq := fun h => hpq_d (by rw [(Finset.mem_filter.mp h).2])
        have hnot_pq : χ ∉ D (p * q) := fun h => hpq_d (Finset.mem_filter.mp h).2
        have hnot_1 : χ ∉ D 1 := fun h => hpq_d (dvd_trans (Finset.mem_filter.mp h).2 (one_dvd _))
        have hnot_p : χ ∉ D p := fun h => hpq_d (dvd_trans (Finset.mem_filter.mp h).2 (dvd_mul_right p q))
        have hnot_q : χ ∉ D q := fun h => hpq_d (dvd_trans (Finset.mem_filter.mp h).2 (dvd_mul_left q p))
        simp [hnot_epq, hnot_pq, hnot_1, hnot_p, hnot_q]
    have hsum := Finset.sum_congr rfl hpoint
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
    have hsub : ∀ T : Finset (DirichletCharacter ℂ N), T ⊆ X → X.filter (fun χ => χ ∈ T) = T := by
      intro T hT
      ext χ; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hT h
    rw [hsub Epq (Finset.filter_subset _ _), hsub (D (p * q)) (Finset.filter_subset _ _),
      hsub (D 1) (Finset.filter_subset _ _), hsub (D p) (Finset.filter_subset _ _),
      hsub (D q) (Finset.filter_subset _ _)] at hsum
    exact hsum
  rw [hinv_pq, hinv_1, hinv_p, hinv_q] at hie
  have hsum_ne : (∑ χ ∈ Epq, f χ) ≠ 0 := by
    rw [hie]
    intro h0
    have heqC : (((p * q).totient * B (p * q) u + P.card : ℕ) : ℂ) =
        ((p.totient * B p u + q.totient * B q u : ℕ) : ℂ) := by
      push_cast
      linear_combination h0
    exact hne (Nat.cast_injective heqC)
  have hex : ∃ χ ∈ Epq, f χ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsum_ne (Finset.sum_eq_zero hall)
  obtain ⟨χ, hχEpq, hfne⟩ := hex
  have hSχ : S χ ≠ 0 := fun h0 => hfne (by simp [f, h0])
  exact ⟨χ, (Finset.mem_filter.mp hχEpq).1, (Finset.mem_filter.mp hχEpq).2, heven_of_ne χ hSχ, hSχ⟩
