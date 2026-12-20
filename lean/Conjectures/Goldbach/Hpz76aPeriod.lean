import Mathlib

private lemma modEq_prod (P : Finset ℕ) :
    ∀ (a b : ℕ), (∀ p ∈ P, Nat.Prime p) →
      (∀ p ∈ P, a ≡ b [MOD p]) → a ≡ b [MOD ∏ p ∈ P, p] := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      intro a b hp h
      show a % 1 = b % 1
      rw [Nat.mod_one, Nat.mod_one]
  | insert p T hpT ih =>
      intro a b hp h
      rw [Finset.prod_insert hpT]
      have hp' : Nat.Prime p := hp p (Finset.mem_insert_self p T)
      have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hq' : Nat.Prime q := hT q hq
        rw [hp'.coprime_iff_not_dvd]
        intro hdvd
        rcases hq'.eq_one_or_self_of_dvd p hdvd with h1 | h2
        · have := hp'.two_le
          omega
        · exact hpT (h2 ▸ hq)
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
      exact ⟨h p (Finset.mem_insert_self p T),
        ih a b hT (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

private lemma two_mul_mod_eq (p x : ℕ) :
    (2 * (x % p)) % p = (2 * x) % p := by
  have h : x % p ≡ x [MOD p] := Nat.mod_modEq x p
  have h2 : 2 * (x % p) ≡ 2 * x [MOD p] := h.mul_left 2
  exact h2

private lemma card_allowed (F : ℕ → Finset ℕ) (p : ℕ) (hp : Nat.Prime p) (h2p : 2 < p)
    (hF : F p ⊆ Finset.range p) :
    (Finset.univ.filter (fun v : Fin p => (2 * v.val) % p ∉ F p)).card =
      p - (F p).card := by
  classical
  have hodd : Odd p := hp.odd_iff.mpr (by omega)
  obtain ⟨k, rfl⟩ := hodd
  have hh : 2 * ((2 * k + 1 + 1) / 2) = 2 * k + 1 + 1 := by omega
  let h : ℕ := (2 * k + 1 + 1) / 2
  let dbl : Fin (2 * k + 1) → Fin (2 * k + 1) :=
    fun v => ⟨(2 * v.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  let inv : Fin (2 * k + 1) → Fin (2 * k + 1) :=
    fun v => ⟨(h * v.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hdbl_inv : ∀ v : Fin (2 * k + 1), dbl (inv v) = v := by
    intro v
    apply Fin.ext
    show (2 * ((h * v.val) % (2 * k + 1))) % (2 * k + 1) = v.val
    rw [two_mul_mod_eq]
    have hrw : 2 * (h * v.val) = (2 * h) * v.val := by ring
    rw [hrw, hh]
    have hsplit : (2 * k + 1 + 1) * v.val = v.val + (2 * k + 1) * v.val := by ring
    rw [hsplit, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt v.isLt
  have hinv_dbl : ∀ v : Fin (2 * k + 1), inv (dbl v) = v := by
    intro v
    apply Fin.ext
    show (h * ((2 * v.val) % (2 * k + 1))) % (2 * k + 1) = v.val
    have h' : (2 * v.val) % (2 * k + 1) ≡ 2 * v.val [MOD (2 * k + 1)] :=
      Nat.mod_modEq _ _
    have h2 : h * ((2 * v.val) % (2 * k + 1)) ≡ h * (2 * v.val) [MOD (2 * k + 1)] :=
      h'.mul_left h
    rw [h2]
    have hrw : h * (2 * v.val) = (2 * h) * v.val := by ring
    rw [hrw, hh]
    have hsplit : (2 * k + 1 + 1) * v.val = v.val + (2 * k + 1) * v.val := by ring
    rw [hsplit, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt v.isLt
  let Ffin : Finset (Fin (2 * k + 1)) :=
    Finset.univ.filter (fun v : Fin (2 * k + 1) => v.val ∈ F (2 * k + 1))
  have hFfin_card : Ffin.card = (F (2 * k + 1)).card := by
    symm
    apply Finset.card_bij
      (fun (r : ℕ) (hr : r ∈ F (2 * k + 1)) =>
        (⟨r, Finset.mem_range.mp (hF hr)⟩ : Fin (2 * k + 1)))
    · intro r hr
      simp only [Ffin, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr
    · intro r1 hr1 r2 hr2 heq
      exact congrArg Fin.val heq
    · intro v hv
      simp only [Ffin, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨v.val, hv, Fin.ext rfl⟩
  let B : Finset (Fin (2 * k + 1)) :=
    Finset.univ.filter (fun v : Fin (2 * k + 1) => (2 * v.val) % (2 * k + 1) ∉ F (2 * k + 1))
  have hcardB : B.card = (Finset.univ \ Ffin).card := by
    apply Finset.card_nbij' dbl inv
    · intro v hv
      simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, Ffin,
        Finset.mem_filter, dbl]
      exact hv
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, Ffin,
        Finset.mem_filter] at hs
      simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and]
      have hval : (2 * (inv s).val) % (2 * k + 1) = s.val := by
        have := congrArg Fin.val (hdbl_inv s)
        simpa [dbl] using this
      change (2 * (inv s).val) % (2 * k + 1) ∉ F (2 * k + 1)
      rw [hval]
      exact hs
    · intro v hv
      exact hinv_dbl v
    · intro s hs
      exact hdbl_inv s
  have hdiffcard : (Finset.univ \ Ffin).card = (2 * k + 1) - (F (2 * k + 1)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hFfin_card]
  rw [show (Finset.univ.filter (fun v : Fin (2 * k + 1) =>
      (2 * v.val) % (2 * k + 1) ∉ F (2 * k + 1))) = B from rfl, hcardB, hdiffcard]

theorem Conjectures.Goldbach.Hpz76aPeriod : (by
  classical
  exact
    ∀ (P : Finset ℕ) (F : ℕ → Finset ℕ) (n : ℕ),
      (∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ F p ⊆ Finset.range p) →
      let D := ∏ p ∈ P, p
      ((Finset.Ico n (n + D)).filter fun x => ∀ p ∈ P, (2 * x) % p ∉ F p).card =
        ∏ p ∈ P, (p - (F p).card)) := by
  classical
  intro P F n hP
  dsimp only
  set D : ℕ := ∏ p ∈ P, p with hD
  have hprime : ∀ p ∈ P, Nat.Prime p := fun p hp => (hP p hp).1
  have hgt2 : ∀ p ∈ P, 2 < p := fun p hp => (hP p hp).2.1
  have hFsub : ∀ p ∈ P, F p ⊆ Finset.range p := fun p hp => (hP p hp).2.2
  have hDpos : 0 < D := by
    rw [hD]
    exact Finset.prod_pos (fun p hp => (hprime p hp).pos)
  let S : Finset ℕ := (Finset.Ico n (n + D)).filter (fun x => ∀ p ∈ P, (2 * x) % p ∉ F p)
  let B : (q : P) → Finset (Fin q.val) := fun q =>
    Finset.univ.filter (fun v : Fin q.val => (2 * v.val) % q.val ∉ F q.val)
  let T : Finset ((q : P) → Fin q.val) := Fintype.piFinset B
  have hTcard : T.card = ∏ p ∈ P, (p - (F p).card) := by
    rw [show T = Fintype.piFinset B from rfl, Fintype.card_piFinset]
    have h1 : ∏ q : P, (B q).card = ∏ q : P, (q.val - (F q.val).card) := by
      apply Finset.prod_congr rfl
      intro q hq
      exact card_allowed F q.val (hprime q.val q.property) (hgt2 q.val q.property)
        (hFsub q.val q.property)
    rw [h1]
    exact (Finset.prod_subtype P (fun x => Iff.rfl) (fun p => p - (F p).card)).symm
  let imap : ℕ → ((q : P) → Fin q.val) := fun x q =>
    ⟨x % q.val, Nat.mod_lt _ (hprime q.val q.property).pos⟩
  have hcard : S.card = T.card := by
    apply Finset.card_nbij imap
    · intro x hx
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Ico] at hx
      obtain ⟨-, hcond⟩ := hx
      simp only [Finset.mem_coe, T, Fintype.mem_piFinset, B, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro q
      have hq := hcond q.val q.property
      show (2 * (imap x q).val) % q.val ∉ F q.val
      simp only [imap]
      rw [two_mul_mod_eq]
      exact hq
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      obtain ⟨hx1I, -⟩ := hx1
      obtain ⟨hx2I, -⟩ := hx2
      have hmod : ∀ p ∈ P, x1 ≡ x2 [MOD p] := by
        intro p hp
        have hfin : imap x1 ⟨p, hp⟩ = imap x2 ⟨p, hp⟩ := by rw [heq]
        exact congrArg Fin.val hfin
      have hDmod : x1 ≡ x2 [MOD D] := by
        rw [hD]
        exact modEq_prod P x1 x2 hprime hmod
      rcases le_total x1 x2 with hle | hle
      · have hdvd : D ∣ x2 - x1 := (Nat.modEq_iff_dvd' hle).mp hDmod
        have hlt : x2 - x1 < D := by
          have h1 := hx1I.2
          have h2 := hx2I.2
          omega
        have hzero : x2 - x1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      · have hdvd : D ∣ x1 - x2 := (Nat.modEq_iff_dvd' hle).mp hDmod.symm
        have hlt : x1 - x2 < D := by
          have h1 := hx1I.2
          have h2 := hx2I.2
          omega
        have hzero : x1 - x2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
    · intro u hu
      simp only [Finset.mem_coe, T, Fintype.mem_piFinset, B, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu
      let a : ℕ → ℕ := fun p => if hp : p ∈ P then (u ⟨p, hp⟩).val else 0
      have ha_lt : ∀ p ∈ P, a p < p := by
        intro p hp
        simp only [a, dif_pos hp]
        exact (u ⟨p, hp⟩).isLt
      have hsne : ∀ p ∈ P, p ≠ 0 := fun p hp => (hprime p hp).pos.ne'
      have hpair : (↑P : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p : ℕ => p)) := by
        intro p hpP q hqP hne
        have hp : Nat.Prime p := hprime p hpP
        have hq : Nat.Prime q := hprime q hqP
        change Nat.Coprime p q
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | h2
        · have := hp.two_le
          omega
        · exact hne h2
      let k := Nat.chineseRemainderOfFinset a (fun p : ℕ => p) P hsne hpair
      have hklt : k.val < D := by
        rw [hD]
        exact Nat.chineseRemainderOfFinset_lt_prod a (fun p : ℕ => p) hsne hpair
      have hkprop : ∀ p ∈ P, k.val % p = a p % p := fun p hp => k.property p hp
      have hkval : ∀ (p : ℕ) (hp : p ∈ P), k.val % p = (u ⟨p, hp⟩).val := by
        intro p hp
        rw [hkprop p hp, Nat.mod_eq_of_lt (ha_lt p hp)]
        have hae : a p = (u ⟨p, hp⟩).val := by simp only [a, dif_pos hp]
        rw [hae]
      let δ : ℕ := (k.val + D - n % D) % D
      let x : ℕ := n + δ
      have hδlt : δ < D := Nat.mod_lt _ hDpos
      have hxIco : x ∈ Finset.Ico n (n + D) := by
        simp only [Finset.mem_Ico, x]
        constructor <;> omega
      have hdm : D * (n / D) + n % D = n := Nat.div_add_mod n D
      have hEq1 : n + (k.val + D - n % D) = D * (n / D) + D + k.val := by
        have hle : n % D ≤ D := le_of_lt (Nat.mod_lt n hDpos)
        calc n + (k.val + D - n % D)
            = (D * (n / D) + n % D) + (k.val + D - n % D) := by rw [hdm]
          _ = D * (n / D) + D + k.val := by omega
      have hEqmod1 : (D * (n / D) + D + k.val) % D = k.val := by
        have hrw : D * (n / D) + D + k.val = k.val + D * (n / D + 1) := by ring
        rw [hrw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hklt]
      have hδmod : δ ≡ k.val + D - n % D [MOD D] := Nat.mod_modEq _ D
      have hstep1 : x ≡ n + (k.val + D - n % D) [MOD D] := by
        have h := Nat.ModEq.add_left n hδmod
        exact h
      have hstep2 : n + (k.val + D - n % D) ≡ k.val [MOD D] := by
        show (n + (k.val + D - n % D)) % D = k.val % D
        rw [hEq1, hEqmod1, Nat.mod_eq_of_lt hklt]
      have hxmod : x ≡ k.val [MOD D] := hstep1.trans hstep2
      have hDdiv : ∀ p ∈ P, p ∣ D := by
        intro p hp
        rw [hD]
        exact Finset.dvd_prod_of_mem (fun q => q) hp
      have hxmodp : ∀ p ∈ P, x % p = k.val % p := by
        intro p hp
        exact Nat.ModEq.of_dvd (hDdiv p hp) hxmod
      have hxcond : ∀ p ∈ P, (2 * x) % p ∉ F p := by
        intro p hp
        rw [← two_mul_mod_eq p x]
        rw [hxmodp p hp, hkval p hp]
        exact hu ⟨p, hp⟩
      refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_coe, S, Finset.mem_filter]
        exact ⟨hxIco, hxcond⟩
      · funext q
        apply Fin.ext
        show x % q.val = (u q).val
        rw [hxmodp q.val q.property, hkval q.val q.property]
  rw [← hTcard]
  exact hcard
