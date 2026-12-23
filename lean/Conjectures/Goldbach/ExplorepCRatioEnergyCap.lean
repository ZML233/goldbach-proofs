import Mathlib

private lemma char_norm_eq_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have hpow : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm_pow : ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos
  have hnn : 0 ≤ ‖χ (u : ZMod N)‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ < 1 ^ Fintype.card (ZMod N)ˣ :=
      pow_lt_pow_left₀ hlt hnn hpos.ne'
    simp only [one_pow] at this
    linarith
  · have : (1 : ℝ) ^ Fintype.card (ZMod N)ˣ < ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ :=
      pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
    simp only [one_pow] at this
    linarith

private lemma char_star_eq_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) : star (χ a) = χ a⁻¹ := by
  have hn : ‖χ a‖ = 1 := char_norm_eq_one χ ha
  have h1 : χ a * star (χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hn]; simp
  have h2 : χ a * χ a⁻¹ = 1 := by
    rw [← map_mul, mul_comm, (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl, map_one]
  have hne : χ a ≠ 0 := by
    intro hz; rw [hz, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma zmod_inv_unit {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) : IsUnit a⁻¹ := by
  obtain ⟨u, rfl⟩ := ha
  have hinv : (u : ZMod N)⁻¹ = (u⁻¹ : (ZMod N)ˣ) := by
    have h1 : (u : ZMod N)⁻¹ * (u : ZMod N) = 1 := (ZMod.inv_mul_eq_one_of_isUnit u.isUnit _).mpr rfl
    have h2 : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (u : ZMod N)⁻¹ = (u : ZMod N)⁻¹ * ((u : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = ((u : ZMod N)⁻¹ * (u : ZMod N)) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by ring
      _ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [h1, one_mul]
  rw [hinv]
  exact u⁻¹.isUnit

private lemma zmod_mul_inv_cancel_of_isUnit {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) :
    a * a⁻¹ = 1 := by
  rw [mul_comm]
  exact (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl

private lemma not_prime_of_mul_primes {m a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hm : m = a * b) :
    ¬ m.Prime := by
  intro hp
  have ha1 : a ≠ 1 := ha.ne_one
  have hmeq : m = a := (hp.dvd_iff_eq ha1).mp ⟨b, hm⟩
  have h1 : a * 1 = a * b := by rw [mul_one, ← hm, hmeq]
  have hb1 : b = 1 := (Nat.mul_left_cancel ha.pos h1).symm
  exact hb.ne_one hb1

theorem Conjectures.Goldbach.ExplorepCRatioEnergyCap : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime)
    let B := I.filter (fun m => m.Prime)
    let Q := I.filter (fun m => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b)
    let A := B ∪ Q
    let F := fun (S : Finset ℕ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ S, χ m
    let d := (N.totient : ℝ)
    (∑ χ : DirichletCharacter ℂ N, ‖F B χ‖^2 * ‖F Q χ‖^2) ≤
      d * (B.card : ℝ) * (Q.card : ℝ) * min ((B.card : ℝ)/2) (Q.card : ℝ)) := by
  classical
  intro N hNe hN _hEven I B Q A F d
  have hI_props : ∀ m ∈ I, m < N ∧ N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N ∧ (N - m).Prime := by
    intro m hm; simpa only [I, Finset.mem_filter, Finset.mem_range] using hm
  have hB_unit : ∀ b ∈ B, IsUnit (b : ZMod N) := fun b hb =>
    (ZMod.isUnit_iff_coprime b N).mpr (hI_props b (Finset.mem_filter.mp hb).1).2.2.2.1
  have hQ_unit : ∀ u ∈ Q, IsUnit (u : ZMod N) := fun u hu =>
    (ZMod.isUnit_iff_coprime u N).mpr (hI_props u (Finset.mem_filter.mp hu).1).2.2.2.1
  let r : ℕ × ℕ → ZMod N := fun bu => (bu.2 : ZMod N) * (bu.1 : ZMod N)⁻¹
  have hr_unit : ∀ p ∈ B ×ˢ Q, IsUnit (r p) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hb, hu⟩
    exact (hQ_unit p.2 hu).mul (zmod_inv_unit (hB_unit p.1 hb))
  let c : ZMod N → ℕ := fun t => ((B ×ˢ Q).filter (fun p => r p = t)).card
  -- Step 1: Orthogonality identity
  have horth_c :
      ((∑ χ : DirichletCharacter ℂ N, ‖F B χ‖ ^ 2 * ‖F Q χ‖ ^ 2 : ℝ) : ℂ) =
      (N.totient : ℂ) * ∑ t : ZMod N, ((c t : ℕ) : ℂ) ^ 2 := by
    push_cast
    have hterm : ∀ χ : DirichletCharacter ℂ N,
        ((‖F B χ‖ : ℂ) ^ 2 * (‖F Q χ‖ : ℂ) ^ 2) =
        ∑ p₁ ∈ B ×ˢ Q, ∑ p₂ ∈ B ×ˢ Q, χ (r p₁)⁻¹ * χ (r p₂) := by
      intro χ
      have hBsq : ((‖F B χ‖ : ℂ) ^ 2) = F B χ * star (F B χ) := by
        rw [Complex.star_def, Complex.mul_conj']
      have hQsq : ((‖F Q χ‖ : ℂ) ^ 2) = F Q χ * star (F Q χ) := by
        rw [Complex.star_def, Complex.mul_conj']
      have hpair : star (F B χ) * F Q χ = ∑ p ∈ B ×ˢ Q, χ (r p) := by
        dsimp only [F]
        rw [star_sum, Finset.sum_mul, Finset.sum_product]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [char_star_eq_inv χ (hB_unit b hb), ← map_mul, mul_comm]
      have hpair_star : F B χ * star (F Q χ) = ∑ p ∈ B ×ˢ Q, χ (r p)⁻¹ := by
        have h1 : F B χ * star (F Q χ) = star (star (F B χ) * F Q χ) := by
          rw [star_mul, star_star, mul_comm]
        rw [h1, hpair, star_sum]
        refine Finset.sum_congr rfl fun p hp => char_star_eq_inv χ (hr_unit p hp)
      calc ((‖F B χ‖ : ℂ) ^ 2 * (‖F Q χ‖ : ℂ) ^ 2)
          = (F B χ * star (F Q χ)) * (star (F B χ) * F Q χ) := by rw [hBsq, hQsq]; ring
        _ = (∑ p₁ ∈ B ×ˢ Q, χ (r p₁)⁻¹) * (∑ p₂ ∈ B ×ˢ Q, χ (r p₂)) := by rw [hpair_star, hpair]
        _ = ∑ p₁ ∈ B ×ˢ Q, ∑ p₂ ∈ B ×ˢ Q, χ (r p₁)⁻¹ * χ (r p₂) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hcomm2 :
        (∑ p₁ ∈ B ×ˢ Q, ∑ χ : DirichletCharacter ℂ N, ∑ p₂ ∈ B ×ˢ Q, χ (r p₁)⁻¹ * χ (r p₂)) =
        ∑ p₁ ∈ B ×ˢ Q, ∑ p₂ ∈ B ×ˢ Q, ∑ χ : DirichletCharacter ℂ N, χ (r p₁)⁻¹ * χ (r p₂) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm2]
    have heval :
        (∑ p₁ ∈ B ×ˢ Q, ∑ p₂ ∈ B ×ˢ Q, ∑ χ : DirichletCharacter ℂ N, χ (r p₁)⁻¹ * χ (r p₂)) =
        (N.totient : ℂ) * ∑ p₁ ∈ B ×ˢ Q, ∑ p₂ ∈ B ×ˢ Q, if r p₁ = r p₂ then (1 : ℂ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hr_unit p₁ hp₁) (r p₂)]
      split_ifs <;> simp
    rw [heval]
    congr 1
    have hgroup :
        (∑ p₁ ∈ B ×ˢ Q, ∑ p₂ ∈ B ×ˢ Q, if r p₁ = r p₂ then (1 : ℂ) else 0) =
        ∑ t : ZMod N, ((c t : ℕ) : ℂ) ^ 2 := by
      have hfib : ∀ t : ZMod N,
          ((c t : ℕ) : ℂ) = ∑ p ∈ B ×ˢ Q, if r p = t then (1 : ℂ) else 0 := by
        intro t; dsimp only [c]; rw [Finset.card_filter]; simp
      have hsq : ∀ t : ZMod N,
          ((c t : ℕ) : ℂ) ^ 2 = ∑ p₁ ∈ B ×ˢ Q, ∑ p₂ ∈ B ×ˢ Q,
            if r p₁ = t ∧ r p₂ = t then (1 : ℂ) else 0 := by
        intro t
        rw [sq, hfib t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        split_ifs <;> simp_all
      simp_rw [hsq]
      symm
      rw [Finset.sum_comm]
      trans ∑ p₁ ∈ B ×ˢ Q, ∑ p₂ ∈ B ×ˢ Q, ∑ t : ZMod N, if r p₁ = t ∧ r p₂ = t then (1 : ℂ) else 0
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
        by_cases heq : r p₁ = r p₂
        · rw [if_pos heq]
          have h1 : (∑ t : ZMod N, if r p₁ = t ∧ r p₂ = t then (1 : ℂ) else 0) =
              ∑ t : ZMod N, if t = r p₁ then (1 : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : t = r p₁
            · subst ht; simp [heq]
            · simp [ht, Ne.symm ht]
          rw [h1, Finset.sum_ite_eq']
          simp
        · rw [if_neg heq]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact heq (h1.trans h2.symm)
    exact hgroup
  have horth_r :
      (∑ χ : DirichletCharacter ℂ N, ‖F B χ‖ ^ 2 * ‖F Q χ‖ ^ 2) =
      d * ∑ t : ZMod N, (c t : ℝ) ^ 2 := by
    have hre := congrArg Complex.re horth_c
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    have hrhs : ((N.totient : ℂ) * ∑ t : ZMod N, ((c t : ℕ) : ℂ) ^ 2) =
        ((d * ∑ t : ZMod N, (c t : ℝ) ^ 2 : ℝ) : ℂ) := by
      dsimp only [d]; push_cast; rfl
    rw [hrhs, Complex.ofReal_re]
  -- Step 2: Sum of c t equals |B| * |Q|
  have hsum_c : (∑ t : ZMod N, c t) = B.card * Q.card := by
    have hfib : ∀ t : ZMod N, c t = ∑ p ∈ B ×ˢ Q, if r p = t then 1 else 0 := fun t =>
      Finset.card_filter _ _
    simp_rw [hfib]
    rw [Finset.sum_comm]
    have h1 : ∀ p ∈ B ×ˢ Q, (∑ t : ZMod N, if r p = t then (1 : ℕ) else 0) = 1 := by
      intro p _
      have : (∑ t : ZMod N, if r p = t then (1 : ℕ) else 0) =
          ∑ t : ZMod N, if t = r p then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun t _ => by
          by_cases h : r p = t
          · subst h; simp
          · simp [h, Ne.symm h]
      rw [this, Finset.sum_ite_eq']; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product]
  -- Step 3: Upper bounds on c t
  have hc_le_Q : ∀ t : ZMod N, c t ≤ Q.card := by
    intro t
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    · intro p₁ hp₁ p₂ hp₂ hsnd
      have hp₁' := Finset.mem_filter.mp hp₁
      have hp₂' := Finset.mem_filter.mp hp₂
      have hprod₁ := Finset.mem_product.mp hp₁'.1
      have hprod₂ := Finset.mem_product.mp hp₂'.1
      have hreq : (p₁.2 : ZMod N) * (p₁.1 : ZMod N)⁻¹ = (p₂.2 : ZMod N) * (p₂.1 : ZMod N)⁻¹ :=
        hp₁'.2.trans hp₂'.2.symm
      rw [hsnd] at hreq
      have hu := hQ_unit p₂.2 hprod₂.2
      have hinv_eq : (p₁.1 : ZMod N)⁻¹ = (p₂.1 : ZMod N)⁻¹ := by
        have h1 := congrArg (fun x => (p₂.2 : ZMod N)⁻¹ * x) hreq
        rw [← mul_assoc, ← mul_assoc, (ZMod.inv_mul_eq_one_of_isUnit hu _).mpr rfl, one_mul, one_mul] at h1
        exact h1
      have hbeq : (p₁.1 : ZMod N) = (p₂.1 : ZMod N) := by
        have hb₁ := hB_unit p₁.1 hprod₁.1
        have hb₂ := hB_unit p₂.1 hprod₂.1
        calc (p₁.1 : ZMod N) = (p₁.1 : ZMod N) * ((p₂.1 : ZMod N)⁻¹ * (p₂.1 : ZMod N)) := by
              rw [(ZMod.inv_mul_eq_one_of_isUnit hb₂ _).mpr rfl, mul_one]
          _ = ((p₁.1 : ZMod N) * (p₁.1 : ZMod N)⁻¹) * (p₂.1 : ZMod N) := by rw [← hinv_eq]; ring
          _ = (p₂.1 : ZMod N) := by rw [zmod_mul_inv_cancel_of_isUnit hb₁, one_mul]
      have hlt₁ : p₁.1 < N := (hI_props p₁.1 (Finset.mem_filter.mp hprod₁.1).1).1
      have hlt₂ : p₂.1 < N := (hI_props p₂.1 (Finset.mem_filter.mp hprod₂.1).1).1
      have hfsteq : p₁.1 = p₂.1 := by
        have hv := congrArg ZMod.val hbeq
        rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      exact Prod.ext hfsteq hsnd
  have hc_le_halfB : ∀ t : ZMod N, 2 * c t ≤ B.card := by
    intro t
    let St := (B ×ˢ Q).filter (fun p => r p = t)
    let Im := St.image Prod.fst
    have hcard_Im : Im.card = c t := by
      refine Finset.card_image_of_injOn ?_
      intro p₁ hp₁ p₂ hp₂ hfst
      have hp₁' := Finset.mem_filter.mp hp₁
      have hp₂' := Finset.mem_filter.mp hp₂
      have hprod₁ := Finset.mem_product.mp hp₁'.1
      have hprod₂ := Finset.mem_product.mp hp₂'.1
      have hreq : (p₁.2 : ZMod N) * (p₁.1 : ZMod N)⁻¹ = (p₂.2 : ZMod N) * (p₂.1 : ZMod N)⁻¹ :=
        hp₁'.2.trans hp₂'.2.symm
      rw [hfst] at hreq
      have hb := hB_unit p₂.1 hprod₂.1
      have hueq : (p₁.2 : ZMod N) = (p₂.2 : ZMod N) := by
        have h1 := congrArg (fun x => x * (p₂.1 : ZMod N)) hreq
        rw [mul_assoc, mul_assoc, (ZMod.inv_mul_eq_one_of_isUnit hb _).mpr rfl, mul_one, mul_one] at h1
        exact h1
      have hlt₁ : p₁.2 < N := (hI_props p₁.2 (Finset.mem_filter.mp hprod₁.2).1).1
      have hlt₂ : p₂.2 < N := (hI_props p₂.2 (Finset.mem_filter.mp hprod₂.2).1).1
      have hsndeq : p₁.2 = p₂.2 := by
        have hv := congrArg ZMod.val hueq
        rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      exact Prod.ext hfst hsndeq
    let ImRef := Im.image (fun b => N - b)
    have hIm_sub : Im ⊆ B := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hRef_sub : ImRef ⊆ B := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have hbB : b ∈ B := hIm_sub hb
      have hbI : b ∈ I := (Finset.mem_filter.mp hbB).1
      have hbP : b.Prime := (Finset.mem_filter.mp hbB).2
      have hbp := hI_props b hbI
      refine Finset.mem_filter.mpr ⟨?_, hbp.2.2.2.2⟩
      simp only [I, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · exact (Nat.coprime_self_sub_left (by omega)).mpr hbp.2.2.2.1
      · have : N - (N - b) = b := by omega
        rw [this]; exact hbP
    have hcard_Ref : ImRef.card = Im.card := by
      refine Finset.card_image_of_injOn ?_
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 : b₁ < N := (hI_props b₁ (Finset.mem_filter.mp (hIm_sub hb₁)).1).1
      have h2 : b₂ < N := (hI_props b₂ (Finset.mem_filter.mp (hIm_sub hb₂)).1).1
      dsimp only at heq
      omega
    have hdisj : Disjoint Im ImRef := by
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      obtain ⟨b', hb', hbeq⟩ := Finset.mem_image.mp hb₂
      obtain ⟨p₁, hp₁, hp₁_eq⟩ := Finset.mem_image.mp hb₁
      obtain ⟨p₂, hp₂, hp₂_eq⟩ := Finset.mem_image.mp hb'
      have hp₁' := Finset.mem_filter.mp hp₁
      have hp₂' := Finset.mem_filter.mp hp₂
      have hprod₁ := Finset.mem_product.mp hp₁'.1
      have hprod₂ := Finset.mem_product.mp hp₂'.1
      have hb₁_lt : p₁.1 < N := (hI_props p₁.1 (Finset.mem_filter.mp hprod₁.1).1).1
      have hb₂_lt : p₂.1 < N := (hI_props p₂.1 (Finset.mem_filter.mp hprod₂.1).1).1
      have hsum_b : p₁.1 + p₂.1 = N := by omega
      have hneg_b : (p₁.1 : ZMod N) = -(p₂.1 : ZMod N) := by
        have h0 : ((p₁.1 + p₂.1 : ℕ) : ZMod N) = 0 := by rw [hsum_b, ZMod.natCast_self]
        rw [Nat.cast_add] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hreq : (p₁.2 : ZMod N) * (p₁.1 : ZMod N)⁻¹ = (p₂.2 : ZMod N) * (p₂.1 : ZMod N)⁻¹ :=
        hp₁'.2.trans hp₂'.2.symm
      have hb₁_u := hB_unit p₁.1 hprod₁.1
      have hb₂_u := hB_unit p₂.1 hprod₂.1
      have hu_neg : (p₁.2 : ZMod N) = -(p₂.2 : ZMod N) := by
        have h1 := congrArg (fun x => x * (p₁.1 : ZMod N)) hreq
        rw [mul_assoc, (ZMod.inv_mul_eq_one_of_isUnit hb₁_u _).mpr rfl, mul_one] at h1
        rw [hneg_b, mul_neg, mul_assoc, (ZMod.inv_mul_eq_one_of_isUnit hb₂_u _).mpr rfl, mul_one] at h1
        exact h1
      have hu₁_props := hI_props p₁.2 (Finset.mem_filter.mp hprod₁.2).1
      have hu₂_props := hI_props p₂.2 (Finset.mem_filter.mp hprod₂.2).1
      have hsum0 : ((p₁.2 + p₂.2 : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_add, hu_neg, neg_add_cancel]
      have hdvd : N ∣ p₁.2 + p₂.2 := (ZMod.natCast_eq_zero_iff (p₁.2 + p₂.2) N).mp hsum0
      obtain ⟨k, hk⟩ := hdvd
      have hk1 : k = 1 := by
        have : k < 2 := by nlinarith [hu₁_props.1, hu₂_props.1]
        have : 0 < k := by nlinarith [hu₁_props.2.1, hu₂_props.2.1]
        omega
      rw [hk1, mul_one] at hk
      have hp₂_eq_sub : p₂.2 = N - p₁.2 := by omega
      have hp₂_prime : p₂.2.Prime := hp₂_eq_sub ▸ hu₁_props.2.2.2.2
      obtain ⟨q₁, q₂, hq₁, hq₂, hmul⟩ := (Finset.mem_filter.mp hprod₂.2).2
      exact not_prime_of_mul_primes hq₁ hq₂ hmul hp₂_prime
    have hunion : (Im ∪ ImRef).card ≤ B.card :=
      Finset.card_le_card (Finset.union_subset hIm_sub hRef_sub)
    rw [Finset.card_union_of_disjoint hdisj, hcard_Ref, hcard_Im] at hunion
    omega
  -- Step 4: Combine bounds
  rw [horth_r]
  have hc_real : ∀ t : ZMod N, (c t : ℝ) ≤ min ((B.card : ℝ) / 2) (Q.card : ℝ) := by
    intro t
    refine le_min ?_ ?_
    · have h1 : (2 * c t : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc_le_halfB t
      linarith
    · exact_mod_cast hc_le_Q t
  have hsq_sum : (∑ t : ZMod N, (c t : ℝ) ^ 2) ≤
      (B.card : ℝ) * (Q.card : ℝ) * min ((B.card : ℝ) / 2) (Q.card : ℝ) := by
    calc (∑ t : ZMod N, (c t : ℝ) ^ 2)
        ≤ ∑ t : ZMod N, (c t : ℝ) * min ((B.card : ℝ) / 2) (Q.card : ℝ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hc_real t) (Nat.cast_nonneg _)
      _ = (∑ t : ZMod N, (c t : ℝ)) * min ((B.card : ℝ) / 2) (Q.card : ℝ) := by
          rw [← Finset.sum_mul]
      _ = (B.card : ℝ) * (Q.card : ℝ) * min ((B.card : ℝ) / 2) (Q.card : ℝ) := by
          have hs : (∑ t : ZMod N, (c t : ℝ)) = (B.card : ℝ) * (Q.card : ℝ) := by
            exact_mod_cast hsum_c
          rw [hs]
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  calc d * ∑ t : ZMod N, (c t : ℝ) ^ 2
      ≤ d * ((B.card : ℝ) * (Q.card : ℝ) * min ((B.card : ℝ) / 2) (Q.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq_sum hd0
    _ = d * (B.card : ℝ) * (Q.card : ℝ) * min ((B.card : ℝ) / 2) (Q.card : ℝ) := by ring
