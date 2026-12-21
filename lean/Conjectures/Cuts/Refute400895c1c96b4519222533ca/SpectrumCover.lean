import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MertensHarmonicBands

/- The additive indecomposability of the primes, OpenAI, Sections 5.3 to 5.5.
   We count distinct represented integers after deleting small summands and a set
   of exceptional negative coordinates. The weights here need no primality condition.
   We use the public Ostmann tail definitions and the logarithmic prime band bounds. -/

namespace E432

open Filter OAI.Ostmann Real

private theorem sp_distinct_count (A B : Set ℕ) (lo X : ℕ)
    (F : Finset ℤ) (bad : Finset ℕ) (G : Finset (ℤ × ℤ))
    (hG : ∀ x ∈ positiveSummandTail A lo X, ∀ y ∈ F,
      (x-y).toNat ∈ Finset.Ioc 0 X → (x-y).toNat ∉ bad → (x,y) ∈ G) :
    (sums A B ∩ Set.Icc 1 X).ncard ≤
      bad.card + (summandPrefix A lo).card * (summandPrefix B X).card +
        (summandPrefix A X).card * (summandPrefix B lo).card +
        (positiveSummandTail A lo X).card * ((negativeSummandTail B lo X) \ F).card +
        G.card := by
  classical
  let left := summandPrefix A lo ×ˢ summandPrefix B X
  let right := summandPrefix A X ×ˢ summandPrefix B lo
  let lost := positiveSummandTail A lo X ×ˢ (negativeSummandTail B lo X \ F)
  let addPair : ℕ × ℕ → ℕ := fun z => z.1 + z.2
  let subPair : ℤ × ℤ → ℕ := fun z => (z.1-z.2).toNat
  let allHits := bad ∪ left.image addPair ∪ right.image addPair ∪ lost.image subPair ∪
    G.image subPair
  have sub : sums A B ∩ Set.Icc 1 X ⊆ (allHits : Set ℕ) := by
    rintro z ⟨⟨x, hx, y, hy, rfl⟩, hpos, hxy⟩
    change x + y ∈ allHits
    simp only [allHits, Finset.mem_union]
    by_cases hbad : x + y ∈ bad
    · exact .inl (.inl (.inl (.inl hbad)))
    have hxl : x ∈ summandPrefix A X := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩
    have hyl : y ∈ summandPrefix B X := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy⟩
    by_cases hxs : x ≤ lo
    · have h' : x ∈ summandPrefix A lo :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩
      exact .inl (.inl (.inl (.inr (Finset.mem_image.mpr
        ⟨(x,y), Finset.mem_product.mpr ⟨h', hyl⟩, rfl⟩))))
    by_cases hys : y ≤ lo
    · have h' : y ∈ summandPrefix B lo :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy⟩
      exact .inl (.inl (.inr (Finset.mem_image.mpr
        ⟨(x,y), Finset.mem_product.mpr ⟨hxl, h'⟩, rfl⟩)))
    have hxt : (x : ℤ) ∈ positiveSummandTail A lo X := by
      refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega), hx⟩
    have hyt : -(y : ℤ) ∈ negativeSummandTail B lo X := by
      refine Finset.mem_image.mpr ⟨y, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega), hy⟩
    have he : ((x : ℤ) - -(y : ℤ)).toNat = x + y := by omega
    by_cases hyF : -(y : ℤ) ∈ F
    · exact .inr (Finset.mem_image.mpr
        ⟨(x,-(y : ℤ)), hG _ hxt _ hyF (by rw [he]; exact Finset.mem_Ioc.mpr ⟨hpos,hxy⟩) (by rwa [he]), he⟩)
    · exact .inl (.inr (Finset.mem_image.mpr
        ⟨(x,-(y : ℤ)), Finset.mem_product.mpr ⟨hxt, Finset.mem_sdiff.mpr ⟨hyt,hyF⟩⟩, he⟩))
  have hcard := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset] at hcard
  refine hcard.trans ?_
  dsimp only [allHits, left, right, lost]
  simp only [← Finset.card_product]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl Finset.card_image_le))
        Finset.card_image_le)) Finset.card_image_le)) Finset.card_image_le)

private theorem sp_window (L : ℝ) (hL : 10000 ≤ L) :
    32 * L ≤ exp L := by
  have h := Real.add_one_le_exp (L/2)
  have hv : (L/2)^2 ≤ exp (L/2)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have he : exp (L/2)^2 = exp L := by rw [sq, ← Real.exp_add]; ring_nf
  rw [he] at hv
  nlinarith only [hv, hL, mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hL)]

private theorem sp_bad_cost {n : ℕ} (p : Fin n → ℕ) (L : ℝ) (hL : 10000 ≤ L)
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (hp : ∀ i, p i ∈ logLogPrimeBand L) :
    ((∑ i, p i : ℕ) : ℝ) ≤ exp (exp L / 4) := by
  have hi : Function.Injective p := by
    intro i j h
    by_contra hne
    have hh : (p i).Coprime (p j) := hc hne
    rw [h, Nat.coprime_self] at hh
    exact (logLogPrimeBand_mem (hp j)).1.ne_one hh
  have hlarge : exp (9 / 10 * L) ≤ exp L / 8 := by
    have hv : (8 : ℝ) ≤ exp (L/10) := by
      linarith only [hL, Real.add_one_le_exp (L/10)]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
    refine (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hb : ∀ i, p i ≤ ⌊exp (exp L / 8)⌋₊ := by
    intro i
    obtain ⟨hpr, _, hu⟩ := logLogPrimeBand_mem (hp i)
    apply Nat.le_floor
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast hpr.pos : (0 : ℝ) < p i)]
    exact hu.trans hlarge
  let Q := ⌊exp (exp L / 8)⌋₊
  have hcard : n ≤ Q := by
    have hsub : Finset.univ.image p ⊆ Finset.Ioc 0 Q := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ioc.mpr ⟨(logLogPrimeBand_mem (hp i)).1.pos, hb i⟩
    simpa only [Finset.card_image_of_injective _ hi, Finset.card_univ,
      Fintype.card_fin, Nat.card_Ioc, Nat.sub_zero] using Finset.card_le_card hsub
  have hsum : ∑ i, p i ≤ Q * Q := by
    calc
      ∑ i, p i ≤ ∑ _i : Fin n, Q := Finset.sum_le_sum (fun i _ => hb i)
      _ = n * Q := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hq : (Q : ℝ) ≤ exp (exp L / 8) := Nat.floor_le (by positivity)
  refine (show ((∑ i, p i : ℕ) : ℝ) ≤ (Q:ℝ)*Q by exact_mod_cast hsum).trans ?_
  refine (mul_self_le_mul_self (by positivity) hq).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem sp_prefix_bound {L C H : ℝ} {M : ℕ} {A : Set ℕ}
    (hc : C ≤ exp L) (hM : 2 ≤ M)
    (hup : (M : ℝ) ≤ exp H) (hT : H ≤ exp L)
    (h : ((summandPrefix A M).card : ℝ) ≤ C * Real.sqrt M * Real.log M ^ 2) :
    ((summandPrefix A M).card : ℝ) ≤ exp (H / 2 + 3 * L) := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hl : log (M:ℝ) ≤ exp L :=
    ((log_le_iff_le_exp (by linarith : (0:ℝ) < M)).mpr hup).trans hT
  have hs : Real.sqrt M ≤ exp (H/2) := by rw [exp_half]; exact sqrt_le_sqrt hup
  refine h.trans ((mul_le_mul (mul_le_mul hc hs (by positivity) (exp_pos _).le)
    (pow_le_pow_left₀ (log_nonneg hM') hl 2) (sq_nonneg _) (by positivity)).trans ?_)
  rw [sq, ← exp_add, ← exp_add, ← exp_add]
  exact exp_le_exp.mpr (by linarith)

private theorem sp_remaining {A B : Set ℕ} {c C L : ℝ} {X Q : ℕ}
    (hL : 10000 ≤ L) (hc : 0 < c)
    (hCL : C ≤ exp L) (hcl : 8 / c ≤ exp L)
    (hX : (X:ℝ) = exp (exp L))
    (hQ : Q = ⌊exp (exp L / 2)⌋₊) (hQ2 : 2 ≤ Q)
    (hA₁ : ((summandPrefix A Q).card : ℝ) ≤ C * Real.sqrt Q * Real.log Q ^ 2)
    (hB₁ : ((summandPrefix B Q).card : ℝ) ≤ C * Real.sqrt Q * Real.log Q ^ 2)
    (hA₂ : ((summandPrefix A X).card : ℝ) ≤ C * Real.sqrt X * Real.log X ^ 2)
    (hB₂ : ((summandPrefix B X).card : ℝ) ≤ C * Real.sqrt X * Real.log X ^ 2)
    (hdense : c * (X:ℝ) / log X ≤ ((sums A B ∩ Set.Icc 1 X).ncard : ℝ))
    {F : Finset ℤ} {bad : Finset ℕ} {G : Finset (ℤ × ℤ)}
    (hF : (((negativeSummandTail B Q X \ F).card : ℝ)) ≤ exp (exp L / 4))
    (hbad : (bad.card : ℝ) ≤ (X : ℝ) * exp (-2*L))
    (hG : ∀ x ∈ positiveSummandTail A Q X, ∀ y ∈ F,
      (x-y).toNat ∈ Finset.Ioc 0 X → (x-y).toNat ∉ bad → (x,y) ∈ G) :
    c / 2 * (X:ℝ) * exp (-L) ≤ (G.card : ℝ) := by
  have hlow : (Q : ℝ) ≤ exp (exp L / 2) := by rw [hQ]; exact Nat.floor_le (exp_pos _).le
  have hhalf : exp L / 2 ≤ exp L := by linarith only [exp_pos L]
  have hQX : Q ≤ X := by
    have : (Q : ℝ) ≤ X := hlow.trans ((exp_le_exp.mpr hhalf).trans hX.ge)
    exact_mod_cast this
  have hX2 := hQ2.trans hQX
  have hAQ := sp_prefix_bound hCL hQ2 hlow hhalf hA₁
  have hBQ := sp_prefix_bound hCL hQ2 hlow hhalf hB₁
  have hAX := sp_prefix_bound hCL hX2 hX.le le_rfl hA₂
  have hBX := sp_prefix_bound hCL hX2 hX.le le_rfl hB₂
  have hE : ((positiveSummandTail A Q X).card : ℝ) ≤ exp (exp L / 2 + 3 * L) := by
    refine le_trans ?_ hAX
    rw [positiveSummandTail_card, summandPrefix_card_split A Q X hQX]
    exact_mod_cast Nat.le_add_left _ _
  have hpair : exp (exp L / 2 / 2 + 3 * L) * exp (exp L / 2 + 3 * L) ≤
      (X : ℝ) * exp (-2*L) := by
    rw [hX, ← exp_add, ← exp_add]
    exact exp_le_exp.mpr (by linarith only [sp_window L hL])
  have hdel : exp (exp L / 4) ≤ exp (exp L / 2 / 2 + 3 * L) :=
    exp_le_exp.mpr (by linarith)
  have hloss₁ := (mul_le_mul hAQ hBX (by positivity) (exp_pos _).le).trans hpair
  rw [mul_comm] at hpair
  have hloss₂ := (mul_le_mul hAX hBQ (by positivity) (exp_pos _).le).trans hpair
  have hloss₃ := (mul_le_mul hE (hF.trans hdel) (by positivity) (exp_pos _).le).trans hpair
  have hratio : 4 * ((X:ℝ) * exp (-2*L)) ≤ c / 2 * X * exp (-L) := by
    have hcl' := (div_le_iff₀ hc).mp hcl
    have htop : 4 ≤ c / 2 * exp L := by linarith only [hcl']
    calc
      _ ≤ c / 2 * exp L * ((X:ℝ) * exp (-2*L)) :=
        mul_le_mul_of_nonneg_right htop (by positivity)
      _ = c / 2 * X * (exp L * exp (-2*L)) := by ring
      _ = _ := by rw [← exp_add, show L + -2*L = -L by ring]
  have hnum := sp_distinct_count A B Q X F bad G hG
  have hnum' := Nat.cast_le (α := ℝ) |>.mpr hnum
  push_cast at hnum'
  rw [show log (X : ℝ) = exp L by rw [hX, log_exp], div_eq_mul_inv, ← exp_neg] at hdense
  linarith only [hnum', hbad, hloss₁, hloss₂, hloss₃, hratio, hdense]

private theorem sp_weighted_sum (E F : Finset ℤ) (w : ℤ → ℤ → ℝ)
    (h : ∀ x ∈ E, ∀ y ∈ F, 0 ≤ w x y) (L c X : ℝ) (hc : 0 < c) (hX : 0 < X)
    (hg : c * X * exp (-L) ≤
      (((E ×ˢ F).filter (fun z => exp (-L/20) ≤ w z.1 z.2)).card : ℝ)) :
    E.Nonempty ∧ F.Nonempty ∧ c * X ≤ exp (21 * L / 20) *
      ∑ x ∈ E, ∑ y ∈ F, w x y := by
  let G := (E ×ˢ F).filter (fun z => exp (-L/20) ≤ w z.1 z.2)
  have hg' : 0 < G.card := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < c * X * exp (-L)) hg
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hg'
  have hz' := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
  refine ⟨⟨_,hz'.1⟩, ⟨_,hz'.2⟩, ?_⟩
  have hsum : c * X * exp (-L) * exp (-L/20) ≤ ∑ x ∈ E, ∑ y ∈ F, w x y := by
    calc
      _ ≤ G.card * exp (-L/20) := mul_le_mul_of_nonneg_right hg (exp_pos _).le
      _ = ∑ _z ∈ G, exp (-L/20) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ G, w z.1 z.2 :=
        Finset.sum_le_sum (fun z hz => (Finset.mem_filter.mp hz).2)
      _ ≤ ∑ z ∈ E ×ˢ F, w z.1 z.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro z hz _
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
        exact h _ hx _ hy
      _ = _ := Finset.sum_product _ _ _
  calc
    _ = exp (21 * L / 20) * (c * X * exp (-L) * exp (-L/20)) := by
      rw [show exp (21 * L / 20) * (c * X * exp (-L) * exp (-L/20)) =
        c * X * (exp (21 * L / 20) * exp (-L) * exp (-L/20)) by ring,
        ← exp_add, ← exp_add, show 21 * L / 20 + -L + -L / 20 = 0 by ring, exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (exp_pos _).le

theorem spectrum_coverage {A B : Set ℕ} (h : Candidate A B) (hs : Sizes A B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ X : ℕ, (X : ℝ) = exp (exp L) →
      ∀ {n : ℕ} (p : Fin n → ℕ), Pairwise (fun i j => (p i).Coprime (p j)) →
      (∀ i, p i ∈ logLogPrimeBand L) →
      ∀ (Q : ℕ), Q = ⌊exp (exp L / 2)⌋₊ →
      ∀ F : Finset ℤ, (negativeSummandTail B Q X \ F).card ≤ (∑ i, p i) →
      ∀ (w : ℤ → ℤ → ℝ) (bad : Finset ℕ), (bad.card : ℝ) ≤ X * exp (-2*L) →
      (∀ x ∈ positiveSummandTail A Q X, ∀ y ∈ F, 0 ≤ w x y) →
      (∀ x ∈ positiveSummandTail A Q X, ∀ y ∈ F, (x-y).toNat ∈ Finset.Ioc 0 X → (x-y).toNat ∉ bad →
        exp (-L/20) ≤ w x y) →
      (positiveSummandTail A Q X).Nonempty ∧ F.Nonempty ∧
        c * X ≤ exp (21 * L / 20) * ∑ x ∈ positiveSummandTail A Q X, ∑ y ∈ F, w x y := by
  obtain ⟨c,hc,hd⟩ := h.dense
  obtain ⟨M,hM⟩ := eventually_atTop.1 hd
  obtain ⟨a,C,_,_,N,hN⟩ := hs
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (10000 : ℝ),
    tendsto_exp_atTop.eventually (eventually_ge_atTop C),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (8/c)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (2 * ((M + N + 2 : ℕ) : ℝ)))]
    with L hL hCL hcl hMNL
  intro X hX n p hc' hp Q hQ F hF w bad hbad hw hok
  have hmin : M+N+2 ≤ Q := by
    rw [hQ]
    apply Nat.le_floor
    exact (show (((M + N + 2 : ℕ) : ℝ)) ≤ exp L / 2 + 1 by linarith only [hMNL]).trans
      (Real.add_one_le_exp _)
  have hminX : M+N+2 ≤ X := by
    have : (((M + N + 2 : ℕ) : ℝ)) ≤ X := by
      rw [hX]
      linarith only [hMNL, Real.add_one_le_exp (exp L), exp_pos L]
    exact_mod_cast this
  have hQ2 : 2 ≤ Q := by omega
  obtain ⟨_,haq,_,hbq⟩ := hN Q (by omega) hQ2
  obtain ⟨_,hax,_,hbx⟩ := hN X (by omega) (by omega)
  have hloss := (Nat.cast_le (α := ℝ) |>.mpr hF).trans (sp_bad_cost p L hL hc' hp)
  apply sp_weighted_sum _ _ w hw L (c/2) X (by positivity) (by rw [hX]; positivity)
  refine sp_remaining hL hc hCL hcl hX hQ hQ2 haq hbq hax hbx
    (hM X (by omega)) hloss hbad ?_
  intro x hx y hy hI hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hok x hx y hy hI hn⟩

theorem spectrum_margin {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      18432 * exp (21 * L / 20 - (8/5)*(17/25 * L) + 2 * L^(3/4 : ℝ)) < c := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (-100 * log (c/18432)),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).eventually
      (eventually_ge_atTop 100)] with L hL hlog hq
  have hp : 0 < L := by linarith
  have hR : 100 * L^(3/4 : ℝ) ≤ L := by
    refine (mul_le_mul_of_nonneg_right hq (rpow_nonneg hp.le (3/4 : ℝ))).trans ?_
    change L ^ (1/4 : ℝ) * L ^ (3/4 : ℝ) ≤ L
    rw [← rpow_add hp, show (1:ℝ)/4 + 3/4 = 1 by norm_num, rpow_one]
  rw [mul_comm, ← lt_div_iff₀ (by norm_num : (0:ℝ) < 18432),
    ← lt_log_iff_exp_lt (by positivity : (0:ℝ) < c/18432)]
  linarith only [hR, hL, hlog]

theorem spectrum_contradiction (c L U X Q H : ℝ)
    (hc : 0 < c) (hu : 0 < U) (hx : 0 < X)
    (hQ : X / 4 ≤ Q^2) (hD : X + 1 + Q^2 ≤ 3 * X)
    (hH : (17 / 25) * L ≤ H)
    (hm : 18432 * exp (21 * L / 20 - (8/5)*(17/25 * L) + 2 * L^(3/4 : ℝ)) < c)
    (he : c * U * X * (Q / 16 * exp (-(L^(3/4 : ℝ)))) ^ 2 ≤
      exp (21 * L / 20) * (2 * U * exp (-(8/5)*H)) * (X + 1 + Q^2) ^ 2) :
    False := by
  let R := L^(3/4 : ℝ)
  let T := 21 * L / 20 - (8/5)*(17/25 * L)
  have hsq : X / 1024 * exp (-(2*R)) ≤ (Q / 16 * exp (-R)) ^ 2 := by
    rw [mul_pow, div_pow, sq (exp (-R)), ← exp_add, show -R + -R = -(2*R) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hQ]) (exp_pos _).le
  have hd := pow_le_pow_left₀ (by positivity : 0 ≤ X + 1 + Q^2) hD 2
  have hratio : c ≤ 18432 * exp (T + 2 * R) := by
    apply le_of_mul_le_mul_right _ (show 0 < U * X * (X / 1024 * exp (-(2*R))) by positivity)
    calc
      c * (U * X * (X / 1024 * exp (-(2*R)))) =
          c * U * X * (X / 1024 * exp (-(2*R))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c * U * X)
      _ ≤ _ := he
      _ ≤ exp (21 * L / 20) * (2 * U * exp (-(8/5)*H)) * (3 * X)^2 :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 18 * U * X^2 * exp (21 * L / 20 + -(8/5)*H) := by rw [exp_add]; ring
      _ ≤ 18 * U * X^2 * exp T := by
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold T; linarith only [hH]))
          (by positivity)
      _ = 18432 * exp (T + 2 * R) * (U * X * (X / 1024 * exp (-(2*R)))) := by
        rw [exp_add, exp_neg]
        field_simp
        ring
  exact (not_lt_of_ge hratio) hm

end E432
