import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

private lemma eq_of_mem_Ico_add_of_mod_eq {m W q₁ q₂ : ℕ}
    (hq₁ : q₁ ∈ Finset.Ico m (m + W)) (hq₂ : q₂ ∈ Finset.Ico m (m + W))
    (hmod : q₁ % W = q₂ % W) : q₁ = q₂ := by
  have h1 := Finset.mem_Ico.mp hq₁
  have h2 := Finset.mem_Ico.mp hq₂
  have hd1 := Nat.div_add_mod q₁ W
  have hd2 := Nat.div_add_mod q₂ W
  rcases lt_trichotomy (q₁ / W) (q₂ / W) with hlt | heq | hgt
  · have hmul : W * (q₁ / W + 1) ≤ W * (q₂ / W) := Nat.mul_le_mul_left W hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · rw [heq] at hd1
    omega
  · have hmul : W * (q₂ / W + 1) ≤ W * (q₁ / W) := Nat.mul_le_mul_left W hgt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

private lemma filter_Ico_add_modEq_eq_singleton (m W a : ℕ) (hW : 0 < W) (ha : a < W) :
    (Finset.Ico m (m + W)).filter (fun q => q % W = a) = {m + (a + W - m % W) % W} := by
  set r := (a + W - m % W) % W with hr_def
  have hr_lt : r < W := Nat.mod_lt _ hW
  have hm_lt : m % W < W := Nat.mod_lt m hW
  have hr_mod : (m + r) % W = a := by
    have hstep1 : (m + r) % W = (m % W + (a + W - m % W)) % W := by
      rw [hr_def, Nat.add_mod m ((a + W - m % W) % W), Nat.mod_mod (a + W - m % W),
        Nat.add_mod (m % W) (a + W - m % W), Nat.mod_mod m]
    have hstep2 : m % W + (a + W - m % W) = a + W := by omega
    rw [hstep1, hstep2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have hr_mem : m + r ∈ Finset.Ico m (m + W) := by
    rw [Finset.mem_Ico]
    omega
  ext q
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hqIco, hqmod⟩
    exact eq_of_mem_Ico_add_of_mod_eq hqIco hr_mem (hqmod.trans hr_mod.symm)
  · rintro rfl
    exact ⟨hr_mem, hr_mod⟩

private lemma card_Ico_add_modEq (m W a : ℕ) (hW : 0 < W) (ha : a < W) :
    ((Finset.Ico m (m + W)).filter fun q => q % W = a).card = 1 := by
  rw [filter_Ico_add_modEq_eq_singleton m W a hW ha, Finset.card_singleton]

private lemma card_Ico_add_mul_modEq (m k W a : ℕ) (hW : 0 < W) (ha : a < W) :
    ((Finset.Ico m (m + k * W)).filter fun q => q % W = a).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico m (m + (k + 1) * W) =
        Finset.Ico m (m + k * W) ∪ Finset.Ico (m + k * W) (m + k * W + W) := by
      have heq : m + (k + 1) * W = m + k * W + W := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [heq]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right m (k * W))
        (Nat.le_add_right (m + k * W) W)).symm
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive m (m + k * W) _)),
      ih, card_Ico_add_modEq (m + k * W) W a hW ha]

private lemma card_Ico_modEq_bounds (A C W a : ℕ) (hW : 0 < W) (ha : a < W) :
    ((C - A) / W : ℕ) ≤ ((Finset.Ico A C).filter fun q => q % W = a).card ∧
    ((Finset.Ico A C).filter fun q => q % W = a).card ≤ (C - A) / W + 1 := by
  by_cases hCA : C ≤ A
  · rw [Finset.Ico_eq_empty_of_le hCA, Nat.sub_eq_zero_of_le hCA]
    simp
  · have hAC : A ≤ C := le_of_not_ge hCA
    set k := (C - A) / W
    have hdiv : W * k + (C - A) % W = C - A := Nat.div_add_mod (C - A) W
    have hrem : (C - A) % W < W := Nat.mod_lt (C - A) hW
    have hlo : A + k * W ≤ C := by
      have hmul : k * W ≤ C - A := by
        rw [Nat.mul_comm]
        omega
      omega
    have hhi : C ≤ A + (k + 1) * W := by
      have hmul : C - A < (k + 1) * W := by
        rw [Nat.succ_mul, Nat.mul_comm k W]
        omega
      omega
    constructor
    · calc
        k = ((Finset.Ico A (A + k * W)).filter fun q => q % W = a).card :=
          (card_Ico_add_mul_modEq A k W a hW ha).symm
        _ ≤ ((Finset.Ico A C).filter fun q => q % W = a).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hlo))
    · calc
        ((Finset.Ico A C).filter fun q => q % W = a).card
          ≤ ((Finset.Ico A (A + (k + 1) * W)).filter fun q => q % W = a).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hhi))
        _ = k + 1 := card_Ico_add_mul_modEq A (k + 1) W a hW ha

lemma card_Ioc_modEq_bounds (A B W a : ℕ) (hW : 0 < W) (ha : a < W) :
    ((B - A) / W : ℕ) ≤ ((Finset.Ioc A B).filter fun q => q % W = a).card ∧
    ((Finset.Ioc A B).filter fun q => q % W = a).card ≤ (B - A) / W + 1 := by
  have hIoc : Finset.Ioc A B = Finset.Ico (A + 1) (B + 1) := by
    ext q
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hIoc, ← Nat.succ_sub_succ B A]
  exact card_Ico_modEq_bounds (A + 1) (B + 1) W a hW ha

private lemma card_modEq_coprime_eq_card_units_fiber {W d a : ℕ}
    [NeZero W] [NeZero d] (hd : d ∣ W) (ha : a < d) (hcop : Nat.Coprime a d) :
    ((Finset.range W).filter fun b => b % d = a ∧ Nat.Coprime b W).card =
      ((Finset.univ : Finset (ZMod W)ˣ).filter fun v =>
        ZMod.unitsMap hd v = ((ZMod.isUnit_iff_coprime a d).mpr hcop).unit).card := by
  set ua : (ZMod d)ˣ := ((ZMod.isUnit_iff_coprime a d).mpr hcop).unit
  have hua : (ua : ZMod d) = (a : ZMod d) := IsUnit.unit_spec _
  refine Finset.card_bij
    (fun b hb => ((ZMod.isUnit_iff_coprime b W).mpr (Finset.mem_filter.mp hb).2.2).unit)
    ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    apply Units.ext
    change ZMod.castHom hd (ZMod d)
      ((((ZMod.isUnit_iff_coprime b W).mpr hb.2.2).unit : (ZMod W)ˣ) : ZMod W) = (ua : ZMod d)
    rw [IsUnit.unit_spec, map_natCast, hua, ZMod.natCast_eq_natCast_iff]
    change b % d = a % d
    rw [hb.2.1, Nat.mod_eq_of_lt ha]
  · intro b₁ hb₁ b₂ hb₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hb₁ hb₂
    have hval : (((((ZMod.isUnit_iff_coprime b₁ W).mpr hb₁.2.2).unit : (ZMod W)ˣ) : ZMod W)) =
        (((((ZMod.isUnit_iff_coprime b₂ W).mpr hb₂.2.2).unit : (ZMod W)ˣ) : ZMod W)) :=
      congrArg Units.val heq
    rw [IsUnit.unit_spec, IsUnit.unit_spec, ZMod.natCast_eq_natCast_iff] at hval
    change b₁ % W = b₂ % W at hval
    rw [Nat.mod_eq_of_lt hb₁.1, Nat.mod_eq_of_lt hb₂.1] at hval
    exact hval
  · intro v hv
    rw [Finset.mem_filter] at hv
    set b : ℕ := (v : ZMod W).val
    have hb_lt : b < W := ZMod.val_lt (v : ZMod W)
    have hb_cast : (b : ZMod W) = (v : ZMod W) := ZMod.natCast_zmod_val (v : ZMod W)
    have hb_cop : Nat.Coprime b W := by
      rw [← ZMod.isUnit_iff_coprime, hb_cast]
      exact v.isUnit
    have hb_mod : b % d = a := by
      have hv_eq : ZMod.castHom hd (ZMod d) (v : ZMod W) = (ua : ZMod d) :=
        congrArg Units.val hv.2
      rw [← hb_cast, map_natCast, hua, ZMod.natCast_eq_natCast_iff] at hv_eq
      change b % d = a % d at hv_eq
      rw [Nat.mod_eq_of_lt ha] at hv_eq
      exact hv_eq
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_mod, hb_cop⟩, ?_⟩
    apply Units.ext
    rw [IsUnit.unit_spec, hb_cast]

private lemma card_units_fiber_eq {W d : ℕ} [NeZero W] (hd : d ∣ W) (u₁ u₂ : (ZMod d)ˣ) :
    ((Finset.univ : Finset (ZMod W)ˣ).filter fun v => ZMod.unitsMap hd v = u₁).card =
      ((Finset.univ : Finset (ZMod W)ˣ).filter fun v => ZMod.unitsMap hd v = u₂).card := by
  obtain ⟨v₀, hv₀⟩ := ZMod.unitsMap_surjective hd (u₂ * u₁⁻¹)
  refine Finset.card_bij (fun v _ => v₀ * v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [map_mul, hv₀, hv.2, mul_assoc, inv_mul_cancel, mul_one]
  · intro v₁ _ v₂ _ heq
    exact mul_left_cancel heq
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨v₀⁻¹ * w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [map_mul, map_inv, hv₀, hw.2, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    · rw [← mul_assoc, mul_inv_cancel, one_mul]

lemma card_modEq_coprime_fiber {W d a : ℕ} (hW : 0 < W) (hd : d ∣ W) (ha : a < d)
    (hcop : Nat.Coprime a d) :
    ((Finset.range W).filter fun b => b % d = a ∧ Nat.Coprime b W).card * d.totient =
      W.totient := by
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le a) ha
  have : NeZero W := ⟨Nat.ne_of_gt hW⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  set ua : (ZMod d)ˣ := ((ZMod.isUnit_iff_coprime a d).mpr hcop).unit
  rw [card_modEq_coprime_eq_card_units_fiber hd ha hcop]
  have hsum : (Finset.univ : Finset (ZMod W)ˣ).card =
      ∑ u : (ZMod d)ˣ,
        ((Finset.univ : Finset (ZMod W)ˣ).filter fun v => ZMod.unitsMap hd v = u).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hconst :
      ∑ u : (ZMod d)ˣ,
        ((Finset.univ : Finset (ZMod W)ˣ).filter fun v => ZMod.unitsMap hd v = u).card =
      (Finset.univ : Finset (ZMod d)ˣ).card *
        ((Finset.univ : Finset (ZMod W)ˣ).filter fun v => ZMod.unitsMap hd v = ua).card := by
    calc
      ∑ u : (ZMod d)ˣ,
          ((Finset.univ : Finset (ZMod W)ˣ).filter fun v => ZMod.unitsMap hd v = u).card
        = ∑ _u : (ZMod d)ˣ,
            ((Finset.univ : Finset (ZMod W)ˣ).filter fun v => ZMod.unitsMap hd v = ua).card := by
          refine Finset.sum_congr rfl fun u _ => card_units_fiber_eq hd u ua
      _ = (Finset.univ : Finset (ZMod d)ˣ).card *
            ((Finset.univ : Finset (ZMod W)ˣ).filter fun v => ZMod.unitsMap hd v = ua).card := by
          rw [Finset.sum_const, smul_eq_mul]
  have hcardW : (Finset.univ : Finset (ZMod W)ˣ).card = W.totient := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient]
  have hcardd : (Finset.univ : Finset (ZMod d)ˣ).card = d.totient := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient]
  rw [hcardW, hconst, hcardd, mul_comm] at hsum
  exact hsum.symm

private lemma coprime_mod_right_iff (n M : ℕ) :
    Nat.Coprime n M ↔ Nat.Coprime M (n % M) := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm n M, Nat.gcd_rec M n, Nat.gcd_comm]

private lemma sub_modEq_of_modEq {X q₁ q₂ M : ℕ} (hq₁ : q₁ ≤ X) (hq₂ : q₂ ≤ X)
    (h : X - q₁ ≡ X - q₂ [MOD M]) : q₁ ≡ q₂ [MOD M] := by
  rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
  rw [Nat.cast_sub hq₁, Nat.cast_sub hq₂] at h
  exact sub_right_inj.mp h

private lemma sub_mod_eq_of_modEq_sub {X q r M : ℕ} (hq : q ≤ X) (hrX : r ≤ X) (hrM : r < M)
    (h : q ≡ X - r [MOD M]) : (X - q) % M = r := by
  have hcast : ((X - q : ℕ) : ZMod M) = (r : ZMod M) := by
    rw [← ZMod.natCast_eq_natCast_iff] at h
    rw [Nat.cast_sub hq, h, Nat.cast_sub hrX, sub_sub_cancel]
  rw [ZMod.natCast_eq_natCast_iff] at hcast
  change (X - q) % M = r % M at hcast
  rw [Nat.mod_eq_of_lt hrM] at hcast
  exact hcast

private lemma card_Ico_block_modEq_coprime_shift {m X W M a : ℕ}
    (hW : 0 < W) (hM : 0 < M) (hcop : Nat.Coprime M W) (ha : a < W)
    (hmX : m + M * W ≤ X + 1) :
    ((Finset.Ico m (m + M * W)).filter fun q => q % W = a ∧ Nat.Coprime (X - q) M).card =
      M.totient := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun q _ => (X - q) % M) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM), (coprime_mod_right_iff (X - q) M).mp hq.2.2⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_filter] at hq₁ hq₂
    have hq₁_le : q₁ ≤ X := by
      have := (Finset.mem_Ico.mp hq₁.1).2
      omega
    have hq₂_le : q₂ ≤ X := by
      have := (Finset.mem_Ico.mp hq₂.1).2
      omega
    have hmodM : q₁ ≡ q₂ [MOD M] := sub_modEq_of_modEq hq₁_le hq₂_le heq
    have hmodW : q₁ ≡ q₂ [MOD W] := by
      change q₁ % W = q₂ % W
      rw [hq₁.2.1, hq₂.2.1]
    have hmodMW : q₁ ≡ q₂ [MOD M * W] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodM, hmodW⟩
    exact eq_of_mem_Ico_add_of_mod_eq hq₁.1 hq₂.1 hmodMW
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    have hrX : r ≤ X := by
      have hMle : M ≤ M * W := Nat.le_mul_of_pos_right M hW
      omega
    obtain ⟨k, hkM, hkW⟩ := Nat.chineseRemainder hcop (X - r) a
    have hMW_pos : 0 < M * W := Nat.mul_pos hM hW
    set c := k % (M * W)
    have hc_lt : c < M * W := Nat.mod_lt k hMW_pos
    set q := m + (c + M * W - m % (M * W)) % (M * W)
    have hq_mem : q ∈ (Finset.Ico m (m + M * W)).filter fun x => x % (M * W) = c := by
      rw [filter_Ico_add_modEq_eq_singleton m (M * W) c hMW_pos hc_lt]
      exact Finset.mem_singleton_self q
    rw [Finset.mem_filter] at hq_mem
    have hq_le : q ≤ X := by
      have := (Finset.mem_Ico.mp hq_mem.1).2
      omega
    have hq_modEq_k : q ≡ k [MOD M * W] := hq_mem.2
    have hqW : q % W = a := by
      have h1 : q ≡ k [MOD W] := hq_modEq_k.of_mul_left M
      have h2 : q ≡ a [MOD W] := h1.trans hkW
      change q % W = a % W at h2
      rw [Nat.mod_eq_of_lt ha] at h2
      exact h2
    have hqM : q ≡ X - r [MOD M] := (hq_modEq_k.of_mul_right W).trans hkM
    have hsub : (X - q) % M = r := sub_mod_eq_of_modEq_sub hq_le hrX hr.1 hqM
    have hcop_q : Nat.Coprime (X - q) M := by
      rw [coprime_mod_right_iff, hsub]
      exact hr.2
    exact ⟨q, Finset.mem_filter.mpr ⟨hq_mem.1, hqW, hcop_q⟩, hsub⟩

private lemma card_Ico_mul_block_modEq_coprime_shift {m j X W M a : ℕ}
    (hW : 0 < W) (hM : 0 < M) (hcop : Nat.Coprime M W) (ha : a < W)
    (hmX : m + j * (M * W) ≤ X + 1) :
    ((Finset.Ico m (m + j * (M * W))).filter fun q =>
      q % W = a ∧ Nat.Coprime (X - q) M).card = j * M.totient := by
  induction j with
  | zero => simp
  | succ j ih =>
    have heq : m + (j + 1) * (M * W) = m + j * (M * W) + M * W := by
      rw [Nat.succ_mul, Nat.add_assoc]
    have hsplit : Finset.Ico m (m + (j + 1) * (M * W)) =
        Finset.Ico m (m + j * (M * W)) ∪ Finset.Ico (m + j * (M * W)) (m + j * (M * W) + M * W) := by
      rw [heq]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right m _) (Nat.le_add_right _ _)).symm
    have hmX_prev : m + j * (M * W) ≤ X + 1 := by omega
    have hmX_blk : m + j * (M * W) + M * W ≤ X + 1 := by omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive m _ _)),
      ih hmX_prev, card_Ico_block_modEq_coprime_shift hW hM hcop ha hmX_blk, Nat.succ_mul]

lemma card_Ioc_modEq_coprime_shift_le {A B X W M a : ℕ} (hW : 0 < W) (hM : 0 < M)
    (hcop : Nat.Coprime M W) (ha : a < W) (hBX : B ≤ X) :
    (((Finset.Ioc A B).filter fun q => q % W = a ∧ Nat.Coprime (X - q) M).card : ℝ) ≤
      ((M.totient : ℝ) / (M : ℝ)) * (((B - A) / W : ℕ) : ℝ) + (M : ℝ) := by
  have hIoc : Finset.Ioc A B = Finset.Ico (A + 1) (B + 1) := by
    ext q
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hIoc]
  by_cases hBA : B ≤ A
  · have hemp : Finset.Ico (A + 1) (B + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hemp]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hAB : A < B := lt_of_not_ge hBA
    set k := (B - A) / W
    set j := k / M
    set mid := (A + 1) + j * (M * W)
    have hjM_le : j * M ≤ k := by
      have := Nat.div_mul_le_self k M
      exact this
    have hk_lt : k < (j + 1) * M := by
      have hdiv : M * j + k % M = k := Nat.div_add_mod k M
      have hrem := Nat.mod_lt k hM
      rw [Nat.succ_mul, Nat.mul_comm j M]
      omega
    have hkW_le : k * W ≤ B - A := Nat.div_mul_le_self (B - A) W
    have hBA_lt : B - A < (k + 1) * W := by
      have hdiv : W * k + (B - A) % W = B - A := Nat.div_add_mod (B - A) W
      have hrem := Nat.mod_lt (B - A) hW
      rw [Nat.succ_mul, Nat.mul_comm k W]
      omega
    have hmid_le : mid ≤ B + 1 := by
      have h1 : j * (M * W) ≤ k * W := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right W hjM_le
      omega
    have hB_le : B + 1 ≤ mid + M * W := by
      have h1 : (k + 1) * W ≤ (j + 1) * M * W := Nat.mul_le_mul_right W hk_lt
      have h2 : (j + 1) * M * W = j * (M * W) + M * W := by
        rw [Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]
      omega
    have hsplit : Finset.Ico (A + 1) (B + 1) =
        Finset.Ico (A + 1) mid ∪ Finset.Ico mid (B + 1) :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right (A + 1) _) hmid_le).symm
    have hcard_main :
        ((Finset.Ico (A + 1) mid).filter fun q => q % W = a ∧ Nat.Coprime (X - q) M).card =
          j * M.totient :=
      card_Ico_mul_block_modEq_coprime_shift hW hM hcop ha (by omega)
    have hcard_rem :
        ((Finset.Ico mid (B + 1)).filter fun q => q % W = a ∧ Nat.Coprime (X - q) M).card ≤ M := by
      calc
        ((Finset.Ico mid (B + 1)).filter fun q => q % W = a ∧ Nat.Coprime (X - q) M).card
          ≤ ((Finset.Ico mid (mid + M * W)).filter fun q => q % W = a).card := by
            refine Finset.card_le_card ?_
            intro q hq
            rw [Finset.mem_filter] at hq ⊢
            exact ⟨Finset.Ico_subset_Ico_right hB_le hq.1, hq.2.1⟩
        _ = M := card_Ico_add_mul_modEq mid M W a hW ha
    have hnat :
        ((Finset.Ico (A + 1) (B + 1)).filter fun q => q % W = a ∧ Nat.Coprime (X - q) M).card ≤
          j * M.totient + M := by
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
        hcard_main]
      omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hjm_real : (j : ℝ) * (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjM_le
    have hreal :
        (((Finset.Ico (A + 1) (B + 1)).filter fun q =>
          q % W = a ∧ Nat.Coprime (X - q) M).card : ℝ) ≤
          (j : ℝ) * (M.totient : ℝ) + (M : ℝ) := by exact_mod_cast hnat
    have hmain_le : (j : ℝ) * (M.totient : ℝ) ≤ ((M.totient : ℝ) / (M : ℝ)) * (k : ℝ) := by
      have heq : (j : ℝ) * (M.totient : ℝ) = ((M.totient : ℝ) / (M : ℝ)) * ((j : ℝ) * (M : ℝ)) := by
        field_simp [hM_ne]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hjm_real (by positivity)
    linarith only [hreal, hmain_le]

private lemma coprime_prime_prod_primes {p : ℕ} {P : Finset ℕ}
    (hp : Nat.Prime p) (hpP : p ∉ P) (hP : ∀ q ∈ P, Nat.Prime q) :
    Nat.Coprime p (∏ q ∈ P, q) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  exact (Nat.coprime_primes hp (hP q hq)).mpr (fun heq => hpP (heq ▸ hq))

private lemma dvd_shift_prod_mod_iff (d h r : ℕ) :
    d ∣ r * (r + 2 * h) ↔ d ∣ (r % d) * (r % d + 2 * h) := by
  have hmod : r * (r + 2 * h) ≡ (r % d) * (r % d + 2 * h) [MOD d] :=
    (Nat.mod_modEq r d).symm.mul ((Nat.mod_modEq r d).symm.add_right (2 * h))
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  change r * (r + 2 * h) % d = (r % d) * (r % d + 2 * h) % d at hmod
  rw [hmod]

private lemma card_range_prime_dvd_shift_prod {p h : ℕ} (hp : Nat.Prime p) (hdvd : ¬ p ∣ 2 * h) :
    ((Finset.range p).filter fun r => p ∣ r * (r + 2 * h)).card = 2 := by
  have hm_ne : (2 * h) % p ≠ 0 := fun h0 => hdvd (Nat.dvd_iff_mod_eq_zero.mpr h0)
  have hm_lt : (2 * h) % p < p := Nat.mod_lt (2 * h) hp.pos
  set r₁ := p - (2 * h) % p
  have hr₁_pos : 0 < r₁ := by omega
  have hr₁_lt : r₁ < p := by omega
  have hset : (Finset.range p).filter (fun r => p ∣ r * (r + 2 * h)) = {0, r₁} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hprod⟩
      rcases hp.dvd_mul.mp hprod with h1 | h2
      · left
        exact Nat.eq_zero_of_dvd_of_lt h1 hr
      · right
        have hmod : (r + (2 * h) % p) % p = 0 := by
          have hstep : (r + (2 * h) % p) % p = (r + 2 * h) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hstep, Nat.dvd_iff_mod_eq_zero.mp h2]
        obtain ⟨k, hk⟩ := Nat.dvd_iff_mod_eq_zero.mpr hmod
        have hk_eq : k = 1 := by
          rcases lt_trichotomy k 1 with hlt | heq | hgt
          · have hk0 : k = 0 := by omega
            rw [hk0, Nat.mul_zero] at hk
            omega
          · exact heq
          · have h2le : p * 2 ≤ p * k := Nat.mul_le_mul_left p hgt
            omega
        rw [hk_eq, Nat.mul_one] at hk
        omega
    · rintro (rfl | rfl)
      · exact ⟨hp.pos, by simp⟩
      · refine ⟨hr₁_lt, dvd_mul_of_dvd_right ?_ r₁⟩
        rw [Nat.dvd_iff_mod_eq_zero]
        have hstep : (r₁ + 2 * h) % p = (r₁ + (2 * h) % p) % p := by
          rw [Nat.add_mod r₁ (2 * h), Nat.add_mod r₁ ((2 * h) % p), Nat.mod_mod]
        have hsum : r₁ + (2 * h) % p = p := by omega
        rw [hstep, hsum, Nat.mod_self]
  rw [hset, Finset.card_pair (Nat.ne_of_lt hr₁_pos)]

private lemma card_range_mul_dvd_shift_prod {m n h : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    ((Finset.range (m * n)).filter fun r => m * n ∣ r * (r + 2 * h)).card =
      ((Finset.range m).filter fun r => m ∣ r * (r + 2 * h)).card *
        ((Finset.range n).filter fun r => n ∣ r * (r + 2 * h)).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => (r % m, r % n)) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨Nat.mod_lt r hm, ?_⟩, ⟨Nat.mod_lt r hn, ?_⟩⟩
    · exact (dvd_shift_prod_mod_iff m h r).mp (dvd_of_mul_right_dvd hr.2)
    · exact (dvd_shift_prod_mod_iff n h r).mp (dvd_of_mul_left_dvd hr.2)
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have hm_eq : r₁ ≡ r₂ [MOD m] := congrArg Prod.fst heq
    have hn_eq : r₁ ≡ r₂ [MOD n] := congrArg Prod.snd heq
    have hmn : r₁ ≡ r₂ [MOD m * n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm_eq, hn_eq⟩
    change r₁ % (m * n) = r₂ % (m * n) at hmn
    rw [Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hmn
    exact hmn
  · intro ab hab
    rcases ab with ⟨a, b⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_range, Finset.mem_range] at hab
    obtain ⟨k, hkm, hkn⟩ := Nat.chineseRemainder hcop a b
    set r := k % (m * n)
    have hr_lt : r < m * n := Nat.mod_lt k (Nat.mul_pos hm hn)
    have hrm : r % m = a := by
      rw [Nat.mod_mul_right_mod]
      change k % m = a % m at hkm
      rw [hkm, Nat.mod_eq_of_lt hab.1.1]
    have hrn : r % n = b := by
      rw [Nat.mod_mul_left_mod]
      change k % n = b % n at hkn
      rw [hkn, Nat.mod_eq_of_lt hab.2.1]
    have hdm : m ∣ r * (r + 2 * h) := by
      rw [dvd_shift_prod_mod_iff, hrm]
      exact hab.1.2
    have hdn : n ∣ r * (r + 2 * h) := by
      rw [dvd_shift_prod_mod_iff, hrn]
      exact hab.2.2
    have hdmn : m * n ∣ r * (r + 2 * h) := hcop.mul_dvd_of_dvd_of_dvd hdm hdn
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hdmn⟩, Prod.ext hrm hrn⟩

private lemma card_range_prod_primes_dvd_shift_prod {h : ℕ} {T : Finset ℕ}
    (hT : ∀ p ∈ T, Nat.Prime p ∧ ¬ p ∣ 2 * h) :
    ((Finset.range (∏ p ∈ T, p)).filter fun r =>
      (∏ p ∈ T, p) ∣ r * (r + 2 * h)).card = 2 ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hp : Nat.Prime p := (hT p (Finset.mem_insert_self p T)).1
    have hpdvd : ¬ p ∣ 2 * h := (hT p (Finset.mem_insert_self p T)).2
    have hT' : ∀ q ∈ T, Nat.Prime q ∧ ¬ q ∣ 2 * h :=
      fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      coprime_prime_prod_primes hp hpT (fun q hq => (hT' q hq).1)
    have hd_pos : 0 < ∏ q ∈ T, q := Finset.prod_pos fun q hq => (hT' q hq).1.pos
    rw [Finset.prod_insert hpT, Finset.card_insert_of_notMem hpT, pow_succ',
      card_range_mul_dvd_shift_prod hp.pos hd_pos hcop,
      card_range_prime_dvd_shift_prod hp hpdvd, ih hT']

private lemma abs_card_Ico_modEq_sub_div_le_one (A C d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |((((Finset.Ico A C).filter fun x => x % d = r).card : ℝ)) -
      (((C - A : ℕ) : ℝ) / (d : ℝ))| ≤ 1 := by
  have hbounds := card_Ico_modEq_bounds A C d r hd hr
  have hlo : (((C - A) / d : ℕ) : ℝ) ≤
      (((Finset.Ico A C).filter fun x => x % d = r).card : ℝ) := by
    exact_mod_cast hbounds.1
  have hhi : (((Finset.Ico A C).filter fun x => x % d = r).card : ℝ) ≤
      (((C - A) / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hbounds.2
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdiv_nat := Nat.div_add_mod (C - A) d
  have hrem_nat : (C - A) % d < d := Nat.mod_lt (C - A) hd
  have hdiv_lo : (((C - A) / d : ℕ) : ℝ) ≤ ((C - A : ℕ) : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have hnat : (C - A) / d * d ≤ C - A := Nat.div_mul_le_self (C - A) d
    exact_mod_cast hnat
  have hdiv_hi : ((C - A : ℕ) : ℝ) / (d : ℝ) ≤ (((C - A) / d : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hd_pos]
    have hnat : C - A ≤ ((C - A) / d + 1) * d := by
      rw [Nat.succ_mul, Nat.mul_comm ((C - A) / d) d]
      omega
    exact_mod_cast hnat
  rw [abs_le]
  constructor
  · linarith only [hlo, hdiv_hi]
  · linarith only [hhi, hdiv_lo]

lemma card_Icc_dvd_shift_prod {A B h : ℕ} {T : Finset ℕ}
    (hT : ∀ p ∈ T, Nat.Prime p ∧ ¬ p ∣ 2 * h) :
    let d := ∏ p ∈ T, p
    |((((Finset.Icc A B).filter fun x => d ∣ x * (x + 2 * h)).card : ℝ)) -
      (2 : ℝ) ^ T.card * (((B + 1 - A : ℕ) : ℝ) / (d : ℝ))| ≤ (2 : ℝ) ^ T.card := by
  dsimp only
  set d := ∏ p ∈ T, p
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hT p hp).1.pos
  set R := (Finset.range d).filter fun r => d ∣ r * (r + 2 * h)
  have hR_card : R.card = 2 ^ T.card := card_range_prod_primes_dvd_shift_prod hT
  set S := (Finset.Icc A B).filter fun x => d ∣ x * (x + 2 * h)
  have hmaps : Set.MapsTo (fun x => x % d) (S : Set ℕ) (R : Set ℕ) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_range.mpr (Nat.mod_lt x hd_pos), (dvd_shift_prod_mod_iff d h x).mp hx.2⟩
  have hfiber : S.card = ∑ r ∈ R, (S.filter fun x => x % d = r).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber_eq : ∀ r ∈ R,
      (S.filter fun x => x % d = r) = (Finset.Ico A (B + 1)).filter fun x => x % d = r := by
    intro r hr
    rw [Finset.mem_filter] at hr
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨hAx, hxB⟩, _⟩, hxr⟩
      exact ⟨⟨hAx, Nat.lt_succ_of_le hxB⟩, hxr⟩
    · rintro ⟨⟨hAx, hxB⟩, hxr⟩
      refine ⟨⟨⟨hAx, Nat.le_of_lt_succ hxB⟩, ?_⟩, hxr⟩
      rw [dvd_shift_prod_mod_iff, hxr]
      exact hr.2
  have hS_real : (S.card : ℝ) =
      ∑ r ∈ R, (((Finset.Ico A (B + 1)).filter fun x => x % d = r).card : ℝ) := by
    rw [hfiber, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hfiber_eq r hr]
  have hmain_real : (2 : ℝ) ^ T.card * (((B + 1 - A : ℕ) : ℝ) / (d : ℝ)) =
      ∑ _r ∈ R, (((B + 1 - A : ℕ) : ℝ) / (d : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hR_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [hS_real, hmain_real, ← Finset.sum_sub_distrib]
  calc
    |∑ r ∈ R,
        ((((Finset.Ico A (B + 1)).filter fun x => x % d = r).card : ℝ) -
          (((B + 1 - A : ℕ) : ℝ) / (d : ℝ)))|
      ≤ ∑ r ∈ R,
          |((((Finset.Ico A (B + 1)).filter fun x => x % d = r).card : ℝ) -
            (((B + 1 - A : ℕ) : ℝ) / (d : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ R
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_lt : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        exact abs_card_Ico_modEq_sub_div_le_one A (B + 1) d r hd_pos hr_lt
    _ = (2 : ℝ) ^ T.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hR_card, Nat.cast_pow, Nat.cast_ofNat]

lemma totient_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    ((∏ p ∈ P, p).totient : ℝ) / ((∏ p ∈ P, p : ℕ) : ℝ) =
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    have hp : Nat.Prime p := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ P, q) := coprime_prime_prod_primes hp hpP hP'
    rw [Finset.prod_insert hpP, Finset.prod_insert hpP, Nat.totient_mul hcop,
      Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hP']
    congr 1
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, sub_div, div_self hp_ne]

lemma prod_one_sub_le_exp_neg_sum {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p) :
    ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ Real.exp (- ∑ p ∈ P, 1 / (p : ℝ)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p hp
    have hle : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by linarith only [hp1])
    linarith only [hle]
  · intro p _
    have hle := Real.add_one_le_exp (-(1 / (p : ℝ)))
    linarith only [hle]

end Fb09
