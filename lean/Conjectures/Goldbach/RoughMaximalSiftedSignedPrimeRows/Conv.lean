import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Defs

open Finset
open scoped Classical
noncomputable section
namespace QSgn

/- Adapted from carl-joseph-lee's verified RoughLowRankConvolutionLevel.
   Use finer logarithmic intervals and a general modulus exponent.
   The cofactor exclusion term needs 160 powers to pay for the 91
   powers of the interval count, 17 of the divisor bound and 42 of saving. -/
namespace RowConv
open Filter Real
open scoped Topology
open ConvBV PrimeSimplex.Upper
open PrimeVariation (primes Rows high low spread sandwich attained spread_nn budget
  leftEnd rightEnd edges loss loss_nn total hits deviation counts_mono used Column
  shorten omitted side_length)
variable {σ : ℝ}
variable {N m n p r q j k a b l t K i : ℕ} {η z X Y C : ℝ} {S T : Finset ℕ} {w : ℕ → ℕ → ℝ}

private def scale (N : ℕ) := (log N)^90
private def tag (N p : ℕ) := ⌊log p * scale N⌋₊
private def tags (N : ℕ) (z : ℝ) := (primes N z).image (tag N)
private def slice (N : ℕ) (z : ℝ) (i : ℕ) := (primes N z).filter fun p => tag N p = i

private lemma scale_big (hl : 2 ≤ log N) : 2 ≤ scale N := by
  exact hl.trans (le_self_pow₀ (by linarith) (by decide : (90:ℕ) ≠ 0))

private lemma tag_mono (N : ℕ) (hp : 1 ≤ p) (hr : p ≤ r) : tag N p ≤ tag N r :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right
    (log_le_log (by positivity) (Nat.cast_le.mpr hr)) (by unfold scale; positivity))

private lemma tags_small (hl : 2 ≤ log N) (z : ℝ) : ((tags N z).card:ℝ) ≤ 2 * log N ^ 91 := by
  have hs : tags N z ⊆ range (tag N N + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have hh := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_range.mpr (Nat.lt_succ_of_le (tag_mono N hh.1 hh.2))
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_range,Nat.cast_add_one]
  have hf : (tag N N:ℝ) ≤ log N * scale N :=
    Nat.floor_le (mul_nonneg (log_natCast_nonneg _) (by unfold scale; positivity))
  unfold scale at hf
  have h₁ : 1 ≤ log N ^ 91 := one_le_pow₀ (by linarith)
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
private lemma small_width (hl : 2 ≤ log N) (ha : 1 ≤ a) (hb : 1 ≤ b) (he : tag N a = tag N b) :
    ((b:ℝ)-a)*scale N ≤ b ∧ (b:ℝ) ≤ 2*a := by
  have h : log b * scale N ≤ log a * scale N + 1 := by
    have hf : (tag N a:ℝ) ≤ log a * scale N :=
      Nat.floor_le (mul_nonneg (log_natCast_nonneg _) (by unfold scale; positivity))
    have hg : log b * scale N < (tag N b:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← he] at hg
    linarith
  have hv := log_le_sub_one_of_pos (by positivity : (0:ℝ) < a / (b:ℝ))
  rw [log_div (by positivity) (by positivity)] at hv
  have hd := mul_le_mul_of_nonneg_right hv (show 0 ≤ scale N by unfold scale; positivity)
  have hb' : (0:ℝ) < b := by positivity
  have ht : (1 - (a:ℝ)/b)*scale N ≤ 1 := by linarith
  field_simp at ht
  refine ⟨by linarith,?_⟩
  by_cases hl' : (b:ℝ) ≤ a
  · linarith [Nat.cast_nonneg (α:=ℝ) a]
  nlinarith [scale_big hl]

private lemma slice_sub (N : ℕ) (z : ℝ) (i : ℕ) : slice N z i ⊆ primes N z :=
  filter_subset _ _

private lemma slice_ne (hi : i ∈ tags N z) : (slice N z i).Nonempty := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩

private lemma slice_lt (hp : p ∈ slice N z i) (hr : r ∈ slice N z j) (h : i < j) : p < r := by
  by_contra! h'
  have h₁ := mem_filter.mp hp
  have h₂ := mem_filter.mp hr
  have hv := tag_mono N (mem_Icc.mp (mem_filter.mp h₂.1).1).1 h'
  rw [h₁.2,h₂.2] at hv
  omega

set_option maxHeartbeats 1200000 in
private lemma total_spread (hw : Rows N z w) (hm : m ∈ Icc 1 N) :
    ∑ i ∈ tags N z, spread (slice N z i) w m ≤ 32 * log N := by
  obtain ⟨V,hV,hd⟩ := hw.variation m hm
  have hmono (p) (hp : p ∈ primes N z) (r) (hr : r ∈ primes N z) (hle : p ≤ r) :
      V p ≤ V r := sub_nonneg.mp ((abs_nonneg _).trans (hd p hp r hr hle))
  let u := fun i => V (leftEnd (slice N z i))
  let v := fun i => V (rightEnd (slice N z i))
  have hl (i) (hi : i ∈ tags N z) := slice_sub _ _ _ (edges (slice_ne hi)).1
  have hr (i) (hi : i ∈ tags N z) := slice_sub _ _ _ (edges (slice_ne hi)).2.1
  refine le_trans ?_ (budget (tags N z) u v (by have := log_natCast_nonneg N; positivity)
    (fun i hi => (hV _ (hl i hi)).1) (fun i hi => (hV _ (hr i hi)).2)
    (fun i hi j hj h => hmono _ (hr i hi) _ (hl j hj)
      (slice_lt (edges (slice_ne hi)).2.1 (edges (slice_ne hj)).1 h).le))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨⟨p,hp,he⟩,r,hr',hf⟩ := attained (slice_ne hi) w m
  have h₁ := slice_sub _ _ _ hp
  have h₂ := slice_sub _ _ _ hr'
  have hm := (edges (slice_ne hi)).2.2
  unfold spread
  rw [he,hf]
  rcases le_total p r with h | h
  · have hab := (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hd p h₁ r h₂ h))
    exact hab.trans (sub_le_sub (hmono _ h₂ _ (hr i hi) (hm _ hr').2)
      (hmono _ (hl i hi) _ h₁ (hm _ hp).1))
  exact ((le_abs_self _).trans (hd r h₂ p h₁ h)).trans (sub_le_sub
    (hmono _ h₁ _ (hr i hi) (hm _ hp).2) (hmono _ (hl i hi) _ h₂ (hm _ hr').1))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
private lemma slice_size (hw : Rows N z w) (hl : 2 ≤ log N) (hi : i ∈ tags N z)
    (hm : m ∈ Icc 1 N) (h : 0 < spread (slice N z i) w m) :
    ((slice N z i).card:ℝ) ≤ 4 * N / scale N * (m:ℝ)⁻¹ := by
  let S := slice N z i
  let a := leftEnd S
  let b := rightEnd S
  obtain ⟨ha,hb,he⟩ := edges (slice_ne hi)
  have ha' : 1 ≤ a := (mem_Icc.mp (mem_filter.mp (slice_sub _ _ _ ha)).1).1
  have hab : a ≤ b := (he _ ha).2
  have hlt : a < b := by
    by_contra! hba
    have hh (p : ℕ) (hp : p ∈ S) : p = a :=
      le_antisymm ((he _ hp).2.trans hba) (he _ hp).1
    obtain ⟨⟨p,hp,ep⟩,r,hr,er⟩ := attained (slice_ne hi) w m
    rw [spread,ep,er,hh p hp,hh r hr,sub_self] at h
    exact lt_irrefl _ h
  have h₁ : (S.card:ℝ) ≤ 2*((b:ℝ)-a) := by
    have hs : S ⊆ Icc a b := fun p hp => mem_Icc.mpr (he p hp)
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add_one]
    have : (a:ℝ)+1 ≤ b := by exact_mod_cast hlt
    linarith
  obtain ⟨h₂,h₃⟩ := small_width hl ha' (ha'.trans hab)
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hm' := (mem_Icc.mp hm).1
  have hsm : a*m ≤ N := by
    obtain ⟨⟨p,hp,ep⟩,r,hr,er⟩ := attained (slice_ne hi) w m
    rw [spread,ep,er] at h
    have hv : w r m ≠ 0 := (lt_of_le_of_lt (hw.unit _ (slice_sub _ _ _ hp) _ hm).1
      (sub_pos.mp h)).ne'
    exact (Nat.mul_le_mul_right _ (he _ hr).1).trans
      (hw.support _ (slice_sub _ _ _ hr) _ hm hv).1
  have hsm' : (a:ℝ) * m ≤ N := by exact_mod_cast hsm
  have hsc : 0 < scale N := lt_of_lt_of_le (by norm_num) (scale_big hl)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ hsc]
  change ((S.card:ℝ)*m)*scale N ≤ _
  have hu : (S.card:ℝ)*scale N ≤ 4*a :=
    (mul_le_mul_of_nonneg_right h₁ hsc.le).trans (by linarith)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ m)).trans (by linarith)

set_option maxHeartbeats 1200000 in
private lemma loss_total (hw : Rows N z w) (hl : 2 ≤ log N) :
    ∑ i ∈ tags N z, loss N (slice N z i) w ≤
      4 * N / scale N * (1+log N) * (32*log N) := by
  unfold loss
  rw [sum_comm]
  calc
    _ ≤ ∑ m ∈ Icc 1 N, (4*N / scale N * (m:ℝ)⁻¹) * (32*log N) := by
      refine sum_le_sum fun m hm => ?_
      have hf : 0 ≤ 4 * N / scale N * (m:ℝ)⁻¹ := by unfold scale; positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_spread hw hm) hf)
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases (spread_nn (slice_ne hi) w m).eq_or_lt with he | he
      · rw [← he,mul_zero,mul_zero]
      exact mul_le_mul_of_nonneg_right (slice_size hw hl hi hm he) he.le
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      have hh := harmonic_le_one_add_log N
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by unfold scale; positivity))
        (by have := log_natCast_nonneg N; positivity)

private def bill3 (σ : ℝ) (N : ℕ) (f : ℕ → ℝ) := ∑ q ∈ mods N σ, (q.divisors.card:ℝ)^3 * f q
private def price (σ : ℝ) (N : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) := bill3 σ N (fun q => deviation N q S w)

private lemma bill_add (N : ℕ) (f g : ℕ → ℝ) : bill3 σ N (fun q => f q + g q) = bill3 σ N f + bill3 σ N g := by
  simp only [bill3,mul_add,sum_add_distrib]

private lemma bill_mono {f g : ℕ → ℝ} (h : ∀ q ∈ mods N σ, f q ≤ g q) : bill3 σ N f ≤ bill3 σ N g :=
  sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (h q hq) (by positivity)

private lemma mod_sub (hσ' : σ < 1/2) (hN : 1 ≤ N) : mods N σ ⊆ Icc 1 N := by
  refine (filter_subset _ _).trans (Icc_subset_Icc_right ?_)
  exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hN) (by linarith))

private lemma bill_phi (hσ' : σ < 1/2) (hN : 1 ≤ N) (hX : 0 ≤ X) :
    bill3 σ N (fun q => X / q.totient) ≤ 2*(1+log N)^9 * X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (ExceptionalModuli.sum_divisors_pow_div_totient_le 3 N hN) hX)
  unfold bill3
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (mod_sub hσ' hN)
    (fun _ _ _ => by positivity))
  exact sum_le_sum (fun q _ => le_of_eq (by ring))

private lemma bill_exc (hσ' : σ < 1/2) (hN : 1 ≤ N) (hX : 0 ≤ X) :
    bill3 σ N (fun q => q.divisors.card * X / q.totient) ≤ 2*(1+log N)^17 * X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (ExceptionalModuli.sum_divisors_pow_div_totient_le 4 N hN) hX)
  unfold bill3
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (mod_sub hσ' hN)
    (fun _ _ _ => by positivity))
  exact sum_le_sum (fun q _ => le_of_eq (by ring))

set_option maxHeartbeats 1200000 in
private lemma price_box (hσ' : σ < 1/2) (hN : 1 ≤ N) (hs : S.Nonempty) (w : ℕ → ℕ → ℝ) :
    price σ N S w ≤ price σ N S (fun _ => high S w) + price σ N S (fun _ => low S w) +
      2*(1+log N)^9 * loss N S w := by
  have hL : loss N S w = total N S (fun _ => high S w) - total N S (fun _ => low S w) := by
    simp only [loss,spread,mul_sub,total,sum_const,nsmul_eq_mul,sum_sub_distrib,mul_sum]
  refine le_trans ?_ (add_le_add le_rfl (bill_phi hσ' hN (loss_nn N hs w)))
  unfold price
  rw [← bill_add,← bill_add]
  refine bill_mono fun q _ => ?_
  have h1 := counts_mono (N:=N) (S:=S) (w:=w) (u:=fun _ => high S w)
    (fun p hp m _ => (sandwich hp w m).2) q
  have h2 := counts_mono (N:=N) (S:=S) (u:=w) (w:=fun _ => low S w)
    (fun p hp m _ => (sandwich hp w m).1) q
  unfold deviation
  rw [hL,sub_div]
  have hq : (0:ℝ) ≤ q.totient := by positivity
  have hu := div_le_div_of_nonneg_right h1.2 hq
  have hd := div_le_div_of_nonneg_right h2.2 hq
  let ha := hits N q S (fun _ => low S w) - total N S (fun _ => low S w)/q.totient
  let hb := hits N q S (fun _ => high S w) - total N S (fun _ => high S w)/q.totient
  change _ ≤ |hb| + |ha| + _
  apply abs_le.mpr
  constructor
  · linarith [h2.1,show -ha ≤ |ha| from neg_le_abs _,abs_nonneg hb]
  linarith [h1.1,le_abs_self hb,abs_nonneg ha]

private lemma make_column (hw : Rows N z w) (hi : i ∈ tags N z) (f : ℕ → ℝ)
    (hf : ∀ m, ∃ p ∈ slice N z i, f m = w p m) :
    Column N z (slice N z i) f := by
  constructor
  · intro m hm
    obtain ⟨p,hp,he⟩ := hf m
    exact he.symm ▸ hw.unit _ (slice_sub _ _ _ hp) _ hm
  intro m hm
  obtain ⟨p,hp,he⟩ := hf m
  obtain ⟨hm,hn⟩ := mem_filter.mp hm
  rw [he] at hn
  obtain ⟨h₁,h₂⟩ := hw.support _ (slice_sub _ _ _ hp) _ hm hn
  exact ⟨(Nat.mul_le_mul_right m ((edges (slice_ne hi)).2.2 _ hp).1).trans h₁,h₂⟩

set_option maxHeartbeats 1200000 in
private lemma rect_deviation {f : ℕ → ℝ} (hz : 0 < z) (hf : Column N z S f)
    (he : S = (Ioc l r).filter Nat.Prime)
    (hp : SmoothRows S r z) (hm : SmoothRows (used N f) K z)
    (hk : K ≤ N) (ha : (r:ℝ)*K ≤ 2*N) (hq : q ∈ mods N σ) :
    deviation N q S (fun _ => f) ≤ convAPError (Ioc l r) K f q +
      q.divisors.card * (16*N/z) / q.totient := by
  obtain ⟨hq,hc⟩ := mem_filter.mp hq
  have hq' : 0 < q := (mem_Icc.mp hq).1
  have hmod : (N % q).Coprime q := by
    unfold Nat.Coprime
    exact (Nat.gcd_rec q N).symm.trans hc
  have hb := abs_conv_sub_main_le_convAPError (Ioc l r) K f (Nat.mod_lt N hq') hmod
  rw [← he,one_div,inv_mul_eq_div] at hb
  let M := ∑ p ∈ S, ∑ m ∈ Icc 1 N, if (p*m).Coprime q then f m else 0
  have hv : |hits N q S (fun _ => f) - M/q.totient| ≤ convAPError (Ioc l r) K f q := by
    unfold hits M
    simp_rw [shorten hk hm.sub (fun m => _)]
    exact hb
  unfold deviation
  refine (abs_sub_le _ (M/q.totient) _).trans (add_le_add hv ?_)
  rw [abs_sub_comm,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient by positivity)]
  refine div_le_div_of_nonneg_right ((omitted hf q).trans ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (excluded_card hp hm hz hq') (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_left_comm,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by linarith) hz.le) (by positivity)

private def Engine (σ : ℝ) (N : ℕ) (η C : ℝ) : Prop :=
  ∀ (l r K : ℕ) (f : ℕ → ℝ), (N:ℝ)^η ≤ l → (N:ℝ)^η ≤ r →
    (r:ℝ) ≤ 2 * (N:ℝ)^(1-η) → (N:ℝ)^η ≤ K → (K:ℝ) ≤ 2 * (N:ℝ)^(1-η) →
    (r:ℝ) * K ≤ 2 * N → (∀ m ∈ Icc 1 K, |f m| ≤ 4) →
      bill3 σ N (convAPError (Ioc l r) K f) ≤ C * N / log N ^ 180

private lemma engine_eventually (hσ' : σ < 1/2) (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, Engine σ N η C := by
  obtain ⟨C,hC,hb⟩ := rectangular_conv_bv η σ 2 4 hη hσ' (by norm_num)
    (by norm_num) 3 (180:ℕ) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with N h
  intro l r K f hl hr hr' hK hK' ha hf
  have hh := h l r r K f le_rfl (Or.inr hl) hr hr' hK hK' ha hf
  rw [rpow_neg (log_natCast_nonneg N),rpow_natCast,← div_eq_mul_inv] at hh
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (by positivity) (convAPError_nonneg _ _ _ _))) hh

set_option maxHeartbeats 1200000 in
private lemma slice_interval (hi : i ∈ tags N z) :
    slice N z i = (Ioc (leftEnd (slice N z i)-1) (rightEnd (slice N z i))).filter Nat.Prime := by
  obtain ⟨ha,hb,he⟩ := edges (slice_ne hi)
  obtain ⟨⟨h₁,h₂⟩,_,hz⟩ := (show (_ ∧ _) ∧ _ from
    And.intro (mem_Icc.mp (mem_filter.mp (slice_sub _ _ _ ha)).1)
      (mem_filter.mp (slice_sub _ _ _ ha)).2)
  have h₃ := (mem_Icc.mp (mem_filter.mp (slice_sub _ _ _ hb)).1).2
  ext p
  constructor
  · intro hp
    obtain ⟨hp₁,hp₂⟩ := he _ hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hp₂⟩,(mem_filter.mp (slice_sub _ _ _ hp)).2.1⟩
  intro hp
  obtain ⟨hp',hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hp'
  have hv : leftEnd (slice N z i) ≤ p := by omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁.trans hv,hr.trans h₃⟩,
    hp,hz.trans (Nat.cast_le.mpr hv)⟩,?_⟩
  exact le_antisymm ((tag_mono N (h₁.trans hv) hr).trans_eq (mem_filter.mp hb).2)
    ((mem_filter.mp ha).2.ge.trans (tag_mono N h₁ hv))

private def fee (N : ℕ) (z C : ℝ) :=
  C * N / log N ^ 180 + 2*(1+log N)^17 * (16*N/z)

private lemma fee_nn (N : ℕ) (hz : 0 < z) (hC : 0 < C) : 0 ≤ fee N z C := by
  have := log_natCast_nonneg N
  unfold fee
  positivity

set_option maxHeartbeats 1200000 in
private lemma column_cost (hσ' : σ < 1/2) (hN : 1 ≤ N) (hl : 2 ≤ log N) (hC : 0 < C)
    (hz : (N:ℝ)^η + 1 ≤ z) (hB : Engine σ N η C) (hi : i ∈ tags N z)
    {f : ℕ → ℝ} (hf : Column N z (slice N z i) f) :
    price σ N (slice N z i) (fun _ => f) ≤ fee N z C := by
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hz'' : (N:ℝ)^η ≤ z := by linarith
  let S := slice N z i
  let a := leftEnd S
  let r := rightEnd S
  let K := N/a
  obtain ⟨ha,hr,he⟩ := edges (slice_ne hi)
  have ha' : 1 ≤ a := (mem_Icc.mp (mem_filter.mp (slice_sub _ _ _ ha)).1).1
  have har : a ≤ r := (he _ ha).2
  have h₁ : (N:ℝ)^η ≤ ↑(a-1:ℕ) := by
    have hv : z ≤ (a:ℝ) := (mem_filter.mp (slice_sub _ _ _ ha)).2.2
    rw [Nat.cast_sub ha',Nat.cast_one]
    linarith
  have h₂ : (N:ℝ)^η ≤ r :=
    hz''.trans (mem_filter.mp (slice_sub _ _ _ hr)).2.2
  have hK : K ≤ N := Nat.div_le_self _ _
  have haK : (r:ℝ)*K ≤ 2*N := by
    have hu : (r:ℝ) ≤ 2*a := (small_width hl ha' (ha'.trans har)
      ((mem_filter.mp ha).2.trans (mem_filter.mp hr).2.symm)).2
    have hv : (a:ℝ)*K ≤ N := by exact_mod_cast Nat.mul_div_le N a
    exact (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ K)).trans (by linarith)
  have hpm : SmoothRows S r z := by
    constructor
    · intro p hp
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (slice_sub _ _ _ hp)).1).1,(he _ hp).2⟩
    intro p hp d hd hd'
    obtain ⟨-,hpr,hz₁⟩ := mem_filter.mp (slice_sub _ _ _ hp)
    exact ((Nat.prime_dvd_prime_iff_eq hd hpr).mp hd').symm ▸ hz₁
  have hmk : SmoothRows (used N f) K z := by
    constructor
    · intro m hm
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,
        (Nat.le_div_iff_mul_le ha').mpr (by rw [mul_comm]; exact (hf.support _ hm).1)⟩
    exact fun m hm => (hf.support _ hm).2.2
  rcases (used N f).eq_empty_or_nonempty with hem | ⟨m,hm⟩
  · have hf₀ : ∀ m ∈ Icc 1 N, f m = 0 := by
      intro m hm
      by_contra hn
      have hm' : m ∈ used N f := mem_filter.mpr ⟨hm,hn⟩
      rw [hem] at hm'
      exact notMem_empty m hm'
    have heq : price σ N S (fun _ => f) = 0 := by
      unfold price bill3
      refine sum_eq_zero fun q _ => ?_
      have ht : total N S (fun _ => f) = 0 := sum_eq_zero fun _ _ => sum_eq_zero hf₀
      have hhi : hits N q S (fun _ => f) = 0 :=
        sum_eq_zero fun _ _ => sum_eq_zero (fun m hm => by simp [hf₀ m hm])
      simp [deviation,ht,hhi]
    exact heq.le.trans (fee_nn _ hz' hC)
  have h₃ : (N:ℝ)^η ≤ K :=
    hz''.trans ((hf.support _ hm).2.1.trans (Nat.cast_le.mpr (mem_Icc.mp (hmk.sub hm)).2))
  have hconv := hB (a-1) r K f h₁ h₂ (side_length hN haK h₃ (by positivity)) h₃
    (side_length hN (by rw [mul_comm];exact haK) h₂ (by positivity)) haK
    (fun m hm => by
      have hh := hf.unit m (Icc_subset_Icc_right hK hm)
      rw [abs_of_nonneg hh.1]; exact hh.2)
  refine le_trans ?_ (add_le_add hconv (bill_exc hσ' hN (show 0 ≤ 16*(N:ℝ)/z by positivity)))
  rw [← bill_add]
  exact bill_mono (fun q hq => rect_deviation hz' hf (slice_interval hi) hpm hmk hK haK hq)

private lemma slice_cost (hσ' : σ < 1/2) (hN : 1 ≤ N) (hl : 2 ≤ log N) (hC : 0 < C)
    (hz : (N:ℝ)^η + 1 ≤ z) (hB : Engine σ N η C) (hi : i ∈ tags N z)
    (hw : Rows N z w) :
    price σ N (slice N z i) w ≤ 2*fee N z C + 2*(1+log N)^9 * loss N (slice N z i) w := by
  refine (price_box hσ' hN (slice_ne hi) w).trans (add_le_add ?_ le_rfl)
  rw [two_mul]
  exact add_le_add
    (column_cost hσ' hN hl hC hz hB hi (make_column hw hi _ (fun m => (attained (slice_ne hi) w m).2)))
    (column_cost hσ' hN hl hC hz hB hi (make_column hw hi _ (fun m => (attained (slice_ne hi) w m).1)))

set_option maxHeartbeats 1200000 in
private lemma price_partition (N : ℕ) (z : ℝ) (w : ℕ → ℕ → ℝ) :
    price σ N (primes N z) w ≤ ∑ i ∈ tags N z, price σ N (slice N z i) w := by
  unfold price bill3
  rw [sum_comm (s:=tags N z)]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h (f : ℕ → ℝ) : (∑ i ∈ tags N z, ∑ p ∈ slice N z i, f p) =
      ∑ p ∈ primes N z, f p :=
    sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem _ hp) f
  unfold deviation
  refine le_trans ?_ (abs_sum_le_sum_abs _ _)
  rw [sum_sub_distrib,← sum_div]
  unfold hits total
  rw [h,h]

private lemma global_bound (hσ' : σ < 1/2) (hN : 1 ≤ N) (hl : 2 ≤ log N) (hC : 0 < C)
    (hz : (N:ℝ)^η + 1 ≤ z) (hB : Engine σ N η C) (hw : Rows N z w) :
    price σ N (primes N z) w ≤ 2 * log N^91 * (2 * fee N z C) +
      2*(1+log N)^9 * (4 * N / scale N * (1+log N) * (32*log N)) := by
  refine (price_partition (σ:=σ) N z w).trans ((sum_le_sum fun i hi =>
    slice_cost hσ' hN hl hC hz hB hi hw).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hf := fee_nn N (lt_of_lt_of_le (by positivity) hz) hC
  have hh : 0 < log N := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_right (tags_small hl z) (by positivity))
    (mul_le_mul_of_nonneg_left (loss_total hw hl) (by positivity))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma fee_paid (hN : 1 ≤ N) (hl : 33554432 ≤ log N) (hC : C ≤ log N)
    (hz : log N ^ 160 ≤ z) :
    2 * log N^91 * (2 * fee N z C) +
    2*(1+log N)^9 * (4 * N / scale N * (1+log N) * (32*log N)) ≤
    (N:ℝ) / log N ^ 42 := by
  let L := log N
  have hL : 1 ≤ L := by unfold L; linarith
  have hp : 0 < L := zero_lt_one.trans_le hL
  have h₁ : 1 + L ≤ 2*L := by linarith
  have hz' : 0 < z := lt_of_lt_of_le (by positivity : 0 < L^160) hz
  have hf : fee N z C ≤ L * N / L ^ 180 + 2*(2*L)^17 * (16*N/L^160) := by
    unfold fee
    change C * N / L ^ 180 + 2*(1+L)^17 * (16*N/z) ≤ _
    exact add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))
      (mul_le_mul (by gcongr)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hz) (by positivity) (by positivity))
  have hh : 4 * N / scale N * (1+log N) * (32*log N) ≤
      4 * N / L ^90 * (2*L) * (32*L) := by
    change 4 * N / L ^90 * (1+L) * (32*L) ≤ _
    gcongr
  calc
    _ ≤ 2 * L^91 * (2 * (L * N / L ^ 180 + 2*(2*L)^17 * (16*N/L^160))) +
        2*(2*L)^9 * (4*N/L^90 * (2*L) * (32*L)) := by
      change 2 * L^91 * (2 * fee N z C) +
        2*(1+L)^9 * (4 * N / L^90 * (1+L) * (32*L)) ≤ _
      gcongr
    _ = 4 * (N / L^88) + 16777216 * (N / L^52) + 262144 * (N / L^79) := by
      field_simp
      ring
    _ ≤ 4 * (N / L^43) + 16777216 * (N / L^43) + 262144 * (N / L^43) := by
      have hh' (n : ℕ) (hn : 43 ≤ n) : (N:ℝ)/L^n ≤ N/L^43 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hL hn)
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hh' 88 (by decide)) (by norm_num))
        (mul_le_mul_of_nonneg_left (hh' 52 (by decide)) (by norm_num)))
        (mul_le_mul_of_nonneg_left (hh' 79 (by decide)) (by norm_num))
    _ ≤ _ := by
      change _ ≤ N / L^42
      field_simp
      linarith

private lemma log_cut (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, log N ^ 160 ≤ (N:ℝ)^η ∧ (N:ℝ)^(η/2)+1 ≤ (N:ℝ)^η := by
  have he := (isLittleO_log_rpow_rpow_atTop (160:ℕ) hη).bound (by norm_num : (0:ℝ) < 1)
  have hg := (tendsto_rpow_atTop (by linarith : 0 < η/2)).eventually (eventually_ge_atTop 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,
    tendsto_natCast_atTop_atTop.eventually hg, eventually_ge_atTop 1] with N hb hg hN
  constructor
  · simpa [Real.norm_of_nonneg (show 0 ≤ (N:ℝ)^η by positivity)] using
      (le_trans (le_abs_self _) (show |log N ^ ((160:ℕ):ℝ)| ≤ 1 * ‖(N:ℝ)^η‖ from hb))
  have heq : (N:ℝ)^η = (N:ℝ)^(η/2) * (N:ℝ)^(η/2) := by
    rw [← rpow_add (by positivity),add_halves]
  rw [heq]
  change 2 ≤ (N:ℝ)^(η/2) at hg
  nlinarith

private theorem prime_variation_bv (hσ' : σ < 1/2) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℕ → ℝ, Rows N ((N:ℝ)^η) w →
      price σ N (primes N ((N:ℝ)^η)) w ≤ (N:ℝ)/log N ^ 42 := by
  obtain ⟨C,hC,hB⟩ := engine_eventually hσ' (by linarith : 0 < η/2)
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,hB,log_cut hη,hlog.eventually (eventually_ge_atTop C),
    hlog.eventually (eventually_ge_atTop 33554432)] with N hN hb hz hc hl
  change 33554432 ≤ log N at hl
  intro w hw
  exact (global_bound hσ' hN (by linarith) hC hz.2 hb hw).trans (fee_paid hN hl hc hz.1)

private def cut (s : ℝ) (t : ℕ) (w : ℕ → ℕ → ℝ) (p m : ℕ) :=
  max (s * rowPart t w p m) 0 / 2

private lemma clip_dist (s x y : ℝ) (hs : |s| = 1) :
    |max (s*x) 0 / 2 - max (s*y) 0 / 2| ≤ |x-y| / 2 := by
  have he : |s*x - s*y| = |x-y| := by rw [← mul_sub,abs_mul,hs,one_mul]
  rw [← he]
  obtain ⟨ha,hb⟩ := abs_le.mp (le_refl |s*x - s*y|)
  apply abs_le.mpr
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (s*x - s*y)]

set_option maxHeartbeats 800000 in
private lemma cut_rows {ξ s : ℝ} (hl : 2 ≤ log N) (hw : rows N ξ w)
    (hs : |s| = 1) (t : ℕ) : Rows N ((N:ℝ)^ξ) (cut s t w) := by
  have hu (p) (hp : p ∈ P N ξ) (m) (hm : m ∈ Icc 1 N) :
      cut s t w p m ∈ Set.Icc (0:ℝ) 2 := by
    have he : |s * rowPart t w p m| ≤ 4 := by
      rw [abs_mul,hs,one_mul]
      unfold rowPart
      split
      · exact (hw.1 p hp m hm).1
      norm_num
    unfold cut
    exact ⟨by positivity, (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (max_le ((le_abs_self _).trans (by linarith)) (by norm_num))⟩
  constructor
  · intro p hp m hm
    exact ⟨(hu p hp m hm).1, (hu p hp m hm).2.trans (by norm_num)⟩
  · intro p hp m hm hn
    have hpm : 2 ≤ m ∧ p*m < t := by
      by_contra h
      simp [cut,rowPart,h] at hn
    have hne : w p m ≠ 0 := by
      intro h
      simp [cut,rowPart,h] at hn
    obtain ⟨hlt,_,hd⟩ := (hw.1 p hp m hm).2 hne
    have hm' := (mem_Icc.mp hm).1
    exact ⟨hlt.le, (hd m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)).trans
      (Nat.cast_le.mpr (Nat.minFac_le (by omega))),hd⟩
  intro m hm
  obtain ⟨V,hV,hd⟩ := hw.2 m hm
  refine ⟨fun p => V p / 2 + if p*m < t then 0 else 2, ?_, ?_⟩
  · intro p hp
    obtain ⟨ha,hb⟩ := hV p hp
    simp only [Set.mem_Icc]
    split <;> constructor <;> linarith
  intro p hp r hr hpr
  have hdiff := hd p hp r hr hpr
  have hmono := (abs_nonneg _).trans hdiff
  by_cases hr' : r*m < t
  · have hp' := lt_of_le_of_lt (Nat.mul_le_mul_right m hpr) hr'
    simp only [hr',hp',ite_true]
    by_cases hm' : 2 ≤ m
    · simp only [cut,rowPart,hm',hp',hr',and_self,ite_true]
      exact (clip_dist s _ _ hs).trans (by linarith)
    simp [cut,rowPart,hm']
    linarith
  simp only [hr',ite_false]
  have he : cut s t w r m = 0 := by simp [cut,rowPart,hr']
  rw [he,sub_zero,abs_of_nonneg (hu p hp m hm).1]
  split
  · linarith [(hu p hp m hm).2]
  next h =>
    have he' : cut s t w p m = 0 := by simp [cut,rowPart,h]
    rw [he']
    linarith

private lemma linear_dev (N q : ℕ) (S : Finset ℕ) (w u v : ℕ → ℕ → ℝ)
    (he : ∀ p m, w p m = 2 * (u p m - v p m)) :
    deviation N q S w ≤ 2 * (deviation N q S u + deviation N q S v) := by
  have ht : total N S w = 2 * (total N S u - total N S v) := by
    simp only [total,he,mul_sum,← sum_sub_distrib]
  have hh : hits N q S w = 2 * (hits N q S u - hits N q S v) := by
    simp only [hits,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
    split
    · exact he p m
    ring
  unfold deviation
  rw [ht,hh,show 2 * (hits N q S u - hits N q S v) -
      2 * (total N S u - total N S v) / q.totient =
      2 * ((hits N q S u - total N S u / q.totient) -
        (hits N q S v - total N S v / q.totient)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)

private lemma combine (N : ℕ) (σ ξ : ℝ) (w : ℕ → ℕ → ℝ) (t : ℕ) :
    cost N σ ξ (rowPart t w) ≤
      2 * (cost N σ ξ (cut 1 t w) + cost N σ ξ (cut (-1) t w)) := by
  unfold cost dev
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_add,mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left (linear_dev _ _ _ _ _ _ ?_) (by positivity)
  intro p m
  simp only [cut,one_mul,neg_one_mul,max_def]
  split_ifs <;> linarith

end RowConv

open RowConv Filter Real

theorem conv_cost (ξ σ : ℝ) (hξ : 0 < ξ) (hσ : 0 < σ) (hσ' : σ < 1/2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (w : ℕ → ℕ → ℝ), rows N ξ w →
      ∀ t : ℕ, cost N σ ξ (rowPart t w) ≤ (N:ℝ) / (Real.log N)^40 := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [prime_variation_bv hσ' hξ,hlog.eventually (eventually_ge_atTop 2)]
    with N hb hl
  change 2 ≤ log N at hl
  intro w hw t
  have hc (s : ℝ) (hs : |s| = 1) :
      cost N σ ξ (cut s t w) ≤ (N:ℝ)/log N ^ 42 :=
    hb _ (cut_rows hl hw hs t)
  refine (combine N σ ξ w t).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (hc 1 (by norm_num)) (hc (-1) (by norm_num))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  have hp : 0 < log N := by linarith
  have hsq : 4 ≤ log N ^ 2 := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α:=ℝ) N)]

end QSgn
