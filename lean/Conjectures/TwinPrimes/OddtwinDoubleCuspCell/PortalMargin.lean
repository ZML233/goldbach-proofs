import Conjectures.TwinPrimes.OddtwinCartierWedgeCell.Limit

/- The Cartier estimate with an arbitrary *strict* margin, for every
   odd characteristic. The vanishing diagonal then follows by finite
   subdivision, independently of the mesh used to define a cell.

   Adapted from OddtwinCartierWedgeCell.Limit, keeping the already
   verified near-diagonal, negligible-error, and model estimates. -/

namespace Wedge
def Band.portalRoomy (c : Band) (p : ℕ) := 2 ≤ p ∧
    (p:ℝ) * c.hi < 1 + ((p:ℝ)-2) * c.lo
end Wedge

namespace Wedge.PortalMargin

open OddCarrier Polynomial Finset Filter OddGoldbach
open OddGoldbach.Pattern.Degree OddGoldbach.Pattern.Degree.Assembly
open DswLeastPrime AxisProof
open scoped Classical
noncomputable section

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

-- The two marks contribute a factor of 1/y each, independently of their degrees.
private lemma far_main_bound {n y v u : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hy : 1 ≤ y) (hu : 0 < u) (huv : u ≤ v) (hn : u + v ≤ n) (a : 𝓚) (h : Poly) :
    (2 : ℝ)^5 * κ^5 * ((pairs n y a h v u).card : ℝ) * (𝓺 : ℝ)^(n-u-v) *
      OddGoldbach.avoid y h ≤ (2 : ℝ)^5 * κ^5 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h / (y : ℝ)^2 := by
  have hcard := pairs_size h a n hy (hu.trans_le huv) hu
  have hp : (𝓺 : ℝ)^(v+u) * (𝓺 : ℝ)^(n-u-v) = (𝓺 : ℝ)^n := by
    rw [← pow_add, show v + u + (n-u-v) = n by omega]
  calc
    _ ≤ (2 : ℝ)^5 * κ^5 * ((𝓺 : ℝ)^(v+u) / (y : ℝ)^2) * (𝓺 : ℝ)^(n-u-v) *
          OddGoldbach.avoid y h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)) (avoid_positive y h).le
    _ = (2 : ℝ)^5 * κ^5 * ((𝓺 : ℝ)^(v+u) * (𝓺 : ℝ)^(n-u-v)) *
          OddGoldbach.avoid y h / (y : ℝ)^2 := by ring
    _ = _ := by rw [hp]

set_option maxHeartbeats 700000 in
theorem far_bound (c : Band) (hfit : c.portalRoomy 𝓹) (hc : c.ok) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
      ∀ᶠ n : ℕ in atTop,
        let y := ⌊κ * (n : ℝ)⌋₊
        ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
        h - C (1-a) * X^n ∈ vectors n →
        ∀ v u : ℕ, 0 < u → u ≤ v → (v:ℝ)/n ∈ Set.Ico c.lo c.hi → (u:ℝ)/n ∈ Set.Ico c.lo c.hi → n ≤ (v-u)^2 →
          |biCell n y c a h v u| ≤ farCap n y κ h := by
  let δ := 1+((𝓹:ℝ)-2)*c.lo - (𝓹:ℝ)*c.hi
  have hδ : 0 < δ := sub_pos.mpr hfit.2
  have hgap : (𝓹:ℝ)*c.hi + δ ≤ 1+((𝓹:ℝ)-2)*c.lo := by dsimp only [δ]; linarith
  obtain ⟨k, hk, hrow⟩ := dsw_realRow_cartier δ hδ 5
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N, hN⟩ := hrow κ hκ hκk
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (⌈1 / κ⌉₊),
    eventually_ge_atTop (1 : ℕ)] with n hn hnκ hn₁
  intro y a ha h hh htop v u hu huv hv hlu hfar
  have hy : 1 ≤ y := by
    have hn' : (1 : ℝ) / κ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hnκ)
    rw [div_le_iff₀ hκ, mul_comm] at hn'
    exact Nat.le_floor (by push_cast; exact hn')
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn₁
  have hsmall := (div_lt_iff₀ hnpos).mp (hv.2.trans_le c.cap)
  have htwice : 2 * v ≤ n := by
    exact_mod_cast (show (2 : ℝ) * v ≤ n by linarith only [hsmall, hnpos])
  have hsum : u + v ≤ n := by omega
  have hmargin : ((𝓹 - 1 : ℕ) : ℝ) * ((v-u : ℕ):ℝ) + δ * (n:ℝ) ≤ ((n-u-v : ℕ):ℝ) := by
    rw [Nat.cast_sub huv, Nat.cast_sub (by omega : v ≤ n-u), Nat.cast_sub (by omega : u ≤ n)]
    have hx := (div_lt_iff₀ hnpos).mp hv.2
    have hy₁ := (le_div_iff₀ hnpos).mp hlu.1
    have hc₁ := mul_le_mul_of_nonneg_right hgap hnpos.le
    have hp : (2:ℝ) ≤ 𝓹 := by exact_mod_cast hfit.1
    have hx' := mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg 𝓹 : (0:ℝ) ≤ 𝓹)
    have hy' := mul_le_mul_of_nonneg_left hy₁ (sub_nonneg.mpr hp)
    rw [Nat.cast_sub (Nat.le_trans (by decide : 1 ≤ 2) hfit.1),Nat.cast_one]
    linarith only [hc₁,hx',hy']
  obtain ⟨A₀, C₀, hAC⟩ := choose_pair n y a h v u
  have hcoord : ∀ r ∈ pairs n y a h v u, A₀ r ∈ monics (n-v) ∧ C₀ r ∈ monics (n-u) ∧
      r.2 * C₀ r = C a * r.1 * A₀ r + h := by
    intro r hr
    obtain ⟨hm, he⟩ := mem_filter.mp (hAC r hr)
    obtain ⟨hA, hC⟩ := mem_product.mp hm
    exact ⟨hA, hC, he⟩
  have hraw := hN n hn a ha h hh htop u v huv htwice hfar hmargin
    (pairs n y a h v u) (fun _ hr => pair_data hr) A₀ C₀ hcoord
    OddGoldbach.μ OddGoldbach.Pattern.Degree.μ_le
  have hwt : |φ c ((v : ℝ) / n) * φ c ((u : ℝ) / n)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (φ_bound c hc _) (φ_bound c hc _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [cell_coords c ha h hsum A₀ C₀ hAC, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hwt).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans (hraw.trans ?_)
  exact add_le_add (far_main_bound hκ hy hu huv hsum a h) le_rfl

end
end Wedge.PortalMargin

namespace Wedge.PortalMargin
open Finset Polynomial Filter OddCarrier OddGoldbach DswRoughEmpty AxisProof
open OddGoldbach.Pattern.Degree
open scoped Classical
noncomputable section

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma opposite {n : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (ht : h - C (1-a)*X^n ∈ vectors n) :
    -C a⁻¹ * h - C (1-a⁻¹)*X^n ∈ vectors n := by
  have hm := DswRoughEmpty.scale_mem_vectors (-a⁻¹) ht
  have he : -a⁻¹ * (1-a) = 1-a⁻¹ := by
    rw [neg_mul, mul_sub, mul_one, inv_mul_cancel₀ ha, neg_sub]
  rw [mul_sub, ← mul_assoc, ← map_mul, he, map_neg] at hm
  exact hm

private lemma both_orders {n y : ℕ} {c : Band} {κ : ℝ} (hk : 0 < κ)
    (hf : ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 → h - C (1-a)*X^n ∈ vectors n →
        ∀ v u : ℕ, 0 < u → u ≤ v → (v:ℝ)/n ∈ Set.Ico c.lo c.hi → (u:ℝ)/n ∈ Set.Ico c.lo c.hi → n ≤ (v-u)^2 →
          |biCell n y c a h v u| ≤ farCap n y κ h)
    {a : 𝓚} (ha : a ≠ 0) {h : Poly} (hh : h ≠ 0)
    (ht : h - C (1-a)*X^n ∈ vectors n) (v u : ℕ) :
    |biCell n y c a h v u| ≤ farCap n y κ h +
      if Assembly.near n v u then |biCell n y c a h v u| else 0 := by
  have hp : 0 ≤ farCap n y κ h := by
    have hav := avoid_positive y h
    unfold farCap
    exact add_nonneg (div_nonneg (mul_nonneg (by positivity) hav.le) (by positivity))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
  by_cases hnear : Assembly.near n v u
  · rw [ite_eq_left hnear]
    exact le_add_of_nonneg_left hp
  rw [ite_eq_right hnear, add_zero]
  by_cases hz : biCell n y c a h v u = 0
  · rw [hz, abs_zero]
    exact hp
  obtain ⟨hv,hu,hv',hu'⟩ := cell_support hz
  unfold Assembly.near at hnear
  rcases le_total u v with huv | hvu
  · exact hf a ha h hh ht v u hu huv hv' hu' (Nat.sqrt_lt'.mp (by omega)).le
  · have hn : -C a⁻¹ * h ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero ha))) hh
    have hb := hf a⁻¹ (inv_ne_zero ha) _ hn (opposite ha ht)
      u v hv hvu hu' hv' (Nat.sqrt_lt'.mp (by omega)).le
    have he : farCap n y κ (-C a⁻¹ * h) = farCap n y κ h := by
      rw [farCap, farCap, neg_mul, avoid_neg, avoid_C_mul (inv_ne_zero ha)]
    rw [he] at hb
    rw [cell_flip c ha h v u]
    exact hb

private lemma total_bound {n y : ℕ} {c : Band} {κ : ℝ} {a : 𝓚} {h : Poly}
    (hb : ∀ v u : ℕ, |biCell n y c a h v u| ≤ farCap n y κ h +
      if Assembly.near n v u then |biCell n y c a h v u| else 0) :
    |∑ v ∈ range (n+1), ∑ u ∈ range (n+1), biCell n y c a h v u| ≤
      ((n:ℝ)+1)^2 * farCap n y κ h +
      ∑ v ∈ range (n+1), ∑ u ∈ (range (n+1)).filter (Assembly.near n v),
        |biCell n y c a h v u| := by
  have htotal := (abs_sum_le_sum_abs (s := range (n+1))
    (f := fun v => ∑ u ∈ range (n+1), biCell n y c a h v u)).trans
      (sum_le_sum fun v _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => hb v u))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, ← mul_assoc, ← sq] at htotal
  simp only [sum_filter]
  exact htotal

set_option maxHeartbeats 800000 in
theorem raw_limit (c : Band) (hfit : c.portalRoomy 𝓹) (hc : c.ok) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop,
        let y := ⌊κ*(n:ℝ)⌋₊
        ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
          h - C (1-a)*X^n ∈ vectors n →
          |rawBB n y c a h| ≤ 601 * κ^3 * (𝓺:ℝ)^n * OddGoldbach.avoid y h := by
  obtain ⟨k,hk,hfar⟩ := far_bound (baseChar := baseChar) c hfit hc
  refine ⟨min (k/2) (1/400), by positivity, ?_⟩
  intro κ hκ hle
  obtain ⟨hk₁,hk₂⟩ := le_min_iff.mp hle
  filter_upwards [hfar κ hκ (by linarith), near_bound (baseChar := baseChar) c hc κ hκ hk₂,
    errors (baseChar := baseChar) κ hκ (by linarith)] with n hf hn he
  intro y a ha h hh ht
  have hex := expand_bound (n := n) (y := y) hc ha ht
  have hb := total_bound (both_orders hκ hf ha hh ht)
  have hu := abs_sub_le (rawBB n y c a h)
    (∑ v ∈ range (n+1), ∑ u ∈ range (n+1), biCell n y c a h v u) 0
  rw [sub_zero, sub_zero] at hu
  exact hu.trans ((add_le_add hex hb).trans (by
    linarith only [hn a ha h hh ht, he a ha h hh ht]))

set_option maxHeartbeats 1000000 in
theorem combine (c : Band) (hfit : c.portalRoomy 𝓹) (ε : ℝ) (hc : c.ok) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : 𝓚ˣ) (h : Poly),
        h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
        let y := min ⌊κ*(n:ℝ)⌋₊ (n-1)
        |empirical n y (s:𝓚) h (B n c) (B n c) -
          model n y (B n c) * model n y (B n c)| ≤ ε := by
  obtain ⟨k₁, hk₁, hraw⟩ := raw_limit (baseChar := baseChar) c hfit hc
  obtain ⟨k₂, hk₂, hmodel⟩ := modelB_limit c (min 1 (ε/2)) hc (by positivity)
  refine ⟨min (min k₁ k₂) (min (1/2) (ε/2404)), by positivity, ?_⟩
  intro κ hκ hle
  obtain ⟨⟨h₁, h₂⟩, hhalf, hscale⟩ := (show
      (κ ≤ k₁ ∧ κ ≤ k₂) ∧ κ ≤ 1/2 ∧ κ ≤ ε/2404
      from by simpa only [le_min_iff] using hle)
  obtain ⟨A, hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [hraw κ hκ h₁, hmodel κ hκ h₂, eventually_ge_atTop A,
    eventually_ge_atTop 2] with n hr hm hn hn₂
  intro s h hgood
  obtain ⟨hh, ht⟩ := hgood
  have hd : h - C (1-(s:𝓚))*X^n ∈ vectors n := mem_vectors.mpr (mem_degreeLT.mp ht)
  let y := ⌊κ*(n:ℝ)⌋₊
  have hy : 1 ≤ y := by
    apply Nat.le_floor
    have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hn)
    rw [div_lt_iff₀ hκ] at u
    rw [Nat.cast_one, mul_comm]
    exact u.le
  have hsmall : 2*y ≤ n := by
    have hv : (y:ℝ) ≤ κ*n := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α:=ℝ) n)
    exact_mod_cast (show (2:ℝ)*y ≤ n by linarith)
  have hz : min ⌊κ*(n:ℝ)⌋₊ (n-1) = y := min_eq_left (show y ≤ n-1 by omega)
  have hs := hr (s:𝓚) s.ne_zero h hh hd
  rw [avoid_eq] at hs
  have htail : 5/8 * singular y h ≤ EmptyPair.series h := by
    rw [EmptyPair.series_eq h hh (singular_tendsto hh)]
    exact above_cutoff hh hy
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hqn : 0 < (𝓺:ℝ)^n := pow_pos order_pos_real _
  have hraw' := EmptyPair.normalized (c:=1) hn' hκ hqn (by norm_num : (0:ℝ) < 601)
    (singular_pos y h) (euler_pos y) (Nat.lt_floor_add_one _).le (euler_upper y) htail hs
  simp only [one_pow, one_mul, mul_one] at hraw'
  have he₁ : |empirical n y (s:𝓚) h (B n c) (B n c)| ≤ ε/2 := by
    rw [empirical_eq n y _ _ _ _ hd]
    exact hraw'.trans (by linarith only [hscale])
  rw [hz] at hm
  obtain ⟨hm₁,hm₂⟩ := le_min_iff.mp hm
  have he₂ : |model n y (B n c) * model n y (B n c)| ≤ ε/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hm₁).trans hm₂
  dsimp only
  rw [hz]
  exact (abs_sub _ _).trans (by linarith only [he₁, he₂])

end
end Wedge.PortalMargin
