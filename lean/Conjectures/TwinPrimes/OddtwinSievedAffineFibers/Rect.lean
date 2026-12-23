import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Marks
import Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap.Parts
import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell.Bridge
import Conjectures.TwinPrimes.OddtwinCartierWedgeCell.Limit

section
/- Adapted from CGandGameEngineLearner/goldbach-proofs, Apache License 2.0,
   Conjectures.TwinPrimes.OddtwinMinimalPrimeCell, OddtwinCartierWedgeCell
   and OddtwinCartierWedgeCell.Limit. The cutoffs and the positive row margin
   depend on real endpoints. The row argument uses any odd characteristic.
   Both signed marks use the shift 1/3.
   Analytic arguments of Changlong Du, Zihao Shen and HY Wang, main.tex,
   eq:min-prime-cond and eq:char-p-wedge. -/

namespace FruitG1Affine.Rect

open scoped Classical
open Filter

noncomputable section

private lemma char_dvd_card (F : Type) [Field F] [Fintype F] :
    ringChar F ∣ Fintype.card F := by
  have hord : addOrderOf (1 : F) = ringChar F :=
    CharP.eq F (CharP.addOrderOf_one F) inferInstance
  rw [← hord]
  exact addOrderOf_dvd_card

section Minimal

open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ClosureAssembly
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open MinimalCell

private lemma cutoffs {a b l : ℝ} (ha : 1/3 ≤ a) (hab : a < b)
    (hb : b < 3/8) (hq : 4*b-1 < l) :
    ∃ dY d : ℝ, 1/4 < dY ∧ 1 < l + 2*dY ∧ 0 < d ∧ dY < d ∧
      4*d < 1+a ∧ d + 2*b < 1 := by
  have gap : max (1/4 : ℝ) ((1-l)/2) < 1-2*b :=
    max_lt (by linarith only [hb]) (by linarith only [hq])
  obtain ⟨dY, hlow, hhigh⟩ := exists_between gap
  obtain ⟨d, hYd, hd⟩ := exists_between hhigh
  obtain ⟨hY, hlY⟩ := max_lt_iff.mp hlow
  exact ⟨dY, d, hY, by linarith only [hlY], by linarith only [hY, hYd], hYd,
    by linarith only [ha, hab, hd], by linarith only [hd]⟩

private lemma z_scaled (n : ℕ) (a b c : ℝ) :
    PrimeBand.Zc n c (Set.Ico a b) = scaledA a b c n :=
  (aeq a b c n).symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem minimal (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    {a b l e : ℝ} (ha : 1/3 ≤ a) (hab : a < b) (hb : b < 3/8)
    (hl : 1/3 ≤ l) (hle : l < e) (he : e ≤ 19/40) (hq : 4*b-1 < l) :
    Hat.Vanish (F := F) (fun κ n s h =>
      Hat.D κ n s h (PrimeBand.Zc n (1/3) (Set.Ico l e))
        (PrimeBand.Zc n (1/3) (Set.Ico a b))) := by
  have hcard : 3 ≤ Fintype.card F := by
    have hp : 3 ≤ ringChar F := by
      have hp₂ := (CharP.char_is_prime F (ringChar F)).two_le
      have hne : ringChar F ≠ 2 := by
        intro h
        apply h2
        have hcast := CharP.cast_eq_zero F (ringChar F)
        rw [h] at hcast
        simpa using hcast
      omega
    exact hp.trans (Nat.le_of_dvd Fintype.card_pos (char_dvd_card F))
  obtain ⟨dY, d, hY, hlY, hd, hYd, hd4, hdb⟩ := cutoffs ha hab hb hq
  have ha₀ : 0 < a := by linarith only [ha]
  have hb₂ : b < 1/2 := by linarith only [hb]
  have hl₀ : 0 < l := by linarith only [hl]
  have he₀ : 0 ≤ e := (hl₀.trans hle).le
  have he₂ : e < 1/2 := by linarith only [he]
  let c : ℝ := 1/3
  have hc : 0 ≤ c := by norm_num [c]
  have hc₁ : c ≤ 1 := by norm_num [c]
  have unsigned : VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (scaledV l e c n) (scaledA a b c n)) := by
    simp only [veq]
    refine vanishesUniformly_unsignedMark_of_bounded hcard (M_φ := 1) (C₁ := 0) (C₂ := 1)
      he₀ he₂ zero_le_one le_rfl zero_le_one (tag l e c) ?_ (scaledA a b c) ?_
    · intro t
      unfold tag
      split
      next ht => exact w_le hl₀ he₂ hc hc₁ ht
      next => norm_num
    · intro n _ m _ _
      rw [zero_add, one_mul]
      exact scaled_A_bound a b ha₀ hb₂ n c hc hc₁ m
  simp only [HalfIntermediate.hat_D, z_scaled]
  refine vanishesUniformly_roughDiscrepancy_of_directed F (scaledH l e c) (scaledA a b c) ?_
  intro ε hε
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨kP, hP, HP⟩ := emp_peeled_vanish F h2 a b l e dY d c ha₀ hab hb₂ hl₀ he₂
    hY hlY hd hYd hd4 hdb hc hc₁ c hc hc₁ (ε/4) hε4
  obtain ⟨kV, hV, HV⟩ := unsigned (ε/4) hε4
  obtain ⟨kA, hA, HA⟩ := MinimalCell.small (Set.Ico a b) (w c)
    (fun _ ht => by linarith only [hb₂, ht.2])
    (fun _ ht => w_le ha₀ hb₂ hc hc₁ ht) 1 zero_lt_one
  obtain ⟨kH, hH, HH⟩ := MinimalCell.small (Set.Ico l e) (w c)
    (fun _ ht => by linarith only [he₂, ht.2])
    (fun _ ht => w_le hl₀ he₂ hc hc₁ ht) (ε/4) hε4
  obtain ⟨kU, hU, HU⟩ := MinimalCell.small (Set.Ioc (1-e) (1-l)) (fun t => w c (1-t))
    (fun _ ht => by linarith only [hl, ht.2])
    (fun _ ht => w_le hl₀ he₂ hc hc₁ (by constructor <;> linarith only [ht.1, ht.2]))
    (ε/4) hε4
  refine ⟨min kP (min kV (min kA (min kH kU))), by positivity, fun κ hκ hk => ?_⟩
  simp only [le_min_iff] at hk
  filter_upwards [HP κ hκ hk.1, HV κ hκ hk.2.1, HA κ hκ hk.2.2.1,
    HH κ hκ hk.2.2.2.1, HU κ hκ hk.2.2.2.2, eventually_ge_atTop (1:ℕ)]
    with n hpn hvn han hhn hun hn
  let A := scaledA a b c n
  let H := scaledH l e c n
  let V := scaledV l e c n
  have eA : A = ZRawType n (Set.Ico a b) (w c) := aeq a b c n
  have eH : H = ZRawType n (Set.Ico l e) (w c) := aeq l e c n
  have eV : modelMeasure κ n (ZRawType n (Set.Ioc (1-e) (1-l)) (fun t => w c (1-t))) =
      modelMeasure κ n V := by
    unfold modelMeasure
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [vcompl l e c hn p.parts_sum]
  rw [← eA] at han
  rw [← eH] at hhn
  rw [eV] at hun
  have HHb : |modelMeasure κ n H * modelMeasure κ n A| ≤ ε/4 := by
    rw [abs_mul]
    exact (mul_le_mul hhn han (abs_nonneg _) hε4.le).trans (by rw [mul_one])
  have HVb : |modelMeasure κ n V * modelMeasure κ n A| ≤ ε/4 := by
    rw [abs_mul]
    exact (mul_le_mul hun han (abs_nonneg _) hε4.le).trans (by rw [mul_one])
  intro s h hh
  have hp : |empRaw κ n s h (scaledPeeled l e c n) A| ≤ ε/4 := hpn s h hh
  rw [raw_bridge] at hp
  have hv : |directedRoughDiscrepancy F κ n s h V A| ≤ ε/4 := hvn s h hh
  have hs : empiricalPairMeasure F κ n s h H A =
      empiricalPairMeasure F κ n s h (scaledPeeled l e c n) A +
      empiricalPairMeasure F κ n s h V A := by
    have splitH : H = fun m => scaledPeeled l e c n m + V m := by
      funext m
      exact (sub_add_cancel (H m) (V m)).symm
    rw [splitH, empiricalPairMeasure_add_left]
  change |directedRoughDiscrepancy F κ n s h H A| ≤ ε
  unfold directedRoughDiscrepancy at hv ⊢
  rw [hs]
  rw [abs_le] at hp hv HHb HVb ⊢
  constructor <;> linarith only [hp, hv, HHb, HVb]

end Minimal

-- Both endpoints can contribute to the slack. The lower endpoint has
-- coefficient p - 2, which is nonnegative in every characteristic used here.
private lemma row_margin {p a e n u v : ℝ} (hp : 2 ≤ p) (hv : v ≤ e*n) (hu : a*n ≤ u) :
    (p-1)*(v-u) + (1 - (p*e - (p-2)*a))*n ≤ n-u-v := by
  have hp₀ : 0 ≤ p := by linarith only [hp]
  rw [← sub_nonneg]
  calc
    0 ≤ p*(e*n-v) + (p-2)*(u-a*n) := add_nonneg
        (mul_nonneg hp₀ (sub_nonneg.mpr hv))
        (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu))
    _ = _ := by ring

section FarRows

open OddCarrier Polynomial Finset Filter OddGoldbach
open OddGoldbach.Pattern.Degree OddGoldbach.Pattern.Degree.Assembly
open DswLeastPrime AxisProof

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

-- The two marks contribute a factor of 1/y each, independently of their degrees.
private lemma far_main_bound {n y v u : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hy : 1 ≤ y) (hu : 0 < u) (huv : u ≤ v) (hn : u + v ≤ n) (a : 𝓚) (h : Poly) :
    (2 : ℝ)^5 * κ^5 * ((Wedge.pairs n y a h v u).card : ℝ) * (𝓺 : ℝ)^(n-u-v) *
      OddGoldbach.avoid y h ≤ (2 : ℝ)^5 * κ^5 * (𝓺 : ℝ)^n * OddGoldbach.avoid y h / (y : ℝ)^2 := by
  have hcard := Wedge.pairs_size h a n hy (hu.trans_le huv) hu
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

set_option maxHeartbeats 2200000 in
private theorem far_of_margin (c : Wedge.Band)
    (hfit : (𝓹:ℝ)*c.hi - ((𝓹:ℝ)-2)*c.lo < 1) (hc : c.ok) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
      ∀ᶠ n : ℕ in atTop,
        let y := ⌊κ * (n : ℝ)⌋₊
        ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
        h - C (1-a) * X^n ∈ vectors n →
        ∀ v u : ℕ, 0 < u → u ≤ v → (v:ℝ)/n ∈ Set.Ico c.lo c.hi → (u:ℝ)/n ∈ Set.Ico c.lo c.hi → n ≤ (v-u)^2 →
          |Wedge.biCell n y c a h v u| ≤ Wedge.farCap n y κ h := by
  let δ := 1 - ((𝓹:ℝ)*c.hi - ((𝓹:ℝ)-2)*c.lo)
  have hδ : 0 < δ := sub_pos.mpr hfit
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
    rw [Nat.cast_sub (show 1 ≤ 𝓹 from OddCarrier.char_pos), Nat.cast_one]
    have hp₂ : (2 : ℝ) ≤ (𝓹 : ℝ) := by exact_mod_cast OddCarrier.char_prime.two_le
    exact row_margin hp₂ hx.le hy₁
  obtain ⟨A₀, C₀, hAC⟩ := Wedge.choose_pair n y a h v u
  have hcoord : ∀ r ∈ Wedge.pairs n y a h v u, A₀ r ∈ monics (n-v) ∧ C₀ r ∈ monics (n-u) ∧
      r.2 * C₀ r = C a * r.1 * A₀ r + h := by
    intro r hr
    obtain ⟨hm, he⟩ := mem_filter.mp (hAC r hr)
    obtain ⟨hA, hC⟩ := mem_product.mp hm
    exact ⟨hA, hC, he⟩
  have hraw := hN n hn a ha h hh htop u v huv htwice hfar hmargin
    (Wedge.pairs n y a h v u) (fun _ hr => Wedge.pair_data hr) A₀ C₀ hcoord
    OddGoldbach.μ OddGoldbach.Pattern.Degree.μ_le
  have hwt : |Wedge.φ c ((v : ℝ) / n) * Wedge.φ c ((u : ℝ) / n)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (Wedge.φ_bound c hc _) (Wedge.φ_bound c hc _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [Wedge.cell_coords c ha h hsum A₀ C₀ hAC, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hwt).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans (hraw.trans ?_)
  exact add_le_add (far_main_bound hκ hy hu huv hsum a h) le_rfl

end FarRows

section Limits

open Finset Polynomial Filter OddCarrier OddGoldbach DswRoughEmpty AxisProof
open OddGoldbach.Pattern.Degree

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma opposite {n : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (ht : h - C (1-a)*X^n ∈ vectors n) :
    -C a⁻¹ * h - C (1-a⁻¹)*X^n ∈ vectors n := by
  have hm := DswRoughEmpty.scale_mem_vectors (-a⁻¹) ht
  have he : -a⁻¹ * (1-a) = 1-a⁻¹ := by
    rw [neg_mul, mul_sub, mul_one, inv_mul_cancel₀ ha, neg_sub]
  rw [mul_sub, ← mul_assoc, ← map_mul, he, map_neg] at hm
  exact hm

private lemma both_orders {n y : ℕ} {c : Wedge.Band} {κ : ℝ} (hk : 0 < κ)
    (hf : ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 → h - C (1-a)*X^n ∈ vectors n →
        ∀ v u : ℕ, 0 < u → u ≤ v → (v:ℝ)/n ∈ Set.Ico c.lo c.hi → (u:ℝ)/n ∈ Set.Ico c.lo c.hi → n ≤ (v-u)^2 →
          |Wedge.biCell n y c a h v u| ≤ Wedge.farCap n y κ h)
    {a : 𝓚} (ha : a ≠ 0) {h : Poly} (hh : h ≠ 0)
    (ht : h - C (1-a)*X^n ∈ vectors n) (v u : ℕ) :
    |Wedge.biCell n y c a h v u| ≤ Wedge.farCap n y κ h +
      if Assembly.near n v u then |Wedge.biCell n y c a h v u| else 0 := by
  have hp : 0 ≤ Wedge.farCap n y κ h := by
    have hav := avoid_positive y h
    unfold Wedge.farCap
    exact add_nonneg (div_nonneg (mul_nonneg (by positivity) hav.le) (by positivity))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
  by_cases hnear : Assembly.near n v u
  · rw [ite_eq_left hnear]
    exact le_add_of_nonneg_left hp
  rw [ite_eq_right hnear, add_zero]
  by_cases hz : Wedge.biCell n y c a h v u = 0
  · rw [hz, abs_zero]
    exact hp
  obtain ⟨hv,hu,hv',hu'⟩ := Wedge.cell_support hz
  unfold Assembly.near at hnear
  rcases le_total u v with huv | hvu
  · exact hf a ha h hh ht v u hu huv hv' hu' (Nat.sqrt_lt'.mp (by omega)).le
  · have hn : -C a⁻¹ * h ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero ha))) hh
    have hb := hf a⁻¹ (inv_ne_zero ha) _ hn (opposite ha ht)
      u v hv hvu hu' hv' (Nat.sqrt_lt'.mp (by omega)).le
    have he : Wedge.farCap n y κ (-C a⁻¹ * h) = Wedge.farCap n y κ h := by
      rw [Wedge.farCap, Wedge.farCap, neg_mul, avoid_neg, avoid_C_mul (inv_ne_zero ha)]
    rw [he] at hb
    rw [Wedge.cell_flip c ha h v u]
    exact hb

private lemma total_bound {n y : ℕ} {c : Wedge.Band} {κ : ℝ} {a : 𝓚} {h : Poly}
    (hb : ∀ v u : ℕ, |Wedge.biCell n y c a h v u| ≤ Wedge.farCap n y κ h +
      if Assembly.near n v u then |Wedge.biCell n y c a h v u| else 0) :
    |∑ v ∈ range (n+1), ∑ u ∈ range (n+1), Wedge.biCell n y c a h v u| ≤
      ((n:ℝ)+1)^2 * Wedge.farCap n y κ h +
      ∑ v ∈ range (n+1), ∑ u ∈ (range (n+1)).filter (Assembly.near n v),
        |Wedge.biCell n y c a h v u| := by
  have htotal := (abs_sum_le_sum_abs (s := range (n+1))
    (f := fun v => ∑ u ∈ range (n+1), Wedge.biCell n y c a h v u)).trans
      (sum_le_sum fun v _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => hb v u))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, ← mul_assoc, ← sq] at htotal
  simp only [sum_filter]
  exact htotal

set_option maxHeartbeats 1800000 in
private theorem raw_of_margin (c : Wedge.Band)
    (hfit : (𝓹:ℝ)*c.hi - ((𝓹:ℝ)-2)*c.lo < 1) (hc : c.ok) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop,
        let y := ⌊κ*(n:ℝ)⌋₊
        ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
          h - C (1-a)*X^n ∈ vectors n →
          |Wedge.rawBB n y c a h| ≤ 601 * κ^3 * (𝓺:ℝ)^n * OddGoldbach.avoid y h := by
  obtain ⟨k,hk,hfar⟩ := far_of_margin (baseChar := baseChar) c hfit hc
  refine ⟨min (k/2) (1/400), by positivity, ?_⟩
  intro κ hκ hle
  obtain ⟨hk₁,hk₂⟩ := le_min_iff.mp hle
  filter_upwards [hfar κ hκ (by linarith), Wedge.near_bound (baseChar := baseChar) c hc κ hκ hk₂,
    Wedge.errors (baseChar := baseChar) κ hκ (by linarith)] with n hf hn he
  intro y a ha h hh ht
  have hex := Wedge.expand_bound (n := n) (y := y) hc ha ht
  have hb := total_bound (both_orders hκ hf ha hh ht)
  have hu := abs_sub_le (Wedge.rawBB n y c a h)
    (∑ v ∈ range (n+1), ∑ u ∈ range (n+1), Wedge.biCell n y c a h v u) 0
  rw [sub_zero, sub_zero] at hu
  exact hu.trans ((add_le_add hex hb).trans (by
    linarith only [hn a ha h hh ht, he a ha h hh ht]))

set_option maxHeartbeats 2400000 in
private theorem combine_of_margin (c : Wedge.Band)
    (hfit : (𝓹:ℝ)*c.hi - ((𝓹:ℝ)-2)*c.lo < 1) (ε : ℝ) (hc : c.ok) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : 𝓚ˣ) (h : Poly),
        h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
        let y := min ⌊κ*(n:ℝ)⌋₊ (n-1)
        |empirical n y (s:𝓚) h (Wedge.B n c) (Wedge.B n c) -
          model n y (Wedge.B n c) * model n y (Wedge.B n c)| ≤ ε := by
  obtain ⟨k₁, hk₁, hraw⟩ := raw_of_margin (baseChar := baseChar) c hfit hc
  obtain ⟨k₂, hk₂, hmodel⟩ := Wedge.modelB_limit c (min 1 (ε/2)) hc (by positivity)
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
  have he₁ : |empirical n y (s:𝓚) h (Wedge.B n c) (Wedge.B n c)| ≤ ε/2 := by
    rw [empirical_eq n y _ _ _ _ hd]
    exact hraw'.trans (by linarith only [hscale])
  rw [hz] at hm
  obtain ⟨hm₁,hm₂⟩ := le_min_iff.mp hm
  have he₂ : |model n y (Wedge.B n c) * model n y (Wedge.B n c)| ≤ ε/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hm₁).trans hm₂
  dsimp only
  rw [hz]
  exact (abs_sub _ _).trans (by linarith only [he₁, he₂])

end Limits

open DswCubicOT.RoughDiscrepancy

private def mix (t : ℝ) (f g : Multiset ℕ → ℝ) : Multiset ℕ → ℝ :=
  fun m => 1/2 * f m + t * g m

-- Polarize on the common enclosing interval, counting both weights on the overlap.
set_option maxHeartbeats 1200000 in
private lemma polarize {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    Hat.D κ n s h f g =
      Hat.D κ n s h (mix (1/2) f g) (mix (1/2) f g) -
      Hat.D κ n s h (mix (-(1/2)) f g) (mix (-(1/2)) f g) := by
  unfold mix
  simp only [HalfIntermediate.hat_D, roughDiscrepancy_add_left, roughDiscrepancy_add_right,
    roughDiscrepancy_const_mul_left, roughDiscrepancy_const_mul_right]
  rw [roughDiscrepancy_symm F κ n s h g f]
  ring

private lemma char_five (F : Type) [Field F] [Fintype F] (h625 : Fintype.card F = 625) :
    CharP F 5 := by
  have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have hd := char_dvd_card F
  rw [h625, show (625 : ℕ) = 5^4 by norm_num] at hd
  have hchar : ringChar F = 5 :=
    ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
  rw [← hchar]
  infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem wedge_char (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p] (hp : 3 ≤ p)
    {a b l e : ℝ} (ha : 1/3 ≤ a) (hab : a < b) (hae : a ≤ l) (hbe : b ≤ e)
    (hle : l < e) (he : e ≤ 19/40) (hq : (p:ℝ)*e - ((p:ℝ)-2)*a < 1) :
    Hat.Vanish (F := F) (fun κ n s h =>
      Hat.D κ n s h (PrimeBand.Zc n (1/3) (Set.Ico l e))
        (PrimeBand.Zc n (1/3) (Set.Ico a b))) := by
  letI : OddCarrier.Data p := DswRoughEmpty.mkOddData3 F p hp
  have ha₀ : 0 < a := by linarith only [ha]
  have hI (x : ℝ) (hx : x ∈ Set.Ico l e) : x ∈ Set.Ico a e :=
    ⟨hae.trans hx.1, hx.2⟩
  have hJ (x : ℝ) (hx : x ∈ Set.Ico a b) : x ∈ Set.Ico a e :=
    ⟨hx.1, hx.2.trans_le hbe⟩
  let f := fun x : ℝ => if x ∈ Set.Ico l e then x-1/3 else 0
  let g := fun x : ℝ => if x ∈ Set.Ico a b then x-1/3 else 0
  let X := fun n : ℕ => PrimeBand.Zc n (1/3) (Set.Ico l e)
  let Y := fun n : ℕ => PrimeBand.Zc n (1/3) (Set.Ico a b)
  let band := fun t : ℝ => Wedge.Band.mk a e (fun x => 1/2 * f x + t * g x) ha₀ he
  have ok (t : ℝ) (ht : |t| ≤ 1/2) : (band t).ok := by
    intro x hx
    change x ∈ Set.Ico a e at hx
    have hw : |x-1/3| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [ha, he, hx.1, hx.2]
    have hf : |f x| ≤ 1 := by
      unfold f
      split
      · exact hw
      · norm_num
    have hg : |g x| ≤ 1 := by
      unfold g
      split
      · exact hw
      · norm_num
    change |1/2 * f x + t * g x| ≤ 1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [hf, mul_le_mul ht hg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)]
  have mark (t : ℝ) (n : ℕ) : Wedge.B n (band t) = mix t (X n) (Y n) := by
    funext m
    rw [Wedge.B_as]
    dsimp only [X, Y, mix, PrimeBand.Zc, partLabels, partWeight, TPLowSq.marks]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have aux (x u : ℝ) :
        u * Wedge.φ (band t) x =
        1/2 * (if x ∈ Set.Ico l e then (if x = 1/2 then (1:ℝ)/2 else 1) * (x-1/3) * u else 0)
        + t * (if x ∈ Set.Ico a b then (if x = 1/2 then (1:ℝ)/2 else 1) * (x-1/3) * u else 0) := by
      dsimp only [Wedge.φ, band, f, g]
      by_cases hs : x ∈ Set.Ico a e
      · have hn : x ≠ 1/2 := by linarith only [hs.2, he]
        rw [ite_eq_left hs]
        simp only [ite_eq_right hn]
        split_ifs <;> ring
      · have hni : x ∉ Set.Ico l e := fun h => hs (hI x h)
        have hnj : x ∉ Set.Ico a b := fun h => hs (hJ x h)
        simp only [ite_eq_right hs, ite_eq_right hni, ite_eq_right hnj]
        ring
    rw [aux] <;> split_ifs <;> rfl
  have decay (t : ℝ) (ht : |t| ≤ 1/2) :
      Hat.Vanish (F := F) (fun κ n s h =>
        Hat.D κ n s h (mix t (X n) (Y n)) (mix t (X n) (Y n))) := by
    intro ε hε
    obtain ⟨k, hk, H⟩ := combine_of_margin (baseChar := p) (band t)
      (by rw [OddCarrier.char_eq]; exact hq) ε (ok t ht) hε
    refine ⟨k, hk, fun κ hκ hκk => ?_⟩
    filter_upwards [H κ hκ hκk] with n hn s h hh
    change |Hat.D κ n s h (mix t (X n) (Y n)) (mix t (X n) (Y n))| ≤ ε
    rw [← mark t n, Hat.D, add_div, add_halves]
    exact hn s h hh
  intro ε hε
  obtain ⟨k, hk, H⟩ := decay (1/2) (by norm_num) (ε/2) (half_pos hε)
  obtain ⟨v, hv, G⟩ := decay (-(1/2)) (by norm_num) (ε/2) (half_pos hε)
  refine ⟨min k v, lt_min hk hv, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ (hκk.trans (min_le_left _ _)),
    G κ hκ (hκk.trans (min_le_right _ _))] with n h₁ h₂ s h hh
  change |Hat.D κ n s h (X n) (Y n)| ≤ ε
  rw [polarize]
  exact (abs_sub _ _).trans ((add_le_add (h₁ s h hh) (h₂ s h hh)).trans_eq (add_halves ε))

theorem wedge (F : Type) [Field F] [Fintype F] (h625 : Fintype.card F = 625)
    {a b l e : ℝ} (ha : 1/3 ≤ a) (hab : a < b) (hae : a ≤ l) (hbe : b ≤ e)
    (hle : l < e) (he : e ≤ 19/40) (hq : 5*e-3*a < 1) :
    Hat.Vanish (F := F) (fun κ n s h =>
      Hat.D κ n s h (PrimeBand.Zc n (1/3) (Set.Ico l e))
        (PrimeBand.Zc n (1/3) (Set.Ico a b))) := by
  letI : CharP F 5 := char_five F h625
  refine wedge_char F 5 (by norm_num) ha hab hae hbe hle he ?_
  simpa only [Nat.cast_ofNat, show (5 : ℝ) - 2 = 3 by norm_num] using hq

end
end FruitG1Affine.Rect
end
