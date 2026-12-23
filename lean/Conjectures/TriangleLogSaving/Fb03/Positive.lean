import Conjectures.TriangleLogSaving.Fb03.CutBase
import Conjectures.TriangleLogSaving.Pf17.MajorArcs

noncomputable section
namespace Rect
open Finset Filter
open scoped Classical
open Real (log)

private def band (a d : ℕ) := (Ioc a (a+d)).filter Nat.Prime

-- PF17 at modulus one gives a fixed small relative error.
private lemma small_error :
    ∀ᶠ n : ℕ in atTop, |(∑ p ∈ Ioc 0 n, PF.theta p) - n| ≤ (n:ℝ)/2000 := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [PF.arc_sw 0 1, hl.eventually (eventually_ge_atTop 2000)] with n hn hlog
  have hcut : PF.cut n - 1 ≤ n := by
    rw [PF.cut, Nat.add_sub_cancel]
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.pow_nthRoot_le (.inl (by decide)))
  have hs := hn n 1 1 hcut le_rfl le_rfl (by simp) (Nat.coprime_one_right _)
  have he : |(∑ p ∈ Ioc 0 n, PF.theta p) - n| ≤ (n:ℝ)/log n := by
    simpa only [Nat.modEq_one, ite_true, Nat.totient_one, Nat.cast_one, div_one, pow_one] using hs
  exact he.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog)

private lemma band_bound {N X a d : ℕ}
    (hs : ∀ n : ℕ, N ≤ n → |(∑ p ∈ Ioc 0 n, PF.theta p) - n| ≤ (n:ℝ)/2000)
    (ha : N ≤ a) (hd : a ≤ 360*d) (hx : a+d ≤ X) :
    (d:ℝ) ≤ 2 * log X * ((band a d).card:ℝ) := by
  have he := (abs_le.mp (hs a ha)).2
  have hf := (abs_le.mp (hs (a+d) (ha.trans (Nat.le_add_right a d)))).1
  rw [← sum_Ioc_consecutive PF.theta (Nat.zero_le a) (Nat.le_add_right a d),
    Nat.cast_add] at hf
  have hu : (∑ p ∈ Ioc a (a+d), PF.theta p) ≤ ((band a d).card:ℝ) * log X := by
    calc
      _ = ∑ p ∈ band a d, log p := by rw [band, sum_filter]; rfl
      _ ≤ ∑ _p ∈ band a d, log X := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hh,hpr⟩ := mem_filter.mp hp
        exact Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
          (Nat.cast_le.mpr ((mem_Ioc.mp hh).2.trans hx))
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hd' : (a:ℝ) ≤ 360*d := by exact_mod_cast hd
  linarith only [he,hf,hu,hd', Nat.cast_nonneg (α := ℝ) d]

private def triples (w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  band (360*w^2) (w^2) ×ˢ (band (8*w) w ×ˢ band (20*w) w)

private def place (z : ℕ × ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ :=
  ⟨z.1+z.2.1*z.2.2, z.2⟩

private lemma place_injective : Function.Injective place := by
  rintro ⟨t,p,m⟩ ⟨t',p',m'⟩ h
  have hp := congrArg (fun z : Σ _ : ℕ, ℕ × ℕ => z.2) h
  change (p,m) = (p',m') at hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  have ht := congrArg Sigma.fst h
  change t+p*m = t'+p*m at ht
  rw [Nat.add_right_cancel ht]

private def wins (X : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  ((E X).sigma (fun n => rect n)).filter fun z => Nat.Prime (z.1-z.2.1*z.2.2)

private lemma place_mem {X w : ℕ} (hw : 20 ≤ w) (hlo : 400*w^2 ≤ X) (hhi : X < 441*w^2)
    (z : ℕ × ℕ × ℕ) (hz : z ∈ triples w) : place z ∈ wins X := by
  rcases z with ⟨t,p,m⟩
  simp only [triples, mem_product, band, mem_filter, mem_Ioc] at hz
  obtain ⟨⟨⟨htl,htu⟩,ht⟩,⟨⟨hpl,hpu⟩,hp⟩,⟨⟨hml,hmu⟩,hm⟩⟩ := hz
  have hw' : w ≤ w^2 := Nat.le_self_pow (by decide) _
  have hpm : 160*w^2 ≤ p*m := by
    calc
      _ = (8*w)*(20*w) := by ring
      _ ≤ _ := Nat.mul_le_mul hpl.le hml.le
  have hpm' : p*m ≤ 189*w^2 := by
    calc
      _ ≤ (9*w)*(21*w) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hps : 64*w^2 ≤ p^2 := by
    calc
      _ = (8*w)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hpl.le _
  have hps' : p^2 ≤ 81*w^2 := by
    calc
      _ ≤ (9*w)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have hms : 400*w^2 ≤ m^2 := by
    calc
      _ = (20*w)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hml.le _
  have hms' : m^2 ≤ 441*w^2 := by
    calc
      _ ≤ (21*w)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have hpar : Even (t+p*m) :=
    (ht.odd_of_ne_two (by omega)).add_odd
      ((hp.odd_of_ne_two (by omega)).mul (hm.odd_of_ne_two (by omega)))
  simp only [place, wins, mem_filter, mem_sigma, E, mem_Ico, rect, mem_product,
    P, M, mem_range, Nat.add_sub_cancel]
  exact ⟨⟨⟨⟨by omega, by omega⟩,hpar⟩,
    ⟨by omega,hp,by omega,by omega⟩,⟨by omega,hm,by omega,by omega⟩⟩,ht⟩

private lemma triples_bound {X w : ℕ} (hw : 20 ≤ w) (hlo : 400*w^2 ≤ X)
    (hhi : X < 441*w^2) : ((triples w).card:ℝ) ≤ ∑ n ∈ E X, H n := by
  have he : ((wins X).card:ℝ) = ∑ n ∈ E X, H n := by
    rw [wins, ← sum_boole, sum_sigma]
    rfl
  rw [← he]
  exact Nat.cast_le.mpr (card_le_card_of_injOn place (fun z hz => place_mem hw hlo hhi z hz)
    place_injective.injOn)

private lemma product_bound {N X w : ℕ}
    (hs : ∀ n : ℕ, N ≤ n → |(∑ p ∈ Ioc 0 n, PF.theta p) - n| ≤ (n:ℝ)/2000)
    (hw : N ≤ w) (hlo : 400*w^2 ≤ X) :
    ((w^2:ℕ):ℝ) * ((w:ℝ) * w) ≤ 8 * (log X)^3 * ((triples w).card:ℝ) := by
  have hw' : w ≤ w^2 := Nat.le_self_pow (by decide) _
  have hp := band_bound (X := X) (a := 8*w) (d := w) hs (by omega) (by omega) (by omega)
  have hm := band_bound (X := X) (a := 20*w) (d := w) hs (by omega) (by omega) (by omega)
  have ht := band_bound (X := X) (a := 360*w^2) (d := w^2) hs (by omega) le_rfl (by omega)
  have hx := Real.log_natCast_nonneg X
  refine (mul_le_mul ht (mul_le_mul hp hm (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  simp only [triples, card_product, Nat.cast_mul]
  ring

theorem many : Many := by
  refine ⟨1 / (8 * 441^2), by norm_num, ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp small_error
  filter_upwards [eventually_ge_atTop ((20 * (N+20)) * (20 * (N+20)))] with X hX
  let w := X.sqrt / 20
  have hroot : 20 * (N+20) ≤ X.sqrt := Nat.le_sqrt.mpr hX
  have hw : N + 20 ≤ w := by unfold w; omega
  have hlo : 400*w^2 ≤ X := by
    calc
      _ = (20*w)*(20*w) := by ring
      _ ≤ X := Nat.le_sqrt.mp (by unfold w; omega)
  have hhi : X < 441*w^2 := by
    calc
      _ < (21*w)^2 := Nat.sqrt_lt'.mp (by unfold w at *; omega)
      _ = _ := by ring
  have hx : (X:ℝ) ≤ 441 * (w:ℝ)^2 := by exact_mod_cast hhi.le
  have hl := Real.log_natCast_nonneg X
  calc
    _ ≤ 1 / (8 * 441^2) * (441 * (w:ℝ)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) (by positivity)
    _ = 1/8 * (((w^2:ℕ):ℝ) * ((w:ℝ) * w)) := by push_cast; ring
    _ ≤ 1/8 * (8 * (log X)^3 * ((triples w).card:ℝ)) :=
      mul_le_mul_of_nonneg_left (product_bound hN (by omega) hlo) (by positivity)
    _ = (log X)^3 * ((triples w).card:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (triples_bound (by omega) hlo hhi) (by positivity)

end Rect
end
