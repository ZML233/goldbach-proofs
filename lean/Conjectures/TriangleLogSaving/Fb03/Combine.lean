import Conjectures.TriangleLogSaving.Fb03.Center
import Conjectures.TriangleLogSaving.Fb03.Tiny
import Conjectures.TriangleLogSaving.Fb03.Collision
import Conjectures.TriangleLogSaving.Fb03.Fourth
import Conjectures.TriangleLogSaving.Fb03.Flat
import Conjectures.TriangleLogSaving.Fb03.Positive
import Conjectures.TriangleLogSaving.Fb03.Prepare
import Conjectures.TriangleLogSaving.Fb03.Tails

noncomputable section
namespace Rect
open Finset Filter Real
open scoped Classical

variable {n X U : ℕ}

private theorem small_local (h : U ≤ ⌊log (log n)⌋₊) : Local n (model U n) := by
  intro x _ y _ ha hb
  unfold model
  refine sum_congr rfl fun q hq => ?_
  unfold atom
  split
  · apply prod_congr rfl
    intro p hp
    obtain ⟨hp1,hpd,hq0⟩ := Nat.mem_primeFactors.mp hp
    have hd : p ∣ W n := by
      apply Finset.dvd_lcm (f := id) (b := p)
      exact mem_Icc.mpr ⟨hp1.pos,((Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hpd).trans
        (mem_Icc.mp hq).2).trans (h.trans (le_max_right _ _))⟩
    have he : y.1*y.2 % p = x.1*x.2 % p := Nat.ModEq.of_dvd hd
      (Nat.ModEq.mul (show y.1 ≡ x.1 [MOD W n] from ha)
        (show y.2 ≡ x.2 [MOD W n] from hb))
    unfold loc
    rw [he]
  rfl

private theorem center_drop (g : ℕ × ℕ → ℝ) (h : Local n g) (l : ℝ) (hl : 0 ≤ l) :
    l*K n ≤ 2*normCut n (fun x => l*F n x - g x) := by
  let u := fun x => l*F n x - g x
  have he (x) (hx : x ∈ rect n) : l*(F n x - avg n (F n) x) = u x - avg n u x := by
    let D := (rect n).filter fun y =>
      y.1 % W n = x.1 % W n ∧ y.2 % W n = x.2 % W n
    have hd : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr
      ⟨x, mem_filter.mpr ⟨hx,rfl,rfl⟩⟩)
    have hg : (∑ y ∈ D, g y) = D.card * g x := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy,h1,h2⟩ := mem_filter.mp hy
      exact h x hx y hy h1 h2
    change l*(F n x - (∑ y ∈ D, F n y)/D.card) =
      (l*F n x - g x) - (∑ y ∈ D, (l*F n y - g y))/D.card
    rw [sum_sub_distrib,← mul_sum,hg]
    field_simp
    ring
  obtain ⟨s,hs,t,ht,hr⟩ := norm_realize (n := n) fun x => F n x - avg n (F n) x
  have hi : s ×ˢ t ⊆ rect n := product_subset_product hs ht
  change l*K n ≤ 2*normCut n u
  rw [K,hr,← abs_of_nonneg hl,← abs_mul,mul_sum]
  rw [sum_congr rfl (fun x hx => he x (hi hx)), sum_sub_distrib,two_mul]
  exact (abs_sub _ _).trans (add_le_add (norm_bound u hs ht)
    ((norm_bound (avg n u) hs ht).trans (center_le n u)))

private theorem weight_gap (hX : 1 ≤ X) (hn : n ∈ E X) (x : ℕ × ℕ) (hx : x ∈ rect n) :
    |(log X - log (n-x.1*x.2:ℕ))*F n x| ≤ F n x := by
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  have hn' := mem_Ico.mp (mem_filter.mp hn).1
  have hp := (mem_filter.mp ha).2.2.2
  have hm := (mem_filter.mp hb).2.2.2
  have hv : 5*(x.1*x.2) ≤ 2*n := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ (0:ℕ) by decide)).mp
    calc
      _ = 25*x.1^2*x.2^2 := by ring
      _ ≤ 4*n*n := Nat.mul_le_mul hp hm
      _ = _ := by ring
  let y := n - x.1*x.2
  have hy0 : (0:ℝ) < y := Nat.cast_pos.mpr (by unfold y; omega)
  have hx0 : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have hy : (y:ℝ) ≤ 2 * X := by exact_mod_cast (show y ≤ 2*X by unfold y; omega)
  have hw : (X:ℝ) ≤ 2 * y := by exact_mod_cast (show X ≤ 2*y by unfold y; omega)
  have h1 := log_le_log hy0 hy
  have h2 := log_le_log hx0 hw
  rw [log_mul (by norm_num) hx0.ne'] at h1
  rw [log_mul (by norm_num) hy0.ne'] at h2
  have h : |log X - log y| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith only [log_two_lt_d9,h1,h2])
  unfold F
  split
  · rw [mul_one]; exact h
  simp

private theorem point_bound (hX : 1 ≤ X) (hn : n ∈ E X)
    (hu : U ≤ ⌊log (log n)⌋₊) (hv : U ≤ limitQ X) :
    log X * K n ≤ 2*(normCut n (core X n) + normCut n (tail U X n) + H n) := by
  refine (center_drop _ (small_local hu) _ (log_natCast_nonneg X)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  obtain ⟨s,hs,t,ht,h⟩ := norm_realize (n := n) fun x => log X * F n x - model U n x
  have hi : s ×ˢ t ⊆ rect n := product_subset_product hs ht
  let z := fun x : ℕ × ℕ => (log X - log (n-x.1*x.2:ℕ)) * F n x
  have he (x) : log X * F n x - model U n x = core X n x + tail U X n x + z x := by
    have huq : model U n x + tail U X n x = model (limitQ X) n x := by
      have ho (r : ℕ) : Icc 1 r = Ioc 0 r := by ext i; rw [mem_Icc,mem_Ioc];omega
      unfold model tail
      rw [ho,ho]
      exact sum_Ioc_consecutive _ (Nat.zero_le _) hv
    unfold core z
    rw [← huq]
    ring
  rw [h]
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (norm_bound _ hs ht) (norm_bound _ hs ht))) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun x hx => weight_gap hX hn x (hi hx)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => by unfold F; split <;> norm_num)

private theorem scalar {l h k s t x ε c : ℝ} (hl : 0 < l) (hc : 0 < c) (he : 0 < ε)
    (hx : 0 < x) (hbig : 4/ε ≤ l)
    (hh : c*x^2 ≤ l^3*h) (hk : l*k ≤ 2*(s+t+h))
    (hs : l^2*s ≤ ε*c/16*x^2) (ht : l^2*t ≤ ε*c/16*x^2) :
    k < ε*h := by
  have hmain : 0 < l^3*h := lt_of_lt_of_le (by positivity) hh
  have hp : 0 < h := pos_of_mul_pos_right hmain (by positivity)
  have hb : 4 ≤ l*ε := (div_le_iff₀ he).mp hbig
  have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ l^2*h by positivity)
  have hj := mul_le_mul_of_nonneg_left hk (sq_nonneg l)
  have hu := mul_le_mul_of_nonneg_left hh he.le
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ l^3 by positivity)
  linarith only [hs,ht,hb',hj,hu,mul_pos he hmain]

private theorem truncate (U : ℕ) : ∀ᶠ X : ℕ in atTop,
     U ≤ limitQ X ∧ ∀ n ∈ E X, U ≤ ⌊log (log n)⌋₊ := by
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun n : ℕ => ⌊log (log n)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_log_atTop.comp ht)
  have hv : Tendsto (fun n : ℕ => ⌊(log n)^240⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : 240 ≠ 0)).comp ht)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hw.eventually (eventually_ge_atTop U)).and
    (hv.eventually (eventually_ge_atTop U)))
  filter_upwards [eventually_ge_atTop N] with X hx
  refine ⟨?_,fun n hn => (hN n (hx.trans (mem_Ico.mp (mem_filter.mp hn).1).1)).1⟩
  have he := (hN (2*X) (by omega)).2
  change U ≤ ⌊(log ((2*X:ℕ):ℝ))^240⌋₊ at he
  rw [Nat.cast_mul, Nat.cast_ofNat] at he
  exact he

theorem comparison :
   ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
     c*(X:ℝ)^2 ≤ (log X)^3 * ∑ n ∈ E X, H n ∧
       (∑ n ∈ E X, K n) < ε*(∑ n ∈ E X, H n) := by
  obtain ⟨c,hc,hh⟩ := many
  refine ⟨c,hc,fun ε hε => ?_⟩
  have hd : 0 < ε*c/16 := by positivity
  obtain ⟨U,ht⟩ := small_tail prepare_pool _ hd
  have hu := tiny_core moment collision flat _ hd
  have hL := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hh.and (ht.and (hu.and ((truncate U).and (hL.eventually (eventually_ge_atTop (4/ε)))))))
  refine ⟨max N 1025,le_max_right _ _,?_⟩
  intro X hX
  obtain ⟨hx,h2⟩ := max_le_iff.mp hX
  obtain ⟨h1,h3,h4,⟨h5,h6⟩,hl⟩ := hN X hx
  change 4/ε ≤ log X at hl
  refine ⟨h1,?_⟩
  have hk := sum_le_sum (s := E X) fun n hn =>
    point_bound (by omega : 1 ≤ X) hn (h6 n hn) h5
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib] at hk
  exact scalar ((by positivity : 0 < 4/ε).trans_le hl) hc hε (by positivity) hl h1 hk h4 h3

end Rect
end
