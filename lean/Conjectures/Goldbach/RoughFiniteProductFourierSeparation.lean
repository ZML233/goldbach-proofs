import Mathlib

/- We round logarithms down and interpolate each discrete step by a short
   geometric sum.  All kernels are normalized at the end of the sum. -/
noncomputable section
namespace SepFourier
open Finset
open scoped BigOperators
private def z (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private theorem root {p : ℕ} (hp : 0 < p) : IsPrimitiveRoot (z p) p :=
  Complex.isPrimitiveRoot_exp _ hp.ne'

private theorem norm_z (p : ℕ) : ‖z p‖ = 1 := by
  rw [z, Complex.norm_exp]
  simp [Complex.div_re]

private def ker (p l r : ℕ) : ℂ :=
  (∑ j ∈ range (l+1), ((z p ^ r)⁻¹)^j) / (p:ℂ)

private theorem invert {p s l : ℕ} (hp : 0 < p) (hs : s < p) (hl : l < p) :
    ∑ r ∈ range p, ker p l r * (z p ^ r)^s = if s ≤ l then 1 else 0 := by
  have hn : z p ≠ 0 := Complex.exp_ne_zero _
  have hn' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have orth : ∀ j ∈ range (l+1),
      ∑ r ∈ range p, ((z p ^ r)⁻¹)^j * (z p ^ r)^s =
        if s = j then (p:ℂ) else 0 := by
    intro j hj
    have hjp := lt_of_lt_of_le (mem_range.mp hj) hl
    by_cases e : s = j
    · subst j
      simp [inv_pow,hn]
    rw [if_neg e]
    let u := z p ^ s / z p ^ j
    have hu : u ≠ 1 := fun h => e ((root hp).pow_inj hs hjp
      ((div_eq_one_iff_eq (pow_ne_zero _ hn)).mp h))
    have hup : u ^ p = 1 := by
      dsimp [u]
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm s p, mul_comm j p,
        pow_mul, pow_mul, (root hp).pow_eq_one]
      simp
    have H : ∑ i ∈ range p, u^i = 0 := by
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hu)
      rw [geom_sum_mul,hup,sub_self]
    rw [← H]
    refine sum_congr rfl fun r _ => ?_
    simp only [u,div_pow,inv_pow,← pow_mul,mul_comm s r,mul_comm j r,div_eq_mul_inv]
    ring
  simp only [ker,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  rw [sum_congr rfl orth,sum_ite_eq]
  simp [Nat.lt_succ_iff,hn',ite_div]

private theorem lower {p r : ℕ} (hr : r < p) :
    4 * (min r (p-r) : ℝ) / p ≤ ‖z p ^ r - 1‖ := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Nat.zero_le r).trans_lt hr
  let t := Real.pi * r / p
  have hz : z p ^ r = Complex.exp (Complex.I * ((2*t:ℝ):ℂ)) := by
    rw [z, ← Complex.exp_nat_mul]
    congr 1
    dsimp [t]
    push_cast
    ring
  rw [hz,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,show 2*t/2 = t by ring]
  apply le_trans _ (le_abs_self _)
  have hp' := Real.pi_pos
  have hr' : (r:ℝ) < p := by exact_mod_cast hr
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ Real.pi := by
    dsimp [t]
    rw [div_le_iff₀ hp]
    gcongr
  by_cases h : t ≤ Real.pi/2
  · calc
      _ ≤ 4 * (r:ℝ) / p := by gcongr; exact min_le_left _ _
      _ = 2 * (2/Real.pi * t) := by dsimp [t]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_le_sin ht h) (by norm_num)
  · calc
      _ ≤ 4 * ((p:ℝ)-r) / p := by gcongr; exact min_le_right _ _
      _ = 2 * (2/Real.pi * (Real.pi-t)) := by dsimp [t]; field_simp; ring
      _ ≤ 2 * Real.sin (Real.pi-t) := mul_le_mul_of_nonneg_left
        (Real.mul_le_sin (sub_nonneg.mpr ht') (by linarith)) (by norm_num)
      _ = _ := by rw [Real.sin_pi_sub]

private theorem bound {p l r : ℕ} (hl : l < p) (hr : r < p) :
    ‖ker p l r‖ ≤ 4 / (1 + (min r (p-r) : ℝ)) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Nat.zero_le r).trans_lt hr
  let a := (z p ^ r)⁻¹
  let S := ∑ j ∈ range (l+1), a^j
  have ha : ‖a‖ = 1 := by simp [a,norm_z]
  have hS : ‖S‖ ≤ p := by
    calc
      _ ≤ ∑ j ∈ range (l+1), ‖a ^ j‖ := norm_sum_le _ _
      _ = ((l+1:ℕ):ℝ) := by simp [norm_pow,ha]
      _ ≤ _ := by exact_mod_cast hl
  have hgeo : ‖S‖ * ‖z p ^ r - 1‖ ≤ 2 := by
    have hn : z p ^ r ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have he : ‖a - 1‖ = ‖z p ^ r - 1‖ := by
      rw [← one_mul ‖a - 1‖, ← show ‖z p ^ r‖ = 1 by simp [norm_z],
        ← norm_mul, mul_sub, show z p ^ r * a = 1 by exact mul_inv_cancel₀ hn,
        mul_one,norm_sub_rev]
    rw [← he,← norm_mul]
    change ‖(∑ j ∈ range (l+1),a^j)*(a-1)‖ ≤ _
    rw [geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    simp [norm_pow,ha]
    norm_num
  let w : ℝ := min r (p-r)
  have same : ‖ker p l r‖ = ‖S‖ / p := by rw [ker, norm_div,Complex.norm_natCast]
  have hrp : (r:ℝ) ≤ p := by exact_mod_cast hr.le
  have hpos : 0 ≤ (min r (p-r) : ℝ) := le_min (by positivity) (sub_nonneg.mpr hrp)
  rw [same, div_le_div_iff₀ hp (by positivity)]
  have hmul : ‖S‖ * (4*w/p) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (lower hr) (norm_nonneg S)).trans hgeo
  rw [← mul_div_assoc, div_le_iff₀ hp] at hmul
  change ‖S‖ * (1+w) ≤ _
  nlinarith

private theorem interpolate {p M : ℕ} (hM : 1 ≤ M) (c : ℕ → ℕ)
    (hc : ∀ m, 1 ≤ m → m ≤ M → c m < p)
    (F : ℕ → ℂ) (hF : ‖F M‖ + (∑ m ∈ Ico 1 M, ‖F (m+1) - F m‖) ≤ 1) :
    ∃ a : ℕ → ℂ, (∀ r ∈ range p, ‖a r‖ ≤ 4 / (1 + (min r (p-r) : ℝ))) ∧
      ∀ n s : ℕ, 1 ≤ n → n ≤ M → (∀ m, 1 ≤ m → m ≤ M → (s ≤ c m ↔ n ≤ m)) →
        F n = ∑ r ∈ range p, a r * (z p ^ r)^s := by
  let Δ := fun m : ℕ => F (m+1)-F m
  let a := fun r => F M * ker p (c M) r -
    ∑ m ∈ Ico 1 M, Δ m * ker p (c m) r
  have hcM := hc M hM le_rfl
  refine ⟨a, ?_, ?_⟩
  · intro r hr
    have hr' := mem_range.mp hr
    let B := 4 / (1 + (min r (p-r) : ℝ))
    have hrp : (r:ℝ) ≤ p := by exact_mod_cast hr'.le
    have hpos : 0 ≤ (min r (p-r) : ℝ) := le_min (by positivity) (sub_nonneg.mpr hrp)
    have hB : 0 ≤ B := by unfold B; positivity
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    calc
      _ ≤ ‖F M‖ * B + ∑ m ∈ Ico 1 M, ‖F (m+1)-F m‖ * B := by
        refine add_le_add (mul_le_mul_of_nonneg_left (bound hcM hr') (norm_nonneg _))
          ((norm_sum_le _ _).trans (sum_le_sum ?_))
        intro m hm
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (bound (hc m (mem_Ico.mp hm).1
          (mem_Ico.mp hm).2.le) hr') (norm_nonneg _)
      _ ≤ B := by rw [← sum_mul,← add_mul];exact mul_le_of_le_one_left hB hF
  · intro n s hn hn' hs
    have hsp := ((hs M hM le_rfl).mpr hn').trans_lt hcM
    have he : ∀ m, 1 ≤ m → m ≤ M →
        (∑ r ∈ range p, ker p (c m) r * (z p ^ r)^s) = if n ≤ m then 1 else 0 := by
      intro m hm hm'
      rw [invert (Nat.zero_le _ |>.trans_lt hsp) hsp (hc m hm hm'),if_congr (hs m hm hm') rfl rfl]
    simp only [a,sub_mul,sum_sub_distrib,sum_mul,mul_assoc]
    rw [← mul_sum,he M hM le_rfl,if_pos hn',mul_one,sum_comm]
    have hsub : (∑ m ∈ Ico 1 M, ∑ r ∈ range p,
        (F (m+1)-F m) * (ker p (c m) r * (z p ^ r)^s)) = F M - F n := by
      rw [← sum_Ico_sub F hn']
      have hi : (Ico 1 M).filter (fun m => n ≤ m) = Ico n M := by
        ext; simp; omega
      rw [← hi,sum_filter]
      refine sum_congr rfl fun m hm => ?_
      rw [← mul_sum,he m (mem_Ico.mp hm).1 (mem_Ico.mp hm).2.le]
      split <;> simp
    unfold Δ
    rw [hsub, sub_sub_cancel]

private theorem locate {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) (hk4 : k ≤ 4)
    (v : Fin k → ℕ) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ N) :
    let c := fun v : ℕ => ⌊(N:ℝ)^6 * Real.log v⌋₊
    ∀ m : ℕ, 1 ≤ m → m ≤ N^k → ((∑ i, c (v i)) ≤ c m ↔ (∏ i, v i) ≤ m) := by
  intro c m hm _
  let n := ∏ i, v i
  let s := ∑ i, c (v i)
  have hn : 1 ≤ n := one_le_prod fun i _ => (hv i).1
  have hn' : n ≤ N^k := by
    simpa [n] using prod_le_pow_card univ v N (fun i _ => (hv i).2)
  have hpos : ∀ i, 0 < (v i:ℝ) := by
    intro i
    exact_mod_cast (hv i).1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlog : (N:ℝ)^6 * Real.log n =
      ∑ i, (N:ℝ)^6 * Real.log (v i) := by
    dsimp [n]
    rw [Nat.cast_prod,Real.log_prod (fun i _ => (hpos i).ne'),mul_sum]
  have hs : (s:ℝ) ≤ (N:ℝ)^6 * Real.log n := by
    rw [hlog]
    dsimp [s,c]
    rw [Nat.cast_sum]
    exact sum_le_sum fun i _ => Nat.floor_le
      (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
  have hs' : (N:ℝ)^6 * Real.log n < (s:ℝ) + k := by
    haveI : NeZero k := ⟨by omega⟩
    calc
      _ = _ := hlog
      _ < ∑ i, ((c (v i):ℝ) + 1) :=
        sum_lt_sum_of_nonempty univ_nonempty fun i _ => Nat.lt_floor_add_one _
      _ = _ := by simp [s,sum_add_distrib]
  constructor
  · intro h
    change s ≤ c m at h
    change n ≤ m
    by_contra! hmn
    have hmn' : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn
    have u := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
    rw [Real.log_div hm0.ne' hn0.ne', div_sub_one hn0.ne', le_div_iff₀ hn0] at u
    have gap : 1 ≤ (Real.log n - Real.log m)*(n:ℝ) := by linarith
    have hnk : (n:ℝ) * k ≤ (N:ℝ)^6 := by
      norm_cast
      calc
        n*k ≤ N^4 * N^2 := Nat.mul_le_mul
          (hn'.trans (Nat.pow_le_pow_right (by omega) hk4))
          (hk4.trans (by nlinarith))
        _ = _ := by ring
    have dc : 0 ≤ Real.log n - Real.log m :=
      sub_nonneg.mpr (Real.log_le_log hm0 (by linarith))
    have step : (k:ℝ) ≤ (N:ℝ)^6 * (Real.log n - Real.log m) := by
      calc
        _ ≤ (n:ℝ) * k * (Real.log n - Real.log m) := by
          nlinarith [mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg (α := ℝ) k)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hnk dc
    have cmp : (s:ℝ) ≤ (N:ℝ)^6 * Real.log m := (Nat.cast_le.mpr h).trans
      (Nat.floor_le (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)))
    linarith
  · intro h
    exact Nat.le_floor (hs.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hn0 (by exact_mod_cast h)) (by positivity)))

end SepFourier
end
open SepFourier Finset

theorem Conjectures.Goldbach.RoughFiniteProductFourierSeparation : (by
  classical
  exact
    let period := fun N : ℕ => ⌈6 * (N : ℝ) ^ 6 * Real.log N⌉₊ + 1
    let index := fun N v : ℕ => ⌊(N : ℝ) ^ 6 * Real.log v⌋₊
    let phase := fun N r v : ℕ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) *
        (index N v : ℂ) / (period N : ℂ))
    ∀ (N k : ℕ), 2 ≤ N → 1 ≤ k → k ≤ 4 →
      ∀ F : ℕ → ℂ,
        (∀ n ∈ Finset.Icc 1 (N ^ k),
          ‖F n‖ + (∑ m ∈ Finset.Ico 1 (N ^ k), ‖F (m + 1) - F m‖) ≤ 1) →
        ∃ a : ℕ → ℂ,
          (∀ r ∈ Finset.range (period N),
            ‖a r‖ ≤ 4 / (1 + (min r (period N - r) : ℝ))) ∧
          ∀ v : Fin k → ℕ, (∀ i, 1 ≤ v i ∧ v i ≤ N) →
            F (∏ i, v i) =
              ∑ r ∈ Finset.range (period N), a r * ∏ i, phase N r (v i)) := by
  intro period index phase N k hN hk hk4 F hF
  have hM : 1 ≤ N^k := Nat.one_le_pow _ _ (by omega)
  have hc : ∀ m, 1 ≤ m → m ≤ N^k → index N m < period N := by
    intro m hm hm'
    apply Nat.lt_succ_of_le
    have hn : (m:ℝ) ≤ (N:ℝ)^k := by exact_mod_cast hm'
    have ht := Real.log_le_log (show 0 < (m:ℝ) by exact_mod_cast hm) hn
    rw [Real.log_pow] at ht
    have ht' : Real.log m ≤ 6 * Real.log N :=
      ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 6 by omega))
        (Real.log_natCast_nonneg _))
    apply (Nat.cast_le (α := ℝ)).mp
    refine (Nat.floor_le (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))).trans ?_
    apply le_trans _ (Nat.le_ceil _)
    linarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ (N:ℝ)^6 by positivity)]
  obtain ⟨a,ha,h⟩ := interpolate hM _ hc F (hF _ (mem_Icc.mpr ⟨hM,le_rfl⟩))
  refine ⟨a,ha,?_⟩
  intro v hv
  have hp : (∏ i, v i) ≤ N^k := by
    simpa using prod_le_pow_card univ v N (fun i _ => (hv i).2)
  refine (h _ _ (one_le_prod fun i _ => (hv i).1) hp (locate hN hk hk4 v hv)).trans ?_
  refine sum_congr rfl fun r _ => ?_
  congr 1
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  unfold z phase
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  congr 1
  ring
