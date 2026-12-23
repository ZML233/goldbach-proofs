import Mathlib
import Conjectures.CenterManuscripts.SmithInfiniteFamilies.Port1
-- ===== JointJump =====

namespace Smith

private theorem jump_part {k c n : ℕ} (hc : 0 < c) (hb : c < 10^k)
    (hn : (c*n+1) % 10^(k+1) = 10^k) :
    S (c*(n+1)) + S (10^k-1) = S (c*n) + S 1 + S (c-1) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, c*n+1 = a*10^(k+1)+10^k := by
    refine ⟨(c*n+1) / 10^(k+1), ?_⟩
    have h := Nat.mod_add_div (c*n+1) (10^(k+1))
    rw [hn, Nat.add_comm, Nat.mul_comm (10^(k+1))] at h
    exact h.symm
  have he : c*n = a*10^(k+1) + (10^k-1) := by omega
  have hf : c*(n+1) = a*10^(k+1) + (1*10^k+(c-1)) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hu : 10^k - 1 < 10^(k+1) := by rw [pow_succ]; omega
  have hv : 1*10^k+(c-1) < 10^(k+1) := by rw [pow_succ]; omega
  have hw : c-1 < 10^k := by omega
  rw [hf, he, S_append hv, S_append hu, S_append hw]
  omega

theorem jump {k c n m : ℕ} (hc : 0 < c) (hb : c < 10^k)
    (hn : (c*n+1) % 10^(k+1) = 10^k)
    (hm : (c*m+1) % 10^(k+2) = 10^(k+1)) :
    S (c*(n+1)) + S (c*m) = S (c*n) + S (c*(m+1)) + 9 := by
  have h := jump_part hc hb hn
  have h' := jump_part (k := k+1) hc (by rw [pow_succ]; omega) hm
  have he : 10^(k+1) - 1 = 9*10^k + (10^k - 1) := by rw [pow_succ]; omega
  have hs : S 9 = 9 := by decide
  rw [he, S_append (by omega : 10^k-1 < 10^k), hs] at h'
  omega

end Smith

-- ===== JointNonlinear =====
namespace Smith

private theorem witness {c : ℕ} (hu : c.Coprime 10) (k : ℕ) :
    ∃ n : ℕ, (c*n+1) % 10^(k+1) = 10^k := by
  have h := (hu.pow_right (k+1))
  let z := ZMod.unitOfCoprime c h
  let x : ZMod (10^(k+1)) := ↑(z⁻¹) * (10^k-1)
  refine ⟨x.val, ?_⟩
  have he : ((c*x.val+1 : ℕ) : ZMod (10^(k+1))) = ((10^k : ℕ) : ZMod (10^(k+1))) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    change (z : ZMod (10^(k+1))) * (↑(z⁻¹) * (10^k-1)) + 1 = 10^k
    rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show 10^k < 10^(k+1) by
    exact Nat.pow_lt_pow_right (by decide) (by omega))] at hh
  exact hh

theorem joint_nonlin
    (D : ℕ) (hD : D = 1 ∨ D = 27) (t : Fin 14 → ℕ) (ht : ∀ i, (t i).Prime)
    (hlt : ∀ i, 5 < t i) (hi : Function.Injective t) (a : Fin 14 → ZMod 14)
    (ha : a ≠ 0) :
    ∃ b : ℕ, 1 < b ∧ ZMod.stdAddChar (∑ i, a i * (S (D*t i^2*b) : ZMod 14)) ≠
    (ZMod.stdAddChar (∑ i, a i * (S (D*t i^2) : ZMod 14)))^b := by
  classical
  let c := fun i => D*t i^2
  have hD0 : 0 < D := by omega
  have hc (i) : 0 < c i := Nat.mul_pos hD0 (pow_pos (ht i).pos _)
  obtain ⟨i, he⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have hu : (c i).Coprime 10 := by
    have ht10 : (t i).Coprime 10 := by
      rw [(ht i).coprime_iff_not_dvd]
      intro h
      rcases (ht i).dvd_mul.mp (show t i ∣ 2*5 from h) with h|h
      · have := Nat.le_of_dvd (by decide : 0 < 2) h; have := hlt i; omega
      · have := Nat.le_of_dvd (by decide : 0 < 5) h; have := hlt i; omega
    have hd : D.Coprime 10 := by rcases hD with rfl|rfl <;> decide
    exact hd.mul_left (ht10.pow_left 2)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c i * ∑ j, c j) (by decide : (1 : ℕ) < 10)
  have hb (j) : c i * c j < 10^k := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) hk
  obtain ⟨n, hn⟩ := witness hu k
  obtain ⟨m, hm⟩ := witness hu (k+1)
  let T := fun b : ℕ => ∑ j, a j * (S (c j * b) : ZMod 14)
  by_contra! h
  have hlin (b : ℕ) : T b = b • T 1 := by
    by_cases h1 : 1 < b
    · apply ZMod.injective_stdAddChar
      rw [AddChar.map_nsmul_eq_pow]
      simpa [T,c] using h b h1
    interval_cases b <;> simp [T]
  have eq : T (n+1) + T m - (T n + T (m+1)) = 0 := by
    rw [hlin (n+1), hlin m, hlin n, hlin (m+1), add_smul, add_smul, one_smul]; abel
  unfold T at eq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i] at eq
  · have ej := jump (hc i) (lt_of_le_of_lt (Nat.le_mul_of_pos_right (c i) (hc i)) (hb i)) hn hm
    have ej' := congrArg (Nat.cast : ℕ → ZMod 14) ej
    push_cast at ej'
    rw [← mul_add, ← mul_add, ej', mul_add, add_sub_cancel_left] at eq
    have hz := congrArg (fun x : ZMod 14 => x * 11) eq
    simp only [mul_assoc, zero_mul] at hz
    rw [show (9 : ZMod 14)*11 = 1 by decide, mul_one] at hz
    exact he hz
  · intro j _ hj
    have hnd : ¬ c i ∣ c j := by
      intro hh
      have hpow := Nat.dvd_of_mul_dvd_mul_left hD0 hh
      have hp := (ht i).dvd_of_dvd_pow (dvd_trans (dvd_pow_self (t i) (by decide : 2 ≠ 0)) hpow)
      exact hj (hi ((Nat.prime_dvd_prime_iff_eq (ht i) (ht j)).mp hp).symm)
    have hdv {x r : ℕ} (hr : (x : ℕ) % 10^(r+1) = 10^r) : 10^r ∣ x := by
      rw [← Nat.mod_add_div x (10^(r+1)), hr]
      exact dvd_add dvd_rfl (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    have ej := stable (hc i) (hc j) hnd (hb j) hu (hdv hn)
      (dvd_trans (pow_dvd_pow _ (by omega : k ≤ k+1)) (hdv hm))
    have ej' := congrArg (Nat.cast : ℕ → ZMod 14) ej
    push_cast at ej'
    rw [← mul_add, ← mul_add, ej', sub_self]
  · simp

end Smith


-- ===== JointStrict =====

namespace Smith

private theorem unit_sum_eq (x : ℂ) (hx : ‖x‖ = 1) (h : 2 ≤ ‖1+x‖) : x = 1 := by
  have hp := parallelogram_law_with_norm ℝ (1 : ℂ) x
  rw [norm_one, hx] at hp
  have hz : ‖(1:ℂ)-x‖ = 0 := by
    nlinarith [norm_nonneg ((1:ℂ)-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem joint_strict (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (b : ℕ) (hb : v ≠ u^b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖1 + u*z + v*z^b‖ ≤ 3-δ := by
  have hn : (Metric.sphere (0:ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn hn
    (f := fun w : ℂ => ‖1 + u*w + v*w^b‖) (by fun_prop)
  have he : ‖z‖ = 1 := by simpa using hz
  have h1 : ‖u*z‖ = 1 := by rw [norm_mul, hu, he, one_mul]
  have h2 : ‖v*z^b‖ = 1 := by rw [norm_mul, hv, norm_pow, he, one_pow, one_mul]
  have hs : ‖1 + u*z + v*z^b‖ < 3 := by
    by_contra! h
    have hu' := unit_sum_eq (u*z) h1 (by linarith [norm_add_le (1 + u*z) (v*z^b)])
    have hv' := unit_sum_eq (v*z^b) h2 (by
      rw [add_right_comm] at h
      linarith [norm_add_le (1 + v*z^b) (u*z)])
    apply hb
    have hnz : z ≠ 0 := by intro h0; simp [h0] at he
    apply mul_right_cancel₀ (pow_ne_zero b hnz)
    rw [hv', ← mul_pow, hu', one_pow]
  refine ⟨min (1/2) (3 - ‖1 + u*z + v*z^b‖), lt_min (by norm_num) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro w hw
  have hw' : w ∈ Metric.sphere (0:ℂ) 1 := by simpa using hw
  exact le_trans (hm hw') (by linarith [min_le_right (1/2:ℝ) (3 - ‖1 + u*z + v*z^b‖)])

end Smith

-- ===== JointBias =====

open Finset Filter
namespace Smith
open Decay

theorem joint_bias (D : ℕ) (hD : D = 1 ∨ D = 27) (t : Fin 14 → ℕ)
    (ht : ∀ i, (t i).Prime) (hlt : ∀ i, 5 < t i) (hi : Function.Injective t)
    (a : Fin 14 → ZMod 14) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(((10^k:ℕ):ℂ)⁻¹ * ∑ x ∈ Finset.range (10^k),
        ZMod.stdAddChar (∑ i, a i * (S (D*t i^2*x) : ZMod 14)) * z^x)‖ < ε := by
  let c := fun i => D * t i^2
  have hc : ∀ i, 0 < c i := by
    intro i
    have hi' := hlt i
    have : 0 < D := by omega
    unfold c
    positivity
  obtain ⟨b,hb,hu⟩ := joint_nonlin D hD t ht hlt hi a ha
  obtain ⟨δ,hd,hd',gap⟩ := joint_strict (ph a c) (ph a (fun i => c i*b))
    (ph_norm _ _) (ph_norm _ _) b hu
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (univ.sup c) (show (1:ℕ) < 10 by decide)
  have hc' (i : I) : c i < 10^r := lt_of_le_of_lt (le_sup (f := c) (mem_univ i)) hr
  let w := fun i => c i*(b*10^r)+c i
  obtain ⟨L,hl⟩ := pow_unbounded_of_one_lt (univ.sup w + b*10^r + 1) (show (1:ℕ) < 10 by decide)
  have hl' (i : I) : w i < 10^L := by
    have : w i ≤ univ.sup w := le_sup (f := w) (mem_univ i)
    omega
  have hL : 0 < L := by
    by_contra! h
    have : L = 0 := by omega
    rw [this, pow_zero] at hl
    omega
  have hpow : (1:ℝ) ≤ 10^L := one_le_pow₀ (by norm_num)
  have hp : 0 < 1-δ/(10:ℝ)^L := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hp' : 1-δ/(10:ℝ)^L < 1 := sub_lt_self _ (by positivity)
  filter_upwards [joint_iter (B a c) (base a c) L hL _ hp hp'
    (Decay.step a c r L b hb hc' hl' (by omega) δ hd hd' gap) hε] with k hk
  obtain ⟨M,_,hm,h⟩ := hk
  intro z hz
  have H := h (fun _ => 0) hc z hz
  rw [norm_mul, norm_inv]
  simp only [T, ph, c, Nat.add_zero] at H
  push_cast
  simp only [norm_pow, Complex.norm_ofNat]
  apply lt_of_le_of_lt _ hm
  exact (inv_mul_le_iff₀ (by positivity)).mpr H
end Smith


-- ===== JointShift =====

namespace Smith
open Finset

private theorem norm_sum_range (N : ℕ) (f : ℕ → ℂ) (C : ℝ)
    (hf : ∀ m < N, ‖f m‖ ≤ C) : ‖∑ m ∈ range N, f m‖ ≤ (N:ℝ)*C := by
  calc
    _ ≤ ∑ m ∈ range N, ‖f m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ range N, C := sum_le_sum (fun m hm => hf m (mem_range.mp hm))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem joint_norm (N : ℕ) (f : ℕ → ℂ) (C : ℝ) (h : 0<N) (hf : ∀ m < N, ‖f m‖ ≤ C) :
    ‖((N:ℂ)⁻¹ * ∑ m ∈ Finset.range N, f m)‖ ≤ C := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (norm_sum_range N f C hf)
    (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
    (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr h.ne') C)

private theorem one_shift (N k : ℕ) (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖(∑ m ∈ range N, f m) - ∑ m ∈ range N, f (m+k)‖ ≤ 2*(k:ℝ) := by
  have eq : (∑ m ∈ range N, f m) + (∑ i ∈ range k, f (N+i)) =
      (∑ i ∈ range k, f i) + (∑ m ∈ range N, f (m+k)) := by
    simp_rw [Nat.add_comm _ k]
    rw [← sum_range_add, ← sum_range_add, Nat.add_comm N k]
  have diff : (∑ m ∈ range N, f m) - (∑ m ∈ range N, f (m+k)) =
      (∑ i ∈ range k, f i) - (∑ i ∈ range k, f (N+i)) := by
    linear_combination eq
  rw [diff]
  refine (norm_sub_le ..).trans ?_
  have left := norm_sum_range k f 1 (fun i _ => hf i)
  have right := norm_sum_range k (fun i => f (N+i)) 1 (fun i _ => hf (N+i))
  linarith

theorem joint_shift (N J B : ℕ) (hn : 0<N) (hj : 0<J)
    (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖((N:ℂ)⁻¹ * ∑ m ∈ Finset.range N, f m) -
      ((N:ℂ)⁻¹ * ∑ m ∈ Finset.range N, (J:ℂ)⁻¹ * ∑ j ∈ Finset.range J, f (m+B*j))‖
      ≤ 2*(B:ℝ)*J/N := by
  have hj' : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  let d := fun j => (∑ m ∈ range N, f m) - (∑ m ∈ range N, f (m+B*j))
  have h : ‖((J:ℂ)⁻¹ * ∑ j ∈ range J, d j)‖ ≤ 2*(B:ℝ)*J := by
    apply joint_norm J d _ hj
    intro j hjj
    refine (one_shift N (B*j) f hf).trans ?_
    rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjj.le) (by positivity)
  have eq : (J:ℂ)⁻¹ * (∑ j ∈ range J, d j) = (∑ m ∈ range N, f m) -
      (∑ m ∈ range N, (J:ℂ)⁻¹ * ∑ j ∈ range J, f (m+B*j)) := by
    unfold d
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hj', sum_comm, ← mul_sum]
  rw [← mul_sub, ← eq, norm_mul, norm_inv, Complex.norm_natCast,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Smith


-- ===== LinColl =====

open Finset
namespace Smith

private lemma cyc (n t : ℕ) (f : ℕ → ℝ) (h : ∀ i, f (i+n) = f i) :
    (∑ i ∈ range n, f (i+t)) = ∑ i ∈ range n, f i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hh := sum_range_succ (fun i => f (i+t)) n
    rw [sum_range_succ'] at hh
    simp only [show ∀ i : ℕ, i + 1 + t = i + (t+1) by intros; omega,
      zero_add, Nat.add_comm n t, h t, ih] at hh
    exact add_right_cancel hh

private lemma small_count {N U D R z : ℕ} (hU : 0 < U) (hd : U ∣ N)
    (hD : 0 < D) (hz : z < D) :
    (∑ m ∈ range N, if (z + D*m) % U < R then (1 : ℝ) else 0) ≤
      (N : ℝ) * ((R:ℝ)+D) / U := by
  obtain ⟨a,rfl⟩ := hd
  let s := (range (U*a)).filter fun m => (z+D*m) % U < R
  let g := fun m : ℕ => ((z+D*m)/U, ((z+D*m) % U)/D)
  have hb : s.card ≤ ((range (D*a)) ×ˢ (range (R/D+1))).card := by
    apply card_le_card_of_injOn g
    · intro m hm
      obtain ⟨hm,hr⟩ := mem_filter.mp hm
      simp only [Finset.mem_coe, mem_product, mem_range, g]
      constructor
      · rw [Nat.div_lt_iff_lt_mul hU]
        calc
          _ < D*(m+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          _ ≤ D*(U*a) := Nat.mul_le_mul_left _ (mem_range.mp hm)
          _ = _ := by ring
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right hr.le)
    · intro m _ n _ h
      obtain ⟨hq,hr⟩ := Prod.mk.inj h
      have hh : ∀ x y : ℕ, (z+D*x)/U = (z+D*y)/U →
          ((z+D*x) % U)/D = ((z+D*y) % U)/D → x ≤ y := by
        intro x y h1 h2
        by_contra! hxy
        have hy : D*y + D ≤ D*x := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left D hxy
        have h3 := Nat.mod_add_div (z+D*x) U
        rw [h1] at h3
        have h4 := Nat.mod_add_div (z+D*y) U
        have h5 := Nat.mod_add_div ((z+D*x) % U) D
        rw [h2] at h5
        have h6 := Nat.mod_add_div ((z+D*y) % U) D
        have h7 := Nat.mod_lt ((z+D*x) % U) hD
        omega
      exact le_antisymm (hh m n hq hr) (hh n m hq.symm hr.symm)
  rw [card_product, card_range, card_range] at hb
  have hb' : s.card ≤ a*(R+D) := by
    refine hb.trans ?_
    have := Nat.mul_div_le R D
    calc
      _ = a * (D*(R/D)+D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  rw [← sum_filter]
  change (∑ _ ∈ s, (1:ℝ)) ≤ _
  rw [sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ (by positivity : (0:ℝ)<U)]
  push_cast
  calc
    _ ≤ (a:ℝ)*(R+D)*U := by exact_mod_cast Nat.mul_le_mul_right U hb'
    _ = _ := by ring

private lemma strip {U N D R r : ℕ} (hU : 0 < U) (hd : U ∣ N)
    (hD : 0 < D) (hR : 0 < R) (_hr : r < U) :
    (∑ m ∈ range N, if r/R = (r + D*m) % U/R then (1 : ℝ) else 0) ≤
      (N : ℝ) * ((R:ℝ)+D) / U := by
  let f := fun m : ℕ => if (r % R % D + D*m) % U < R then (1:ℝ) else 0
  have hf : ∀ m, f (m+N) = f m := by
    intro m
    dsimp [f]
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right hd D), add_zero, Nat.mod_mod]
  apply le_trans _ (small_count (R:=R) hU hd hD (Nat.mod_lt (r % R) hD))
  change _ ≤ ∑ m ∈ range N, f m
  rw [← cyc N (r % R/D) f hf]
  refine sum_le_sum fun m _ => ?_
  dsimp [f]
  have he : r % R % D + D*(m+r % R/D) = r % R+D*m := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div (r % R) D
    omega
  rw [he]
  split_ifs with hh hhh
  · exact le_rfl
  · exfalso
    have hg : r % R + D*m = (r+D*m) % U % R + U*((r+D*m)/U) := by
      have ha := Nat.mod_add_div r R
      rw [hh] at ha
      have hb := Nat.mod_add_div ((r+D*m) % U) R
      have hc := Nat.mod_add_div (r+D*m) U
      omega
    have hu := Nat.mod_lt (r+D*m) hU
    have hx := Nat.mod_le ((r+D*m) % U) R
    rw [hg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx.trans_lt hu)] at hhh
    exact hhh (Nat.mod_lt _ hR)
  all_goals norm_num

theorem lin_coll {j k J K R U N C : ℕ} (hjk : j < k) (hk : k < J) (hu : K * R = U)
    (hd : U ∣ N) (hU : 0 < U) (hn : 0 < N) (hc : 0 < C) :
    (∑ m ∈ range N, ∑ r ∈ range U, if (r+j*C*m) % U/R=(r+k*C*m) % U/R then (1 : ℝ) else 0)
    ≤ (N:ℝ) * U * (1/(K:ℝ)+(C:ℝ)*J/U) := by
  let D := (k-j)*C
  have hD : 0 < D := Nat.mul_pos (by omega) hc
  have hR : 0 < R := Nat.pos_of_ne_zero (by intro h; simp [h] at hu; omega)
  have hK : 0 < K := Nat.pos_of_ne_zero (by intro h; simp [h] at hu; omega)
  have hl : D ≤ C*J := by rw [Nat.mul_comm C]; exact Nat.mul_le_mul_right C (by omega)
  calc
    _ = ∑ m ∈ range N, ∑ r ∈ range U, if r/R = (r+D*m) % U/R then (1:ℝ) else 0 := by
      refine sum_congr rfl fun m _ => ?_
      let f := fun r : ℕ => if r % U/R=(r+D*m) % U/R then (1:ℝ) else 0
      have hf : ∀ r, f (r+U) = f r := by
        intro r
        dsimp [f]
        rw [Nat.add_mod_right, Nat.add_right_comm r U, Nat.add_mod_right]
      refine Eq.trans ?_ ((cyc U (j*C*m) f hf).trans ?_)
      · refine sum_congr rfl fun r _ => ?_
        have he : r+j*C*m+D*m=r+k*C*m := by
          dsimp [D]
          rw [Nat.add_assoc, ← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_of_le hjk.le]
        simp only [f, he]
      · exact sum_congr rfl fun r hr => by simp only [f, Nat.mod_eq_of_lt (mem_range.mp hr)]
    _ ≤ ∑ _ ∈ range U, (N : ℝ) * ((R:ℝ)+D) / U := by
      rw [sum_comm]
      exact sum_le_sum fun r hr => strip hU hd hD hR (mem_range.mp hr)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have h1 : (D : ℝ) ≤ C*(J:ℝ) := by exact_mod_cast hl
      have h2 : (K:ℝ)*R=U := by exact_mod_cast hu
      have h3 : 1/(K:ℝ)=(R:ℝ)/U := by field_simp; nlinarith
      rw [h3, ← add_div]
      calc
        _ ≤ (U:ℝ) * ((N:ℝ)*((R:ℝ)+C*J)/U) := by gcongr
        _ = _ := by ring

end Smith

-- ===== LinHist =====
open Finset
namespace Smith
private theorem rot {A : Type} [AddCommMonoid A] (g : ℕ → A) (K x : ℕ) (hk : 0 < K) :
    ∑ i ∈ range K, g ((x+i) % K) = ∑ i ∈ range K, g i := by
  apply sum_nbij' (fun i => (x+i) % K) (fun i => (K-x % K+i) % K)
  · intro i hi; exact mem_range.mpr (Nat.mod_lt _ hk)
  · intro i hi; exact mem_range.mpr (Nat.mod_lt _ hk)
  · intro i hi
    have h := Nat.mod_lt x hk
    change (K-x % K+(x+i) % K) % K=i
    rw [Nat.add_mod_mod, ← Nat.add_assoc ]

    have he : K-x % K+x+i = K*(x/K+1)+i := by
      have ht := Nat.mod_add_div x K
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [he, Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hi)]
  · intro i hi
    have h := Nat.mod_lt x hk
    change (x+(K-x % K+i) % K) % K=i
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod x K, ← Nat.add_assoc,
      Nat.add_sub_of_le h.le, Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hi)]
  · intros; rfl

private theorem cell (B R x y : ℕ) (hb : 0 < B) (hr : 0 < R)
    (h : (x/R+y/R) % B ≠ B-1) :
    (x+y)/ (B*R) = (x/R+y/R)/B := by
  rw [mul_comm B R, ← Nat.div_div_eq_div_mul]
  have hx := Nat.mod_add_div x R
  have hy := Nat.mod_add_div y R
  have hx' := Nat.mod_lt x hr
  have hy' := Nat.mod_lt y hr
  have hh : (x+y)/R = x/R + y/R ∨ (x+y)/R = x/R + y/R + 1 := by
    have lo : x/R+y/R ≤ (x+y)/R := (Nat.le_div_iff_mul_le hr).mpr (by nlinarith [Nat.zero_le (x % R), Nat.zero_le (y % R)])
    have hi : (x+y)/R < x/R+y/R+2 := (Nat.div_lt_iff_lt_mul hr).mpr (by nlinarith)
    omega
  rcases hh with hh|hh
  · rw [hh]
  rw [hh]
  have h' := Nat.mod_lt (x/R+y/R) hb
  have he := Nat.mod_add_div (x/R+y/R) B
  apply Nat.div_eq_of_lt_le <;> nlinarith [show (x/R+y/R) % B+1 < B by omega, Nat.zero_le ((x/R+y/R) % B)]

private theorem chunk {A : Type} [AddCommMonoid A] (g : ℕ → A) (K L B x : ℕ)
    (hk : K=L*B) (hK : 0<K) (hb : 0<B) :
    ∑ i ∈ range K, g ((x+i) % K) = ∑ a ∈ range L, ∑ b ∈ range B, g (a*B+b) := by
  rw [rot g K x hK, hk]
  clear hk hK
  induction L with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

private theorem hist_bound (J K : ℕ) (hJ : 0<J) (hK : 0<K) (q : ℕ → ℕ) (hq : ∀ j<J, q j<K)
    (F G : ℕ → ℂ) (E : ℕ → ℝ) (hG : ∀ i, ‖G i‖ ≤ 1) (hE : ∀ i, |E i| ≤ 2)
    (h : ∀ j<J, ‖F j-G (q j)‖ ≤ E (q j)) :
    ‖(J:ℂ)⁻¹ * (∑ j ∈ range J, F j) - (K:ℂ)⁻¹ * (∑ k ∈ range K, G k)‖ ≤
    (∑ k ∈ range K, E k)/(K:ℝ)+4*∑ k ∈ range K, |((∑ j ∈ range J, if q j=k then (1:ℝ) else 0)/J)-1/(K:ℝ)| := by
  let p (k : ℕ) : ℝ := (∑ j ∈ range J, if q j=k then (1:ℝ) else 0)/J
  have real_sum : ∑ k ∈ range K, p k * E k = (∑ j ∈ range J, E (q j))/(J:ℝ) := by
    simp only [p, div_mul_eq_mul_div, sum_mul, ← sum_div]
    rw [sum_comm]
    simp [ite_mul, hq, mem_range]
    apply congrArg (· / (J:ℝ))
    exact sum_congr rfl fun j hj => by simp [hq j (mem_range.mp hj)]
  have complex_sum : ∑ k ∈ range K, (p k : ℂ) * G k = (J:ℂ)⁻¹ * ∑ j ∈ range J, G (q j) := by
    simp only [p, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, div_mul_eq_mul_div,
      sum_mul, ← sum_div, ← div_eq_inv_mul]
    rw [sum_comm]
    apply congrArg (· / (J:ℂ))
    exact sum_congr rfl fun j hj => by simp [apply_ite Complex.ofReal, ite_mul, hq j (mem_range.mp hj)]
  let d k := |p k - 1/(K:ℝ)|
  have h1 : ‖(J:ℂ)⁻¹ * (∑ j ∈ range J, F j) - (J:ℂ)⁻¹ * (∑ j ∈ range J, G (q j))‖ ≤
      ∑ k ∈ range K, p k * E k := by
    rw [real_sum, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun j hj => h j (mem_range.mp hj))) (by positivity)
  have h2 : ‖(J:ℂ)⁻¹ * (∑ j ∈ range J, G (q j)) - (K:ℂ)⁻¹ * (∑ k ∈ range K, G k)‖ ≤
      ∑ k ∈ range K, d k := by
    rw [← complex_sum, mul_sum, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k _
    rw [← sub_mul, norm_mul]
    have he : ‖(p k:ℂ)-(K:ℂ)⁻¹‖ = d k := by
      simpa [d] using Complex.norm_real (p k - 1/(K:ℝ))
    rw [he]
    exact mul_le_of_le_one_right (abs_nonneg _) (hG k)
  have h3 : ∑ k ∈ range K, p k * E k ≤ (∑ k ∈ range K, E k)/(K:ℝ) + 3 * ∑ k ∈ range K, d k := by
    rw [sum_div, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have hh := le_abs_self ((p k - 1/(K:ℝ))*E k)
    rw [abs_mul] at hh
    have hn := abs_nonneg (p k - 1/(K:ℝ))
    dsimp [d]
    have eq : 1/(K:ℝ)*E k = E k/K := by ring
    rw [sub_mul,eq] at hh
    linarith [mul_le_mul_of_nonneg_left (hE k) hn]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((J:ℂ)⁻¹ * (∑ j ∈ range J, G (q j))) _).trans
  change _ ≤ _ + 4*∑ k ∈ range K, d k
  linarith
theorem lin_hist (J K L B U V R x : ℕ) (hK : K = L*B) (hU : U = K*R) (hV : V = B*R)
    (hJ : 0<J) (hL : 0<L) (hB : 0<B) (hR : 0<R) (y : ℕ → ℕ) (hy : ∀ j < J, y j < U)
    (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖(J:ℂ)⁻¹ * (∑ j ∈ range J, f (((x + y j) % U)/V)) - (L:ℂ)⁻¹ * (∑ i ∈ range L, f i)‖ ≤
    4/(B:ℝ)+4*∑ k ∈ range K, |((∑ j ∈ range J, if y j/R=k then (1:ℝ) else 0)/J)-1/(K:ℝ)| := by
  let q j := y j / R
  let G i := f (((x/R+i) % K)/B)
  let E (i : ℕ) : ℝ := if ((x/R+i) % K) % B = B-1 then 2 else 0
  let F j := f (((x+y j) % U)/V)
  have hk : 0<K := hK.symm ▸ Nat.mul_pos hL hB
  have hq : ∀ j<J, q j<K := fun j hj => (Nat.div_lt_iff_lt_mul hR).mpr (hU ▸ hy j hj)
  have hm (a : ℕ) : (a % K) % B = a % B := Nat.mod_mod_of_dvd a (hK.symm ▸ dvd_mul_left B L)
  have h : ∀ j<J, ‖F j-G (q j)‖ ≤ E (q j) := by
    intro j hj
    unfold E
    split_ifs with h
    · exact (norm_sub_le _ _).trans (by unfold F G; linarith [hf (((x+y j) % U)/V), hf (((x/R+q j) % K)/B)])
    rw [hm] at h
    have hc := cell B R x (y j) hB hR h
    have hz : U = L*V := by rw [hU,hK,hV,mul_assoc]
    dsimp [F,G,q]
    rw [hz,Nat.mod_mul_left_div_self,hK,Nat.mod_mul_left_div_self,hV,hc,sub_self,norm_zero]
  have g : ∑ k ∈ range K, G k = (B:ℂ)*∑ i ∈ range L, f i := by
    unfold G
    rw [chunk (fun t => f (t/B)) K L B (x/R) hK hk hB, mul_sum]
    apply sum_congr rfl
    intro a _
    have he (b : ℕ) (hb : b ∈ range B) : f ((a*B+b)/B) = f a := by
      rw [add_comm,Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt (mem_range.mp hb),zero_add]
    rw [sum_congr rfl he]
    simp
  have e : ∑ k ∈ range K, E k = (L:ℝ)*2 := by
    unfold E
    rw [chunk (fun t => if t % B=B-1 then (2:ℝ) else 0) K L B (x/R) hK hk hB]
    have ee (a : ℕ) : (∑ b ∈ range B, if (a*B+b) % B=B-1 then (2:ℝ) else 0) = 2 := by
      have ep (b : ℕ) (h : b ∈ range B) : (if (a*B+b) % B=B-1 then (2:ℝ) else 0) = if b=B-1 then 2 else 0 := by
        rw [mul_comm a B,Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp h)]
      rw [sum_congr rfl ep]
      simp [show B-1<B by omega]
    simp only [ee, sum_const, card_range, nsmul_eq_mul]
  have he : ∀ i, |E i| ≤ 2 := by intro i; unfold E; split <;> norm_num
  have t := hist_bound J K hJ hk q hq F G E (fun i => hf _) he h
  have hu : (K:ℂ)⁻¹ * ((B:ℂ)*∑ i ∈ range L, f i) = (L:ℂ)⁻¹ * ∑ i ∈ range L, f i := by
    rw [hK,Nat.cast_mul]
    have hb : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have hl : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  rw [g,e,hu] at t
  have hh : (L:ℝ)*2/K ≤ 4/(B:ℝ) := by
    rw [hK,Nat.cast_mul]
    field_simp
    linarith
  exact t.trans (by gcongr)
end Smith

-- ===== LinVar =====

namespace Smith
open Finset

private theorem lin_var_row {J K : ℕ} (hj : 0 < J) (hk : 0 < K)
    (f : ℕ → ℕ) (hf : ∀ j, f j < K) :
    (∑ t ∈ range K, (((∑ j ∈ range J, if f j = t then (1 : ℝ) else 0) / J) - 1/K)^2) =
    (∑ j ∈ range J, ∑ k ∈ range J, if f j = f k then (1 : ℝ) else 0) / (J : ℝ)^2 - 1/K := by
  let g (t : ℕ) := ∑ j ∈ range J, if f j = t then (1 : ℝ) else 0
  have hsum : ∑ t ∈ range K, g t = (J : ℝ) := by
    unfold g
    rw [sum_comm]
    simp [hf]
  have hsquare : ∑ t ∈ range K, (g t)^2 =
      ∑ j ∈ range J, ∑ k ∈ range J, if f j = f k then (1 : ℝ) else 0 := by
    unfold g
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp [hf, eq_comm]
  change (∑ t ∈ range K, (g t / J - 1/K)^2) = _
  simp only [sub_sq, div_pow, sum_add_distrib, sum_sub_distrib, ← sum_div,
    ← sum_mul, ← mul_sum, hsum, hsquare, sum_const, card_range, nsmul_eq_mul]
  have hJ : (J : ℝ) ≠ 0 := by positivity
  have hK : (K : ℝ) ≠ 0 := by positivity
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lin_var {J K N U : ℕ} {E : ℝ} (hj : 0<J) (hk : 0<K) (hn : 0<N)
    (hu : 0<U) (he : 0≤E) (z : ℕ → ℕ → ℕ → ℕ) (hz : ∀ m r j, z m r j < K)
    (hc : ∀ j k : ℕ, j<k → k<J → (∑ m ∈ range N, ∑ r ∈ range U,
      if z m r j=z m r k then (1 : ℝ) else 0) ≤ (N:ℝ) * U * (1/(K:ℝ)+E)) :
    (∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K,
      (((∑ j ∈ range J, if z m r j=t then (1:ℝ) else 0) / J)-1/K)^2) ≤
      (N:ℝ)*U*(1/(J:ℝ)+E) := by
  let F (j k m r : ℕ) := if z m r j = z m r k then (1 : ℝ) else 0
  let A := (N : ℝ) * U * (1/(K:ℝ)+E)
  have hpair (j k : ℕ) (hj' : j < J) (hk' : k < J) :
      (∑ m ∈ range N, ∑ r ∈ range U, F j k m r) ≤ A + if j=k then (N:ℝ)*U else 0 := by
    rcases lt_trichotomy j k with h|h|h
    · rw [ite_eq_right h.ne, add_zero]
      exact hc j k h hk'
    · subst k
      have ha : 0 ≤ A := by unfold A; positivity
      simp [F, ha]
    · rw [ite_eq_right h.ne', add_zero]
      simpa only [F, eq_comm] using hc k j h hj'
  have htotal : (∑ m ∈ range N, ∑ r ∈ range U, ∑ j ∈ range J, ∑ k ∈ range J,
      F j k m r) ≤ (J:ℝ)*(J*A + N*U) := by
    calc
      _ = ∑ j ∈ range J, ∑ k ∈ range J, ∑ m ∈ range N, ∑ r ∈ range U, F j k m r := by
        have swap {I D E : ℕ} (g : ℕ → ℕ → ℕ → ℝ) :
            (∑ i ∈ range I, ∑ d ∈ range D, ∑ e ∈ range E, g i d e) =
            ∑ e ∈ range E, ∑ i ∈ range I, ∑ d ∈ range D, g i d e := by
          rw [sum_comm (s := range E)]
          exact sum_congr rfl fun i _ => sum_comm
        rw [swap (fun m r j => ∑ k ∈ range J, F j k m r)]
        exact sum_congr rfl fun j _ => swap (fun m r k => F j k m r)


      _ ≤ ∑ j ∈ range J, ∑ k ∈ range J, (A + if j=k then (N:ℝ)*U else 0) :=
        sum_le_sum fun j h1 => sum_le_sum fun k h2 => hpair j k (mem_range.mp h1) (mem_range.mp h2)
      _ = _ := by
        trans ∑ _j ∈ range J, ((J:ℝ)*A + (N:ℝ)*U)
        · refine sum_congr rfl fun j h => ?_
          simp [sum_add_distrib, mem_range.mp h]
        · simp [mul_add]
  simp_rw [lin_var_row hj hk (z _ _) (hz _ _)]
  simp only [sum_sub_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
  apply le_trans (sub_le_sub (div_le_div_of_nonneg_right htotal (sq_nonneg (J : ℝ))) (le_refl _))
  unfold A
  have hJ : (J : ℝ) ≠ 0 := by positivity
  have hK : (K : ℝ) ≠ 0 := by positivity
  apply le_of_eq
  field_simp
  <;> ring

end Smith

-- ===== JointLin =====

open Finset

namespace Smith

private theorem lin_abs {K N U : ℕ} {T : ℝ} (hK : 0 < K) (ht : 0 < T)
    (a : ℕ → ℕ → ℕ → ℝ)
    (h : (∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, (a m r t)^2)
      ≤ (N:ℝ)*U*T) :
    (∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, |a m r t|)
      ≤ (N:ℝ)*U*K*Real.sqrt T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 ht
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt T by positivity)
  calc
    _ ≤ ∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, ((a m r t)^2 + T) := by
      simp only [mul_sum]
      refine sum_le_sum fun m _ => sum_le_sum fun r _ => sum_le_sum fun t _ => ?_
      nlinarith [sq_nonneg (|a m r t| - Real.sqrt T), Real.sq_sqrt ht.le, sq_abs (a m r t)]
    _ = (∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, (a m r t)^2) +
        (N:ℝ)*U*K*T := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
      have hnk : (N:ℝ)*U*T ≤ (N:ℝ)*U*K*T := by
        nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ (N:ℝ)*U*T by positivity)]
      nlinarith [congrArg (fun x : ℝ => (N:ℝ)*U*K*x) (Real.sq_sqrt ht.le)]

theorem joint_lin (N U V L C J : ℕ) (hU : U = L*V) (hd : U ∣ N) (hn : 0<N)
    (hu : 0<U) (hc : 0<C) (hj : 0<J) (x : ℕ → ℕ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ m i, ‖f m i‖ ≤ 1) (B : ℕ) (hb : 0<B) (hdv : B ∣ V) :
    ‖(N:ℂ)⁻¹ * (∑ m ∈ range N, ((J:ℂ)⁻¹ * ∑ j ∈ range J, f m (((x m + j*C*m) % U)/V))) -
      (N:ℂ)⁻¹ * (∑ m ∈ range N, ((L:ℂ)⁻¹ * ∑ i ∈ range L, f m i))‖
      ≤ 100/(B:ℝ) + 100*(L:ℝ)*B*Real.sqrt (1/(J:ℝ)+(C:ℝ)*J/U) := by
  obtain ⟨R,hv⟩ := hdv
  let K := L*B
  have hkr : K*R = U := by rw [hU,hv]; exact Nat.mul_assoc _ _ _
  have hl : 0<L := Nat.pos_of_mul_pos_right (hU ▸ hu : 0<L*V)
  have hk : 0<K := Nat.mul_pos hl hb
  have hr : 0<R := Nat.pos_of_mul_pos_left (hkr.symm ▸ hu : 0<K*R)
  let y (m r j : ℕ) := (r+j*C*m) % U
  let z (m r j : ℕ) := y m r j/R
  have hz : ∀ m r j, z m r j < K := by
    intro m r j
    exact (Nat.div_lt_iff_lt_mul hr).2 (by rw [hkr]; exact Nat.mod_lt _ hu)
  let E := (C:ℝ)*J/U
  let T := 1/(J:ℝ)+E
  have he : 0≤E := by unfold E; positivity
  have ht : 0<T := by unfold T; positivity
  let a (m r t : ℕ) := ((∑ j ∈ range J, if z m r j=t then (1:ℝ) else 0) / J)-1/(K:ℝ)
  have ha : (∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, |a m r t|) ≤
      (N:ℝ)*U*K*Real.sqrt T := by
    apply lin_abs hk ht
    exact lin_var hj hk hn hu he z hz fun j k hjk hkj => lin_coll hjk hkj hkr hd hu hn hc
  let g (m : ℕ) := (J:ℂ)⁻¹ * (∑ j ∈ range J, f m (((x m + j*C*m) % U)/V)) -
      (L:ℂ)⁻¹ * (∑ i ∈ range L, f m i)
  have hg : ∀ m r, r<U → ‖g m‖ ≤ 4/(B:ℝ)+4*∑ t ∈ range K, |a m r t| := by
    intro m r hru
    have hx (j : ℕ) : (x m + j*C*m) % U = ((x m + (U-r)) + y m r j) % U := by
      unfold y
      rw [Nat.add_mod_mod, show x m + (U-r) + (r+j*C*m) = x m + j*C*m + U by omega,
        Nat.add_mod_right]
    unfold g
    simp_rw [hx]
    exact lin_hist J K L B U V R (x m + (U-r)) rfl hkr.symm hv hj hl hb hr (y m r)
      (fun _ _ => Nat.mod_lt _ hu) (f m) (hf m)
  have hh : (U:ℝ)*(∑ m ∈ range N, ‖g m‖) ≤
      (N:ℝ)*U*(4/(B:ℝ)) + 4*((N:ℝ)*U*K*Real.sqrt T) := by
    calc
      _ = ∑ m ∈ range N, ∑ _r ∈ range U, ‖g m‖ := by
        simp only [sum_const, card_range, nsmul_eq_mul, mul_sum]
      _ ≤ ∑ m ∈ range N, ∑ r ∈ range U, (4/(B:ℝ)+4*∑ t ∈ range K, |a m r t|) :=
        sum_le_sum fun m _ => sum_le_sum fun r hr' => hg m r (mem_range.mp hr')
      _ = (N:ℝ)*U*(4/(B:ℝ)) + 4*(∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K, |a m r t|) := by
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
        ring
      _ ≤ _ := by gcongr
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  change (N:ℝ)⁻¹ * ‖∑ m ∈ range N, g m‖ ≤ _
  apply (inv_mul_le_iff₀ (by positivity : (0:ℝ)<N)).2
  refine (norm_sum_le _ _).trans ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<U by positivity)
  apply hh.trans
  change _ ≤ (U:ℝ)*(N*(100/(B:ℝ) + 100*(L:ℝ)*B*Real.sqrt T))
  simp only [K,Nat.cast_mul]
  have h1 : (N:ℝ)*U*(4/(B:ℝ)) ≤ (N:ℝ)*U*(100/(B:ℝ)) := by gcongr; norm_num
  have h2 : 0 ≤ (N:ℝ)*U*L*B*Real.sqrt T := by positivity
  linarith
end Smith


-- ===== JointLinearize =====

namespace Smith
open Finset

private theorem mean_error (N : ℕ) (f g d : ℕ → ℂ)
    (h : ∀ i < N, ‖f i - g i‖ ≤ 2 * (d i).re) :
    ‖(N:ℂ)⁻¹ * (∑ i ∈ range N, f i) - (N:ℂ)⁻¹ * (∑ i ∈ range N, g i)‖ ≤
      2 * ((N:ℂ)⁻¹ * (∑ i ∈ range N, d i)).re := by
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hh : ‖∑ i ∈ range N, (f i - g i)‖ ≤ 2 * (∑ i ∈ range N, d i).re := by
    rw [Complex.re_sum, mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun i hi => h i (mem_range.mp hi)))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq ?_
  rw [show (N:ℂ)⁻¹ = ((N:ℝ)⁻¹ : ℝ) by simp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem bad_mean (Q : ℕ) (b : ℕ → Prop) [DecidablePred b] :
    ‖(Q:ℂ)⁻¹ * ∑ x ∈ range Q, (if b x then (1:ℂ) else 0)‖ =
    (((range Q).filter b).card : ℝ) / Q := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, norm_mul, norm_inv,
    Complex.norm_natCast, Complex.norm_natCast, div_eq_inv_mul]

private theorem shift_id (m j U Q W A B : ℕ) (hU : U = Q*W)
    (hb : 0 < B) (hud : U ∣ B) :
    A*(m+B*j)^2/(B*W) % Q = ((A*m^2/B + j*(2*A)*m) % U)/W := by
  have he : A*(m+B*j)^2 = A*m^2 + B*(j*(2*A)*m + B*(A*j^2)) := by ring
  have hd : U ∣ B*(A*j^2) := dvd_mul_of_dvd_left hud _
  rw [he, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, ← add_assoc,
    ← Nat.mod_mul_right_div_self, Nat.mul_comm W Q, ← hU, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

theorem joint_linearize (N U W Q A J B G : ℕ) (hU : U = Q*W)
    (hd : U ∣ N) (hn : 0<N) (hu : 0<U) (ha : 0<A) (hj : 0<J) (hb : 0<B)
    (hud : U ∣ B) (hg : 0<G) (hgW : G∣W) (F : ℕ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1)
    (f : ℕ → ℕ → ℂ) (hff : ∀ m x, ‖f m x‖ ≤ 1)
    (bad : ℕ → ℕ → Prop) [∀ m, DecidablePred (bad m)]
    (E : ℝ) (hbad : ∀ m < N, (((Finset.range Q).filter (bad m)).card:ℝ)/Q ≤ E)
    (eq : ∀ m < N, ∀ j < J, let X := A*(m+B*j)^2/(B*W) % Q; ¬ bad m X → F (m+B*j) = f m X) :
    ‖((N:ℂ)⁻¹ * ∑ m ∈ Finset.range N, F m) -
      (N:ℂ)⁻¹ * (∑ m ∈ Finset.range N, (Q:ℂ)⁻¹ * ∑ x ∈ Finset.range Q, f m x)‖ ≤
      2*(B:ℝ)*J/N + 3*(100/(G:ℝ) + 100*(Q:ℝ)*G*Real.sqrt (1/(J:ℝ)+(2*(A:ℝ))*J/U)) + 2*E := by
  let X := fun m j => A*(m+B*j)^2/(B*W) % Q
  let Err := 100/(G:ℝ) + 100*(Q:ℝ)*G*Real.sqrt (1/(J:ℝ)+(2*(A:ℝ))*J/U)
  let shift := fun g : ℕ → ℕ → ℂ =>
    (N:ℂ)⁻¹ * ∑ m ∈ range N, (J:ℂ)⁻¹ * ∑ j ∈ range J, g m (X m j)
  let uniform := fun g : ℕ → ℕ → ℂ =>
    (N:ℂ)⁻¹ * ∑ m ∈ range N, (Q:ℂ)⁻¹ * ∑ x ∈ range Q, g m x
  let d := fun m x => if bad m x then (1:ℂ) else 0
  let s := (N:ℂ)⁻¹ * ∑ m ∈ range N, (J:ℂ)⁻¹ * ∑ j ∈ range J, F (m+B*j)
  let t := (N:ℂ)⁻¹ * ∑ m ∈ range N, F m
  have lin (g : ℕ → ℕ → ℂ) (h : ∀ m x, ‖g m x‖ ≤ 1) :
      ‖shift g - uniform g‖ ≤ Err := by
    have e := joint_lin N U W Q (2*A) J hU hd hn hu (by positivity) hj
      (fun m => A*m^2/B) g h G hg hgW
    unfold shift uniform X Err
    simp_rw [shift_id _ _ _ _ _ _ _ hU hb hud]
    push_cast at e
    exact e
  have de : ‖uniform d‖ ≤ E := by
    unfold uniform
    apply joint_norm N _ E hn
    intro m hm
    unfold d
    rw [bad_mean]
    exact hbad m hm
  have ed : ‖shift d - uniform d‖ ≤ Err := lin d (by
    intro m x
    unfold d
    split <;> simp)
  have db : (shift d).re ≤ Err + E := by
    refine (Complex.re_le_norm (shift d)).trans ?_
    exact (norm_le_norm_sub_add (shift d) (uniform d)).trans (add_le_add ed de)
  have ss : ‖s - shift f‖ ≤ 2 * (shift d).re := by
    unfold s shift
    apply mean_error
    intro m hm
    apply mean_error
    intro j hj'
    by_cases hh : bad m (X m j)
    · simp only [d, ite_eq_left hh, Complex.one_re]
      exact (norm_sub_le _ _).trans (by linarith [hf (m+B*j), hff m (X m j)])
    · rw [show F (m+B*j) = f m (X m j) from eq m hm j hj' hh]
      simp [d, hh]
  have ts : ‖t - s‖ ≤ 2*(B:ℝ)*J/N := joint_shift N J B hn hj F hf
  change ‖t - uniform f‖ ≤ 2*(B:ℝ)*J/N + 3*Err + 2*E
  linarith [lin f hff, norm_sub_le_norm_sub_add_norm_sub t s (uniform f),
    norm_sub_le_norm_sub_add_norm_sub s (shift f) (uniform f)]

end Smith


-- ===== JointGrowthArith =====


namespace Smith.J

set_option maxHeartbeats 700000 in
theorem growth_arith {A N J K h b V Q : ℕ} (ha : 0 < A) (hn : 0 < N) (hj : 0 < J)
    (hk : 0 < K) (hh : 0 < h) (hb : 0 < b) (hv : 0 < V) (hq : 0 < Q)
    (hs : 100*h < K) (hj₁ : J ≤ A) (hj₂ : A < J*10)
    (hvq : V*Q = N*J*K) (hsmall : (2*A*b*K*h + 4)*K ≤ Q)
    (hcop : Q.Coprime A) :
    2*A*h*N < V*Q ∧
    (∀ m < N, ((2*A*h * (m/Q) * Q / V + 2*A*b*K*h + 4:ℕ):ℝ) / Q ≤ 100*h/(K:ℝ)) ∧
    (2*(V:ℝ)*Q/((↑(2*A*h:ℕ):ℝ)*N)*(Nat.gcd (2*A*b*K) Q)) ≤ 100*(K:ℝ)^2*b := by
  have hpn : 2*A*h*N*K ≤ 20*h*(V*Q) := by
    rw [hvq]
    calc
      _ ≤ 2*(J*10)*h*N*K := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hvq]
    calc
      _ ≤ 2*(J*10)*h*N := by gcongr
      _ = N*J*(20*h) := by ring
      _ < _ := by gcongr; omega
  · intro m hm
    have h1 : 2*A*h*(m/Q)*Q/V*K ≤ 20*h*Q := by
      apply le_of_mul_le_mul_left _ hv
      calc
        _ = ((2*A*h*(m/Q)*Q/V)*V)*K := by ring
        _ ≤ 2*A*h*(m/Q)*Q*K := Nat.mul_le_mul_right K (Nat.div_mul_le_self _ _)
        _ ≤ 2*A*h*N*K := by
          rw [mul_assoc (2*A*h)]
          exact Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ ((Nat.div_mul_le_self m Q).trans hm.le))
        _ ≤ _ := by convert hpn using 1; ring
    have h2 : (2*A*h*(m/Q)*Q/V + 2*A*b*K*h + 4)*K ≤ 100*h*Q := by
      rw [add_assoc, add_mul]
      have := Nat.mul_le_mul_right Q (show 20*h + 1 ≤ 100*h by omega)
      rw [add_mul, one_mul] at this
      exact (add_le_add h1 hsmall).trans this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h2
  · have hg : Nat.gcd (2*A*b*K) Q ≤ 2*b*K := by
      apply Nat.le_of_dvd (by positivity)
      have hc := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right (2*A*b*K) Q) hcop
      apply hc.dvd_of_dvd_mul_left
      rw [show A*(2*b*K) = 2*A*b*K by ring]
      exact Nat.gcd_dvd_left _ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hh1 : 1 ≤ h := hh
    push_cast
    norm_cast
    calc
      _ ≤ 2*V*Q*(2*b*K) := Nat.mul_le_mul_left _ hg
      _ = 4*b*K*(V*Q) := by ring
      _ = 4*b*K*(N*J*K) := by rw [hvq]
      _ ≤ 4*b*K*(N*(A*h)*K) := by
        have hja : J ≤ A*h := hj₁.trans (Nat.le_mul_of_pos_right _ hh)
        gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ K^2*b*A*h*N from Nat.zero_le _]

end Smith.J



-- ===== JointGrowth =====


namespace Smith.J
open Filter

private theorem dmul {x y m n : ℕ} (hx : x ≤ 10^m) (hy : y ≤ 10^n) : x*y ≤ 10^(m+n) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem dadd {x y m n : ℕ} (hx : x ≤ 10^m) (hy : y ≤ 10^n) :
    x+y ≤ 10^(max m n + 1) := by
  have := hx.trans (Nat.pow_le_pow_right (by decide : 0 < 10) (le_max_left m n))
  have := hy.trans (Nat.pow_le_pow_right (by decide : 0 < 10) (le_max_right m n))
  rw [pow_succ]
  omega

set_option maxHeartbeats 700000 in
theorem growth (h b s : ℕ) (hh : 0<h) (hb : 0<b) (hs : 100*h < K s) :
    ∀ᶠ k : ℕ in atTop,
      U s k ∣ N k ∧ U s k ∣ B k ∧ G k ∣ W s k ∧ Q s k ∣ N k ∧ K s ∣ Q s k ∧
      K s * V s k = R k ∧ P h k * N k < V s k * Q s k ∧
      P h k * (Q s k + B k * L k) + A k * h^2 < V s k ∧
      Q s k ∣ B k ∧ Q s k ∣ R k ∧
      (∀ m < N k, ((P h k * (m / Q s k) * Q s k / V s k + D h b s k + 4:ℕ):ℝ) /
        Q s k ≤ 100*h/(K s:ℝ)) ∧
      (2*(V s k:ℝ)*Q s k/((P h k:ℝ)*N k)*(Nat.gcd (C b s k) (Q s k))) ≤
        100*(K s:ℝ)^2*b := by
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop b, eventually_ge_atTop h] with k hsk hbk hhk
  have ha : A k ≤ 10^(6*k) := by
    unfold A
    rw [show 6*k = 3*(2*k) by omega, pow_mul 10]
    exact Nat.pow_le_pow_left (by decide : 101 ≤ 10^3) _
  have hlog := Nat.log_mono_right (b := 10) ha
  rw [Nat.log_pow (by decide)] at hlog
  have hq : q s k ≤ 108*k := by unfold q; omega
  have hq' : 100*k ≤ q s k := by unfold q; omega
  have hK : K s * V s k = R k := by
    unfold K V B W R
    rw [← pow_add, ← pow_add, show s+(6000*k+(3900*k-s))=9900*k by omega]
  have hvq : V s k * Q s k = N k * 10^(Nat.log 10 (A k)) * K s := by
    unfold V B W Q q N K
    simp only [← pow_add]
    congr 1
    omega
  have hhp : h ≤ 10^k := hhk.trans (Nat.lt_pow_self (by decide : 1 < 10)).le
  have hbp : b ≤ 10^k := hbk.trans (Nat.lt_pow_self (by decide : 1 < 10)).le
  have hkp : K s ≤ 10^s := le_rfl
  have h2 : 2 ≤ 10^(1:ℕ) := by decide
  have h4 : 4 ≤ 10^(1:ℕ) := by decide
  have hsm : (2*A k*b*K s*h + 4)*K s ≤ Q s k := by
    apply (dmul (dadd (dmul (dmul (dmul (dmul h2 ha) hbp) hkp) hhp) h4) hkp).trans
    exact Nat.pow_le_pow_right (by decide) (show _ ≤ q s k by omega)
  have hc : (Q s k).Coprime (A k) := by
    unfold Q A
    exact ((by decide : Nat.Coprime 10 101).pow_left _).pow_right _
  have ha' : 0 < A k := by unfold A; positivity
  have hj := Nat.lt_pow_succ_log_self (by decide : 1 < 10) (A k)
  rw [pow_succ] at hj
  obtain ⟨hpn, hm, hg⟩ := growth_arith ha' (show 0 < N k by unfold N; positivity)
    (by positivity) (show 0 < K s by unfold K; positivity) hh hb
    (show 0 < V s k by unfold V B W; positivity)
    (show 0 < Q s k by unfold Q; positivity) hs (Nat.pow_log_le_self _ ha'.ne') hj hvq hsm hc
  refine ⟨?_, ?_, ?_, ?_, ?_, hK, hpn, ?_, ?_, ?_, hm, hg⟩
  · unfold U Q W N
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  · unfold U Q W B
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  · unfold G W
    exact pow_dvd_pow _ (by omega)
  · unfold Q N
    exact pow_dvd_pow _ (by omega)
  · unfold K Q q
    exact pow_dvd_pow _ (by omega)
  · unfold V B W P L Q
    rw [← pow_add 10 (6000*k) (3900*k-s), sq]
    have hqle : 10^q s k ≤ (10:ℕ)^(q s k) := le_rfl
    have hbl : (10:ℕ)^(6000*k)*10^(1000*k) ≤ 10^(6000*k+1000*k) := by rw [pow_add]
    apply lt_of_le_of_lt (dadd (dmul (dmul (dmul h2 ha) hhp) (dadd hqle hbl))
        (dmul ha (dmul hhp hhp)))
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · unfold Q B
    exact pow_dvd_pow _ (by omega)
  · unfold Q R
    exact pow_dvd_pow _ (by omega)

end Smith.J



-- ===== JointUnion =====

namespace Smith.J
open Finset

def Bad (c : Fin 14 → ℕ) (K Q X Y Z D : ℕ) : Prop := ∃ i, ¬Safe (c i) K Q X Y Z D

instance badDecidable (c : Fin 14 → ℕ) (K Q X Y Z D : ℕ) :
    Decidable (Bad c K Q X Y Z D) := by
  unfold Bad
  infer_instance

theorem joint_union (c : Fin 14 → ℕ) (K Q Y Z D : ℕ) (hK : 0<K) (hQ : 0<Q)
    (hd : K∣Q) (hc : ∀ i, Nat.Coprime (c i) Q) (H : ℝ)
    (hH : ((Y:ℝ)+D+4)/Q ≤ H/K) :
    (((Finset.range Q).filter (fun X => Bad c K Q X Y Z D)).card : ℝ) / Q ≤
      (∑ i, (2*((c i:ℝ)+1)*H + 8*(c i:ℝ)))/K := by
  let T := fun i => (range Q).filter fun X => ¬ Safe (c i) K Q X Y Z D
  have sub : (range Q).filter (fun X => Bad c K Q X Y Z D) ⊆ univ.biUnion T := by
    intro x hx
    obtain ⟨xm, i, xi⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨xm, xi⟩⟩
  have b : ((range Q).filter (fun X => Bad c K Q X Y Z D)).card ≤ ∑ i, (T i).card :=
    (card_le_card sub).trans card_biUnion_le
  have br : (((range Q).filter (fun X => Bad c K Q X Y Z D)).card : ℝ) ≤
      ∑ i, ((T i).card : ℝ) := by exact_mod_cast b
  refine (div_le_div_of_nonneg_right br (Nat.cast_nonneg Q)).trans ?_
  rw [Finset.sum_div, Finset.sum_div]
  apply sum_le_sum
  intro i _
  refine (joint_bad (c i) K Q Y Z D hK hQ hd (hc i)).trans ?_
  rw [mul_div_assoc (2*((c i:ℝ)+1)) _ (Q:ℝ), add_div (2*((c i:ℝ)+1)*H),
    mul_div_assoc (2*((c i:ℝ)+1)) H (K:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*((c i:ℝ)+1) by positivity)) le_rfl

end Smith.J


-- ===== JointDecay =====

namespace Smith.J
open Filter Topology

/-- Choose the truncation scale first, then the Fourier error, and finally
let the length of the sum tend to infinity. -/
theorem decay_limit (h b : ℕ) (hb : 0 < b) (F : ℕ → ℂ) (M : ℝ)
    (est : ∀ s : ℕ, 100*h < K s → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ‖F k‖ ≤ 2*(B k:ℝ)*L k/N k + 3*(100/(G k:ℝ) +
        100*(Q s k:ℝ)*G k*Real.sqrt (1/(L k:ℝ)+(2*(A k:ℝ))*L k/U s k)) +
        2*(M/K s) + 100*(K s:ℝ)^2*b*ε^2) :
    Tendsto F atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hδ' : 0 < δ/4 := by positivity
  have hM : Tendsto (fun s => M/(K s:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp growK)
  obtain ⟨s, hs, hsmall⟩ := ((growK.eventually (eventually_gt_atTop (100*h))).and
    (hM.eventually (gt_mem_nhds hδ'))).exists
  change M/(K s:ℝ) < δ/4 at hsmall
  have hconst : 0 < 100*(K s:ℝ)^2*b := by unfold K; positivity
  let ε := Real.sqrt (δ/4/(100*(K s:ℝ)^2*b))
  have he : 0 < ε := Real.sqrt_pos.2 (div_pos hδ' hconst)
  have hev : 100*(K s:ℝ)^2*b*ε^2 = δ/4 := by
    unfold ε
    rw [Real.sq_sqrt (div_pos hδ' hconst).le, mul_div_cancel₀ _ hconst.ne']
  filter_upwards [est s hs ε he, (rate s).eventually (gt_mem_nhds hδ')] with k hk hr
  rw [dist_zero_right]
  rw [hev] at hk
  linarith

end Smith.J

-- ===== JointCore =====

open Filter ComplexConjugate Finset
namespace Smith.J
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in

theorem decay (d : ℕ) (hd : d = 1 ∨ d = 27) (t : Fin 14 → ℕ)
    (ht : ∀ i, (t i).Prime) (hlt : ∀ i, 5 < t i) (hi : Function.Injective t)
    (a : Fin 14 → ZMod 14) (ha : a ≠ 0) (h b : ℕ) (hh : 0 < h) (hb : 0 < b)
    :
    Tendsto (fun k => (N k:ℂ)⁻¹ * ∑ m ∈ Finset.range (N k),
      corr (fun n => phase (fun i => d * t i ^ 2) a (A k * n^2)) h (b*R k) m)
    atTop (nhds 0) := by
  let c := fun i => d*t i^2
  let f := phase c a
  have fn (x : ℕ) : ‖f x‖ = 1 := by simp [f, phase, ZMod.stdAddChar_apply]
  have cp (i : Fin 14) : Nat.Coprime (c i) 10 := by
    have h1 : Nat.Coprime d 10 := by rcases hd with rfl | rfl <;> decide
    have h2 : Nat.Coprime (t i) 10 := by
      rw [show (10 : ℕ) = 2 * 5 by rfl]
      apply Nat.Coprime.mul_right
      · exact (ht i).coprime_iff_not_dvd.mpr (fun hdv => by have := Nat.le_of_dvd (by decide : 0 < 2) hdv; have := hlt i; omega)
      · exact (ht i).coprime_iff_not_dvd.mpr (fun hdv => by have := Nat.le_of_dvd (by decide : 0 < 5) hdv; have := hlt i; omega)
    exact h1.mul_left (h2.pow_left 2)
  let M := ∑ i, (2*((c i:ℝ)+1)*(100*h) + 8*(c i:ℝ))
  apply decay_limit h b hb _ M
  intro s hs ε he
  filter_upwards [growth h b s hh hb hs, (growq s).eventually (joint_bias d hd t ht hlt hi a ha he)] with k hg hbi
  obtain ⟨hun,hub,hgw,hqn,hkq,hr,hpn,hy,hqb,hqr,hbad,hmul⟩ := hg
  have hn : 0 < N k := by unfold N; positivity
  have ha' : 0 < A k := by unfold A; positivity
  have hb' : 0 < B k := by unfold B; positivity
  have hl : 0 < L k := by unfold L; positivity
  have hw : 0 < W s k := by unfold W; positivity
  have hq : 0 < Q s k := by unfold Q; positivity
  have hk : 0 < K s := by unfold K; positivity
  have hu : 0 < U s k := Nat.mul_pos hq hw
  have hv : 0 < V s k := Nat.mul_pos hb' hw
  have hp : 0 < P h k := by unfold P; positivity
  have hg : 0 < G k := by unfold G; positivity
  let Y := fun m => P h k * (m / Q s k) * Q s k / V s k
  let Z := fun m => C b s k * m
  let F := corr (fun n => f (A k * n^2)) h (b*R k)
  let g := fun m x => cyc f (Q s k) x (Y m) (Z m) (D h b s k)
  let e := fun m x => Bad c (K s) (Q s k) x (Y m) (Z m) (D h b s k)
  have hf : ∀ m, ‖F m‖ ≤ 1 := by intro m; simp [F,corr,fn]
  have hff : ∀ m x, ‖g m x‖ ≤ 1 := by intro m x; simp [g,cyc,fn]
  have hee : ∀ m < N k, (((range (Q s k)).filter (e m)).card:ℝ)/Q s k ≤ M/(K s:ℝ) := by
    intro m hm
    apply joint_union c (K s) (Q s k) (Y m) (Z m) (D h b s k) hk hq hkq
      (fun i => (cp i).pow_right (q s k)) (100*h)
    have ee := hbad m hm
    push_cast at ee
    exact ee
  have hx : ∀ m < N k, ∀ j < L k,
      let X := A k*(m+B k*j)^2/(B k*W s k) % Q s k
      ¬ e m X → F (m+B k*j) = g m X := by
    intro m _ j hj X good
    apply pass c a (A k) (B k) (V s k) (K s) (Q s k) (R k) h b (L k) m j
      hv hk hq hkq hr hqb hqr hy hj
      ⟨6000*k+(3900*k-s), by unfold V B W; rw [pow_add]⟩ ⟨s,rfl⟩ ⟨q s k,rfl⟩
    exact fun i => Classical.byContradiction (fun bad => good ⟨i, bad⟩)
  have hlin := joint_linearize (N k) (U s k) (W s k) (Q s k) (A k) (L k)
    (B k) (G k) rfl hun hn hu ha' hl hb' hub hg hgw F hf g hff e (M/K s) hee hx
  have hpq : P h k * Q s k ≤ V s k := by
    rw [mul_add] at hy
    omega
  have hu' := joint_y (N k) (P h k) (V s k) (Q s k) hn hp hv hq hqn hpn hpq f
    (fun x _ => (fn x).le) ε (fun z hz => (hbi z hz).le) (C b s k) (D h b s k)
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add hlin (hu'.trans (mul_le_mul_of_nonneg_right hmul (sq_nonneg ε))))
end Smith.J


-- ===== Joint =====

open Filter ComplexConjugate Finset
namespace Smith

theorem joint (D : ℕ) (hD : D = 1 ∨ D = 27) (t : Fin 14 → ℕ)
    (ht : ∀ i, (t i).Prime) (hlt : ∀ i, 5 < t i) (hi : Function.Injective t)
    (v : Fin 14 → ℕ) (hv : ∀ i, v i < 14) :
    Filter.Tendsto (fun k : ℕ => (((Finset.range (10^(10000*k))).filter
      (fun m => ∀ i, S (D * t i ^ 2 * (101^k * m)^2) % 14 = v i)).card : ℝ) /
      ((10:ℝ)^(10000*k))) Filter.atTop (nhds ((1:ℝ)/14^14)) := by
  apply joint_of_vanish D hD t ht hlt hi v hv
  intro a ha
  have hs (m k : ℕ) : (101^k * m)^2 = J.A k * m^2 := by
    rw [mul_pow, J.A, Nat.mul_comm 2 k, pow_mul]
  simp_rw [hs]
  refine vdc (fun k m => J.phase (fun i => D * t i ^ 2) a (J.A k * m^2))
    J.N J.R ?_ J.growN J.vanR (J.decay D hD t ht hlt hi a ha)
  intro k m
  simp [J.phase, ZMod.stdAddChar_apply]
end Smith



-- ===== LowPrime =====

namespace Smith

private theorem distribute_pow {p : ℤ} (hp : Prime p) (L : ℕ) (a b : ℤ)
    (hd : p^L ∣ a*b) :
    ∃ i j : ℕ, L = i+j ∧ p^i ∣ a ∧ p^j ∣ b := by
  induction L generalizing a b with
  | zero => exact ⟨0, 0, rfl, by simp, by simp⟩
  | succ L ih =>
    rw [pow_succ'] at hd
    rcases hp.dvd_or_dvd ((dvd_mul_right p (p^L)).trans hd) with ha | hb
    · obtain ⟨u,rfl⟩ := ha
      rw [mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at hd
      obtain ⟨i,j,hij,hi,hj⟩ := ih u b hd
      exact ⟨i+1,j,by omega,by rw [pow_succ']; exact mul_dvd_mul dvd_rfl hi,hj⟩
    · obtain ⟨u,rfl⟩ := hb
      rw [mul_left_comm a p u, mul_dvd_mul_iff_left hp.ne_zero] at hd
      obtain ⟨i,j,hij,hi,hj⟩ := ih a u hd
      exact ⟨i,j+1,by omega,hi,by rw [pow_succ']; exact mul_dvd_mul dvd_rfl hj⟩

private theorem low_sign {p : ℤ} (hp : Prime p) (L R : ℕ) (c m n : ℤ)
    (hm : ¬ p^R ∣ m) (hd : p^L ∣ c*((n-m)*(m+n))) :
    p^L ∣ 2*c*p^R*n - 2*c*p^R*m ∨ p^L ∣ 2*c*p^R*m + 2*c*p^R*n := by
  obtain ⟨a,b,hab,ha,hb⟩ := distribute_pow hp L _ _ hd
  obtain ⟨i,j,hij,hi,hj⟩ := distribute_pow hp b _ _ hb
  have hsmall : p^(min i j) ∣ 2*p^R := by
    have h2 : p^(min i j) ∣ 2*m := by
      rw [show 2*m = (m+n)-(n-m) by ring]
      exact dvd_sub ((pow_dvd_pow p (min_le_right i j)).trans hj)
        ((pow_dvd_pow p (min_le_left i j)).trans hi)
    obtain ⟨u,v,huv,hu,hv⟩ := distribute_pow hp _ _ _ h2
    have hvR : v ≤ R := le_of_not_ge fun h => hm ((pow_dvd_pow p h).trans hv)
    rw [huv, pow_add]
    exact mul_dvd_mul hu (pow_dvd_pow p hvR)
  rw [hab,hij,pow_add,pow_add]
  rcases le_total i j with h | h
  · rw [min_eq_left h] at hsmall
    right
    rw [show 2*c*p^R*m + 2*c*p^R*n = c*((2*p^R)*(m+n)) by ring]
    exact mul_dvd_mul ha (mul_dvd_mul hsmall hj)
  · rw [min_eq_right h] at hsmall
    left
    rw [show 2*c*p^R*n - 2*c*p^R*m = c*((n-m)*(2*p^R)) by ring]
    exact mul_dvd_mul ha (mul_dvd_mul hi hsmall)

theorem low_prime (p L R c k m n : ℕ) (hp : p.Prime) (hp' : p.Coprime 101)
    (hm : ¬ p^R ∣ m) (heq : c * (101^k * m)^2 ≡ c * (101^k * n)^2 [MOD p^L]) :
    (2*c*p^R*m ≡ 2*c*p^R*n [MOD p^L]) ∨
    ((2*c*p^R*m + 2*c*p^R*n) ≡ 0 [MOD p^L]) := by
  have hcop : (p^L).Coprime ((101^k)^2) := ((hp'.pow_left L).pow_right k).pow_right 2
  have he : c*m^2 ≡ c*n^2 [MOD p^L] := by
    apply Nat.ModEq.cancel_left_of_coprime hcop
    simpa only [mul_pow, mul_left_comm c ((101^k)^2)] using heq
  have hd := Nat.modEq_iff_dvd.mp he
  push_cast at hd
  rw [Nat.modEq_iff_dvd, Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast]
  push_cast
  apply low_sign (p := (p : ℤ)) (Nat.prime_iff_prime_int.mp hp) L R c m n (by exact_mod_cast hm)
  convert hd using 1
  ring

end Smith

-- ===== SquareWindow =====

namespace Smith
open Filter Topology

def smallDigits (r k : ℕ) : Finset ℕ :=
  (Finset.range (10^(r*k))).filter fun n => 2*S n + k < 9*(r*k)

theorem smallDigits_limit
    (moment : ∀ t : ℕ, (∑ n ∈ Finset.range (10^t), (2 * (S n : ℝ) - 9 * (t : ℝ)) ^ 4)
      ≤ 10000 * (t : ℝ)^2 * (10:ℝ)^t)
    (r : ℕ) :
    Tendsto (fun k : ℕ => ((smallDigits r k).card : ℝ) / ((10 ^ (r*k) : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ => 10000 * (r : ℝ)^2 * (1 / (k : ℝ))^2)
      atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := 10000 * (r : ℝ)^2)).mul
      (tendsto_one_div_atTop_nhds_zero_nat.pow 2)
    rw [show (0:ℝ)^2 = 0 by norm_num, mul_zero] at ht
    exact ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hbound : ((smallDigits r k).card : ℝ) * (k : ℝ)^4 ≤
      10000 * ((r*k : ℕ) : ℝ)^2 * (10:ℝ)^(r*k) := by
    calc
      _ = ∑ _n ∈ smallDigits r k, (k : ℝ)^4 := by simp
      _ ≤ ∑ n ∈ smallDigits r k, (2 * (S n : ℝ) - 9 * ((r*k : ℕ) : ℝ))^4 := by
        apply Finset.sum_le_sum
        intro n hn
        have h : 2 * (S n : ℝ) + k < 9 * ((r*k : ℕ) : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hn).2
        rw [← neg_sub (9 * ((r*k : ℕ) : ℝ)) (2 * (S n : ℝ)), show (-(9 * ((r*k : ℕ) : ℝ) - 2 * (S n : ℝ))) ^ 4 = (9 * ((r*k : ℕ) : ℝ) - 2 * (S n : ℝ)) ^ 4 by ring]
        exact pow_le_pow_left₀ hkp.le (by linarith) 4
      _ ≤ ∑ n ∈ Finset.range (10^(r*k)),
          (2 * (S n : ℝ) - 9 * ((r*k : ℕ) : ℝ))^4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
      _ ≤ _ := moment (r*k)
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_mul] at hbound
  rw [div_le_iff₀ (by positivity), div_pow, one_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<(k:ℝ)^2 by positivity)
  linarith

theorem S_split (a k : ℕ) : S a = S (a / 10^k) + S (a % 10^k) := by
  have h := S_append (a := a / 10^k) (Nat.mod_lt a (by positivity : 0 < 10^k))
  rwa [Nat.mul_comm, Nat.div_add_mod] at h

theorem S_three_windows (a k d : ℕ) (hd : 4*k ≤ d)
    (hl : 2 * S (a % 10^(10000*k)) + k ≥ 9 * (10000*k))
    (hm : 2 * S (a / 10^(10000*k) % 10^(4*k)) + k ≥ 9 * (4*k))
    (hh : 2 * S (a / 10^(10000*k+d) % 10^(10000*k)) + k ≥ 9 * (10000*k)) :
    90008*k ≤ S a := by
  have h₁ := S_split a (10000*k)
  have h₂ := S_split (a / 10^(10000*k)) (4*k)
  have h₃ := S_split (a / 10^(10000*k) / 10^(4*k)) (d-4*k)
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    ← pow_add, ← pow_add, show 10000*k + 4*k + (d-4*k) = 10000*k+d by omega] at h₃
  rw [Nat.div_div_eq_div_mul, ← pow_add] at h₂
  have h₄ := S_split (a / 10^(10000*k+d)) (10000*k)
  omega

end Smith


-- ===== SquareLimit =====

namespace Smith
open Filter Topology

theorem sparse_window (a b n w : ℕ → ℕ) (hw : ∀ k, 0 < w k) (hn : ∀ k, 0 < n k)
    (hb : Tendsto (fun k => (b k : ℝ) / w k) atTop (𝓝 0))
    (h : ∀ R : ℕ, 0 < R → ∃ C : ℕ, ∀ k ≥ R, a k ≤ 2*(n k/2^R) + C*b k)
    (hwn : w = n) : Tendsto (fun k => (a k : ℝ) / n k) atTop (𝓝 0) := by
  subst w
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun k =>
    hx.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨R, hR, hpow⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_gt_atTop (4 / ε)))).exists
  obtain ⟨C, hC⟩ := h R hR
  have hc : Tendsto (fun k => (C : ℝ) * ((b k : ℝ) / n k)) atTop (𝓝 0) := by
    simpa using hb.const_mul (C : ℝ)
  filter_upwards [eventually_ge_atTop R, hc.eventually (gt_mem_nhds (half_pos hε))] with k hk hk'
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
  have h1 : (a k : ℝ) ≤ 2 * ((n k / 2^R : ℕ) : ℝ) + C * (b k : ℝ) := by
    exact_mod_cast hC k hk
  have h2 : ((n k / 2^R : ℕ) : ℝ) * 2^R ≤ n k := by
    exact_mod_cast Nat.div_mul_le_self (n k) (2^R)
  have h3 : (2 : ℝ) / 2^R < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hpow
    nlinarith
  calc
    (a k : ℝ) / n k ≤ 2 / 2^R + (C : ℝ) * ((b k : ℝ) / n k) := by
      have hd := (le_div_iff₀ (by positivity : (0 : ℝ) < 2^R)).2 h2
      apply (div_le_iff₀ hn').2
      rw [add_mul, mul_assoc (C : ℝ), div_mul_cancel₀ _ hn'.ne']
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith
    _ < ε := by linarith

theorem sparse_cs (a b n w : ℕ → ℕ) (hw : ∀ k, 0 < w k) (hn : ∀ k, 0 < n k)
    (hb : Tendsto (fun k => (b k : ℝ) / w k) atTop (𝓝 0))
    (C : ℕ) (h : ∀ k, a k ^ 2 * w k ≤ b k * C * (n k)^2) :
    Tendsto (fun k => (a k : ℝ) / n k) atTop (𝓝 0) := by
  have hc : Tendsto (fun k => (C : ℝ) * ((b k : ℝ) / w k)) atTop (𝓝 0) := by
    simpa using hb.const_mul (C : ℝ)
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun k =>
    hx.trans_le (by positivity), ?_⟩
  intro ε hε
  filter_upwards [hc.eventually (gt_mem_nhds (pow_pos hε 2))] with k hk
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
  have hw' : (0 : ℝ) < w k := by exact_mod_cast hw k
  have hh : ((a k : ℝ) / n k)^2 ≤ C * ((b k : ℝ) / w k) := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hw', mul_comm (C : ℝ)]
    exact_mod_cast h k
  nlinarith

end Smith


-- ===== SquareHigh =====

namespace Smith
open Finset

private theorem high_step {A D N M x y : ℕ} (hD : 0 < D) (hN : 0 < N)
    (hM : 0 < M) (hA : D ≤ A) (hx : N / M ≤ x) (hy : x + M ≤ y) :
    A * x^2 / (N * D) < A * y^2 / (N * D) := by
  have hl : N < (x+1)*M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_of_le hx)
  have hu : x^2 + N ≤ y^2 := by
    calc
      x^2 + N ≤ x^2 + (x+1)*M := Nat.add_le_add_left hl.le _
      _ ≤ (x+M)^2 := by nlinarith [Nat.mul_le_mul_left M hM]
      _ ≤ y^2 := Nat.pow_le_pow_left hy _
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hN hD)).mpr
  rw [Nat.succ_mul]
  calc
    _ ≤ A * x^2 + N * A := Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left N hA)
    _ = A * (x^2 + N) := by ring
    _ ≤ A * y^2 := Nat.mul_le_mul_left A hu

private theorem high_window (A D N M : ℕ) (hD : 0 < D) (hN : 0 < N)
    (hM : 0 < M) (hA : D ≤ A) (hA' : A < D * 10) (B : Finset ℕ) :
    ((range N).filter (fun m => A * m^2 / (N * D) % N ∈ B)).card ≤
      N / M + 10*M*B.card := by
  let q (m : ℕ) := A * m^2 / (N * D)
  have qlt (m : ℕ) (hm : m < N) : q m / N < 10 := by
    apply (Nat.div_lt_iff_lt_mul hN).mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hN hD)).mpr
    calc
      A * m^2 ≤ A * N^2 := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hm.le _)
      _ < D * 10 * N^2 := Nat.mul_lt_mul_of_pos_right hA' (by positivity)
      _ = 10 * N * (N * D) := by ring
  let s := (range N).filter (fun m => q m % N ∈ B)
  let t := s.filter (fun m => N/M ≤ m)
  have sub : s ⊆ range (N/M) ∪ t := by
    intro x hx
    rcases lt_or_ge x (N/M) with h|h
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  let f (m : ℕ) := (q m / N, m % M, q m % N)
  have inj : Set.InjOn f (↑t) := by
    intro x hx y hy he
    have he' : q x / N = q y / N ∧ x % M = y % M ∧ q x % N = q y % N := by
      simpa only [f, Prod.mk.injEq] using he
    have eq : q x = q y := by
      calc
        q x = N * (q x / N) + q x % N := (Nat.div_add_mod _ _).symm
        _ = q y := by rw [he'.1, he'.2.2, Nat.div_add_mod]
    have gap (a b : ℕ) (ha : a < b) (hb : a % M = b % M) : a+M ≤ b := by
      have hlt : a/M < b/M := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left M h
        have e₁ := Nat.div_add_mod a M
        have e₂ := Nat.div_add_mod b M
        omega
      have hm := Nat.mul_le_mul_left M hlt
      rw [Nat.mul_succ] at hm
      have e₁ := Nat.div_add_mod a M
      have e₂ := Nat.div_add_mod b M
      omega
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((high_step hD hN hM hA (mem_filter.mp hx).2
        (gap x y h he'.2.1)).ne eq)
    · exact h
    · exact False.elim ((high_step hD hN hM hA (mem_filter.mp hy).2
        (gap y x h he'.2.1.symm)).ne eq.symm)
  have ht : t.card ≤ (range 10 ×ˢ (range M ×ˢ B)).card := by
    apply Finset.card_le_card_of_injOn f _ inj
    intro x hx
    have h := mem_filter.mp (mem_filter.mp hx).1
    exact mem_product.mpr ⟨mem_range.mpr (qlt x (mem_range.mp h.1)),
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hM), h.2⟩⟩
  simp only [card_product, card_range, ← mul_assoc] at ht
  calc
    s.card ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_range _).le ht

theorem high_count (c R k : ℕ) (hc : 0<c) (_hR : 0<R) (_hk : R ≤ k)
    (d : ℕ) (hd : 10^d ≤ c*101^(2*k)) (hd' : c*101^(2*k)<10^(d+1)) (B : Finset ℕ) :
    ((Finset.range (10^(10000*k))).filter (fun m =>
      c * (101^k * m)^2 / 10^(10000*k+d) % 10^(10000*k) ∈ B)).card ≤
      2*(10^(10000*k)/2^R) + (100*c*2^R)*B.card := by
  rw [pow_succ] at hd'
  have h := high_window _ _ (10^(10000*k)) (2^R) (by positivity) (by positivity)
    (by positivity) hd hd' B
  have he (m : ℕ) : c * (101^k * m)^2 = c * 101^(2*k) * m^2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, mul_assoc]
  simp only [he, pow_add]
  refine h.trans (Nat.add_le_add (by omega) ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end Smith


-- ===== SquareJoin =====

namespace Smith
open Filter Topology Finset

set_option maxHeartbeats 1400000 in
theorem square_join
    (low : ∀ (c R k : ℕ), 0<c → 0<R → R ≤ k → ∀ B : Finset ℕ,
      ((range (10^(10000*k))).filter (fun m => c * (101^k * m)^2 % 10^(10000*k) ∈ B)).card ≤
        2*(10^(10000*k)/2^R) + (100*c*10^R)*B.card)
    (pair : ∀ (c k b d : ℕ), 0<c → b < 10^(4*k) → d < 10^(4*k) → b ≠ d →
      ((range (10^(9996*k))).filter (fun a =>
        c * (101^k * (a+10^(9996*k)*b))^2 / 10^(10000*k) % 10^(4*k) =
        c * (101^k * (a+10^(9996*k)*d))^2 / 10^(10000*k) % 10^(4*k))).card ≤
        (100*c)*10^(9992*k))
    (cs : ∀ (H W C : ℕ) (B : Finset ℕ) (f : ℕ → ℕ),
      (∀ b < W, ∀ d < W, b ≠ d →
        ((range H).filter (fun a => f (a+H*b) = f (a+H*d))).card * W ≤ C * H) →
      ((range (H*W)).filter (fun m => f m ∈ B)).card ^ 2 ≤
        B.card * H * ((C+1) * H * W))
    (c : ℕ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => (((range (10^(10000*k))).filter
      (fun m => S (c * (101^k * m)^2) < 90008*k)).card : ℝ) / ((10:ℝ)^(10000*k))) atTop (𝓝 0) := by
  let N : ℕ → ℕ := fun k => 10^(10000*k)
  let W : ℕ → ℕ := fun k => 10^(4*k)
  let H : ℕ → ℕ := fun k => 10^(9996*k)
  let d : ℕ → ℕ := fun k => Nat.log 10 (c*101^(2*k))
  let x : ℕ → ℕ → ℕ := fun k m => c * (101^k * m)^2
  let L k := (range (N k)).filter fun m => x k m % N k ∈ smallDigits 10000 k
  let M k := (range (N k)).filter fun m => x k m / N k % W k ∈ smallDigits 4 k
  let U k := (range (N k)).filter fun m =>
    x k m / 10^(10000*k+d k) % N k ∈ smallDigits 10000 k
  have hN (k : ℕ) : 0 < N k := by unfold N; positivity
  have hW (k : ℕ) : 0 < W k := by unfold W; positivity
  have hd (k : ℕ) : 4*k ≤ d k := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      (10:ℕ)^(4*k) ≤ 101^(2*k) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (by decide) k
      _ ≤ _ := Nat.le_mul_of_pos_left _ hc
  have hL : Tendsto (fun k => ((L k).card : ℝ) / N k) atTop (𝓝 0) := by
    apply sparse_window _ _ _ N hN hN (smallDigits_limit moment_four 10000) _ rfl
    intro R hR
    exact ⟨100*c*10^R, fun k hk => low c R k hc hR hk _⟩
  have hU : Tendsto (fun k => ((U k).card : ℝ) / N k) atTop (𝓝 0) := by
    apply sparse_window _ _ _ N hN hN (smallDigits_limit moment_four 10000) _ rfl
    intro R hR
    exact ⟨100*c*2^R, fun k hk => high_count c R k hc hR hk (d k)
      (Nat.pow_log_le_self 10 (by positivity)) (Nat.lt_pow_succ_log_self (by decide) _) _⟩
  have hM : Tendsto (fun k => ((M k).card : ℝ) / N k) atTop (𝓝 0) := by
    apply sparse_cs _ _ _ W hW hN (smallDigits_limit moment_four 4) (100*c+1)
    intro k
    have hmul : H k * W k = N k := by
      unfold H W N
      rw [← pow_add, show 9996*k+4*k=10000*k by omega]
    have h := cs (H k) (W k) (100*c) (smallDigits 4 k) (fun m => x k m / N k % W k) (by
      intro b hb e he hbe
      refine (Nat.mul_le_mul_right (W k) (pair c k b e hc hb he hbe)).trans ?_
      unfold W H
      rw [mul_assoc, ← pow_add, show 9992*k+4*k=9996*k by omega])
    rw [hmul] at h
    exact (Nat.mul_le_mul_right (W k) h).trans (by rw [← hmul]; exact le_of_eq (by ring))
  have hlim := (hL.add hM).add hU
  rw [zero_add, zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun k => by positivity) ?_
  refine Eventually.of_forall fun k => ?_
  have hsub : ((range (N k)).filter fun m => S (x k m) < 90008*k) ⊆ L k ∪ M k ∪ U k := by
    intro m hm
    obtain ⟨hr, hbad⟩ := mem_filter.mp hm
    by_contra hb
    have hl : 2*S (x k m % N k) + k ≥ 9*(10000*k) := by
      by_contra! h
      exact hb (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr
        ⟨hr, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (hN k)), h⟩⟩)))))
    have hm' : 2*S (x k m / N k % W k) + k ≥ 9*(4*k) := by
      by_contra! h
      exact hb (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr
        ⟨hr, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (hW k)), h⟩⟩)))))
    have hu : 2*S (x k m / 10^(10000*k+d k) % N k) + k ≥ 9*(10000*k) := by
      by_contra! h
      exact hb (mem_union.mpr (.inr (mem_filter.mpr
        ⟨hr, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (hN k)), h⟩⟩)))
    exact (not_lt_of_ge (S_three_windows _ k (d k) (hd k) hl hm' hu)) hbad
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hcast : (N k : ℝ) = 10^(10000*k) := by simp [N]
  rw [← hcast, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hcard

end Smith


-- ===== SquareLow =====

namespace Smith

open Finset

private theorem mod_same_half {u v n : ℕ} (hn : 0 < n)
    (hs : (u ≡ v [MOD n]) ∨ (u+v ≡ 0 [MOD n]))
    (he : decide (u % n ≤ n/2) = decide (v % n ≤ n/2)) :
    u ≡ v [MOD n] := by
  rcases hs with h | h
  · exact h
  have hh : (u % n ≤ n/2) ↔ (v % n ≤ n/2) := by simpa using he
  have hu := Nat.mod_lt u hn
  have hv := Nat.mod_lt v hn
  have hz : (u % n + v % n) % n = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp h)
  change u % n = v % n
  by_cases hs : u % n + v % n < n
  · rw [Nat.mod_eq_of_lt hs] at hz
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ u % n + v % n),
      Nat.mod_eq_of_lt (by omega : u % n + v % n - n < n)] at hz
    omega

private theorem tenPower (p L R : ℕ) (hp : p ∣ 10) :
    p ^ R ∣ 10 ^ L ∨ L < R := by
  rcases lt_or_ge L R with h | h
  · exact .inr h
  · exact .inl ((pow_dvd_pow_of_dvd hp R).trans (pow_dvd_pow 10 h))

private theorem low_one (p L R c k m n : ℕ) (hp : p.Prime) (ht : p ∣ 10)
    (hp' : p.Coprime 101) (hm : ¬ p^R ∣ m)
    (heq : c * (101^k * m)^2 ≡ c * (101^k * n)^2 [MOD 10^L])
    (hhalf : decide (2*c*10^R*m % p^L ≤ p^L/2) =
             decide (2*c*10^R*n % p^L ≤ p^L/2)) :
    2*c*10^R*m ≡ 2*c*10^R*n [MOD p^L] := by
  have hp0 := hp.pos
  refine mod_same_half (by positivity) ?_ hhalf
  obtain ⟨d, hd⟩ := pow_dvd_pow_of_dvd ht R
  have h := low_prime p L R c k m n hp hp' hm (heq.of_dvd (pow_dvd_pow_of_dvd ht L))
  rw [hd, ← mul_assoc (2*c) (p^R) d, mul_right_comm (2*c*p^R) d m,
    mul_right_comm (2*c*p^R) d n]
  rcases h with h | h
  · exact .inl (h.mul_right d)
  · right
    rw [← add_mul]
    simpa only [zero_mul] using h.mul_right d

private theorem low_discard (N d : ℕ) (hd : 0 < d) (h : d ∣ N) :
    ((range N).filter (fun m => d ∣ m)).card ≤ N/d := by
  have hmap : ((range N).filter (fun m => d ∣ m)).card ≤ (range (N/d)).card := by
    apply card_le_card_of_injOn (fun m => m/d)
    · intro m hm
      obtain ⟨hmn, hdm⟩ := mem_filter.mp hm
      apply mem_range.mpr
      apply (Nat.mul_lt_mul_left hd).mp
      rw [Nat.mul_div_cancel' hdm, Nat.mul_div_cancel' h]
      exact mem_range.mp hmn
    · intro m hm n hn hmn
      have h1 := (mem_filter.mp hm).2
      have h2 := (mem_filter.mp hn).2
      change m / d = n / d at hmn
      exact (Nat.mul_div_cancel' h1).symm.trans
        ((congrArg (d * ·) hmn).trans (Nat.mul_div_cancel' h2))
  simpa using hmap

private theorem low_good (L c R k : ℕ) (hc : 0<c) (B : Finset ℕ) :
    ((range (10^L)).filter (fun m => c * (101^k * m)^2 % 10^L ∈ B ∧
      ¬ 2^R ∣ m ∧ ¬ 5^R ∣ m)).card ≤ (100*c*10^R)*B.card := by
  let a := 2*c*10^R
  have ha : 0 < a := by unfold a; positivity
  let tag (p m : ℕ) := decide (a*m % p^L ≤ p^L / 2)
  let f (m : ℕ) := (c * (101^k * m)^2 % 10^L, tag 2 m, tag 5 m, a*m / 10^L)
  let s := B ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ range a
  refine le_trans (b := s.card) ?_ ?_
  · apply card_le_card_of_injOn f
    · intro m hm
      obtain ⟨hmn, hmb, _, _⟩ := mem_filter.mp hm
      have hq : a*m / 10^L < a :=
        (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^L)).mpr
          ((Nat.mul_lt_mul_left ha).mpr (mem_range.mp hmn))
      simp [s, f, hmb, hq]
    · intro m hm n _ h
      obtain ⟨_, _, h2, h5⟩ := mem_filter.mp hm
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨he, h2e, h5e, hq⟩ := h
      have hu : a*m ≡ a*n [MOD 2^L] :=
        low_one 2 L R c k m n (by decide) (by decide) (by decide) h2 he h2e
      have hv : a*m ≡ a*n [MOD 5^L] :=
        low_one 5 L R c k m n (by decide) (by decide) (by decide) h5 he h5e
      have hu' : a*m % 10^L = a*n % 10^L := by
        change a*m ≡ a*n [MOD 10^L]
        rw [show (10:ℕ)^L = 2^L*5^L by rw [← mul_pow]; rfl]
        apply (Nat.modEq_and_modEq_iff_modEq_mul
          (((by decide : Nat.Coprime 2 5).pow_left L).pow_right L)).mp
        exact ⟨hu, hv⟩
      apply Nat.eq_of_mul_eq_mul_left ha
      calc
        a*m = a*m % 10^L + 10^L*(a*m / 10^L) := (Nat.mod_add_div _ _).symm
        _ = a*n % 10^L + 10^L*(a*n / 10^L) := by rw [hu', hq]
        _ = a*n := Nat.mod_add_div _ _
  · simp only [s, card_product, card_univ, Fintype.card_bool, card_range, a]
    nlinarith [Nat.zero_le (c*10^R*B.card)]

theorem low_count (c R k : ℕ) (hc : 0<c) (hR : 0<R) (hk : R ≤ k) (B : Finset ℕ) :
    ((Finset.range (10^(10000*k))).filter (fun m =>
      c * (101^k * m)^2 % 10^(10000*k) ∈ B)).card ≤
    2*(10^(10000*k)/2^R) + (100*c*10^R)*B.card := by
  let L := 10000*k
  have hL : R ≤ L := by unfold L; omega
  have h2 := low_discard (10^L) (2^R) (by positivity)
    ((tenPower 2 L R (by decide)).resolve_right (not_lt.mpr hL))
  have h5 := low_discard (10^L) (5^R) (by positivity)
    ((tenPower 5 L R (by decide)).resolve_right (not_lt.mpr hL))
  have h5' := h5.trans (Nat.div_le_div_left (Nat.pow_le_pow_left (by decide : 2 ≤ 5) R)
    (by positivity))
  let d (p : ℕ) := (range (10^L)).filter (fun m => p^R ∣ m)
  let g := (range (10^L)).filter (fun m => c * (101^k * m)^2 % 10^L ∈ B ∧
    ¬ 2^R ∣ m ∧ ¬ 5^R ∣ m)
  refine le_trans (b := ((d 2 ∪ d 5) ∪ g).card) (card_le_card ?_) ?_
  · intro m hm
    obtain ⟨hmr, hmb⟩ := mem_filter.mp hm
    by_cases hd2 : 2^R ∣ m
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hmr, hd2⟩))
    by_cases hd5 : 5^R ∣ m
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hmr, hd5⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hmr, hmb, hd2, hd5⟩)
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add h2 h5')) (low_good L c R k hc B))

end Smith


-- ===== SquareCS =====

namespace Smith
open Finset

private theorem block_sum (H W : ℕ) (g : ℕ → ℕ) :
    ∑ m ∈ range (H * W), g m = ∑ a ∈ range H, ∑ b ∈ range W, g (a + H * b) := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ (n := W)]
    rw [sum_add_distrib]
    simp [add_comm]

theorem collision_count (H W C : ℕ) (B : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ b < W, ∀ d < W, b ≠ d →
      ((range H).filter (fun a => f (a+H*b) = f (a+H*d))).card * W ≤ C * H) :
    ((range (H*W)).filter (fun m => f m ∈ B)).card ^ 2 ≤
      B.card * H * ((C+1) * H * W) := by
  by_cases hw : W = 0
  · simp [hw]
  let I (a b y : ℕ) : ℕ := if f (a + H*b) = y then 1 else 0
  let F (x : ℕ × ℕ) := ∑ b ∈ range W, I x.1 b x.2
  let P (b d : ℕ) := ((range H).filter (fun a => f (a+H*b) = f (a+H*d))).card
  have hs : ((range (H*W)).filter (fun m => f m ∈ B)).card =
      ∑ x ∈ range H ×ˢ B, F x := by
    rw [card_filter, block_sum, sum_product]
    apply sum_congr rfl
    intro a _
    unfold F
    rw [sum_comm (s := B)]
    simp [I]
  have hp : ∀ b ∈ range W, (∑ d ∈ range W, P b d) ≤ (C+1)*H := by
    intro b hb
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hw)
    rw [sum_mul]
    calc
      _ ≤ ∑ d ∈ range W, (C*H + if b = d then H*W else 0) := by
        apply sum_le_sum
        intro d hd
        by_cases hbd : b = d
        · subst d
          simp [P]
        · simpa [hbd, P] using h b (mem_range.mp hb) d (mem_range.mp hd) hbd
      _ = _ := by
        rw [sum_add_distrib]
        simp [hb]
        ring
  have hp' (b d : ℕ) : (∑ x ∈ range H ×ˢ B, I x.1 b x.2 * I x.1 d x.2) ≤ P b d := by
    unfold P
    rw [sum_product, card_filter]
    apply sum_le_sum
    intro a _
    simp only [I, ite_mul, one_mul, zero_mul, sum_ite_eq]
    by_cases hbd : f (a+H*b) = f (a+H*d)
    · simp [hbd]; split <;> omega
    · simp [hbd, Ne.symm hbd]
  have he : (∑ x ∈ range H ×ˢ B, F x ^ 2) ≤ (C+1)*H*W := by
    simp only [F, sq, sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _b ∈ range W, (C+1)*H := by
        apply sum_le_sum
        intro b hb
        rw [sum_comm]
        exact le_trans (sum_le_sum fun d _ => hp' b d) (hp b hb)
      _ = _ := by simp [mul_comm]
  rw [hs]
  have ht := sum_mul_sq_le_sq_mul_sq (range H ×ˢ B) (fun _ => (1 : ℕ)) F
  simp only [one_mul, one_pow, sum_const, card_product, card_range, smul_eq_mul, mul_one] at ht
  rw [Nat.mul_comm B.card H]
  exact ht.trans (Nat.mul_le_mul_left _ he)

end Smith

-- ===== PairCount =====
namespace Smith
open Finset

private theorem close_eq (x y t W : ℕ) (ht : 0<t)
    (hm : x % (W/t+1) = y % (W/t+1)) (hl : x*t ≤ y*t+W) : x ≤ y := by
  have h : x ≤ y + W/t := by
    have hz : (x-y)*t ≤ W := by rw [Nat.sub_mul]; omega
    have := (Nat.le_div_iff_mul_le ht).mpr hz
    omega
  by_contra! hh
  have hy : y/(W/t+1) < x/(W/t+1) := by
    by_contra! he
    have := Nat.mul_le_mul_left (W/t+1) he
    have := Nat.mod_add_div y (W/t+1)
    have := Nat.mod_add_div x (W/t+1)
    omega
  have hl' := Nat.mul_le_mul_left (W/t+1) (show y/(W/t+1)+1 ≤ x/(W/t+1) by omega)
  rw [Nat.mul_add, Nat.mul_one] at hl'
  have := Nat.mod_add_div y (W/t+1)
  have := Nat.mod_add_div x (W/t+1)
  omega

theorem remainder_bound (W H t u c : ℕ) (hw : 0<W) (hh : W^2 ∣ H) (ht : 0<t)
    (ht' : t ≤ 2*c*W) (hu : Nat.Coprime u H) :
    ((Finset.range H).filter (fun a => (u*t*a) % (W^2) < W ∨ W^2 ≤ (u*t*a) % (W^2) + W)).card ≤ (100*c)*(H/W) := by
  obtain ⟨n, rfl⟩ := hh
  let X := fun a => u*a % (W^2*n)
  let Y := fun a => X a * t
  have recov (a : ℕ) : (u*t*a) % (W^2) = Y a % (W^2) := by
    change Nat.ModEq (W^2) (u*t*a) (X a*t)
    rw [mul_right_comm u t a]
    exact ((Nat.mod_modEq (u*a) (W^2*n)).symm.of_dvd (dvd_mul_right _ _)).mul_right t
  let code := fun a => (Y a / W^2, decide (Y a % W^2 < W), X a % (W/t+1))
  apply le_trans (b := ((range (n*t)) ×ˢ ((univ : Finset Bool) ×ˢ range (W/t+1))).card)
  · apply Finset.card_le_card_of_injOn code
    · intro a ha
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hx : X a < W^2*n := Nat.mod_lt _ (by omega)
      have hy : Y a / W^2 < n*t := by
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < W^2), mul_comm (n*t), ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hx ht
      exact mem_product.mpr ⟨mem_range.mpr hy, mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos (W/t)))⟩⟩
    · intro a ha b hb he
      obtain ⟨ha',ha''⟩ := mem_filter.mp ha
      obtain ⟨hb',hb''⟩ := mem_filter.mp hb
      rw [recov] at ha'' hb''
      simp only [code, Prod.mk.injEq, decide_eq_decide] at he
      obtain ⟨hq,hs,hm⟩ := he
      have h1 := Nat.mod_add_div (Y a) (W^2)
      have h2 := Nat.mod_add_div (Y b) (W^2)
      rw [hq] at h1
      have hhmod : Y a % (W^2) ≤ Y b % (W^2) + W ∧ Y b % (W^2) ≤ Y a % (W^2) + W := by
        have ma := Nat.mod_lt (Y a) (by positivity : 0<W^2)
        have mb := Nat.mod_lt (Y b) (by positivity : 0<W^2)
        by_cases ha0 : Y a % W^2 < W
        · have hb0 := hs.mp ha0
          exact ⟨ha0.le.trans (Nat.le_add_left _ _), hb0.le.trans (Nat.le_add_left _ _)⟩
        · have hb0 := mt hs.mpr ha0
          omega
      have hxy : X a = X b := by
        apply le_antisymm
        · apply close_eq _ _ t W ht hm
          change Y a ≤ Y b + W
          have := Nat.add_le_add_right hhmod.1 (W^2*(Y b/W^2))
          omega
        · apply close_eq _ _ t W ht hm.symm
          change Y b ≤ Y a + W
          have := Nat.add_le_add_right hhmod.2 (W^2*(Y b/W^2))
          omega
      have h : Nat.ModEq (W^2*n) (u*a) (u*b) := hxy
      have hab : Nat.ModEq (W^2*n) a b := Nat.ModEq.cancel_left_of_coprime hu.symm h
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha'), Nat.mod_eq_of_lt (mem_range.mp hb')] using hab
  · simp only [card_product, card_range, card_univ, Fintype.card_bool]
    have hc : 1 ≤ c := by by_contra! h; have : c = 0 := (by omega); rw [this, mul_zero, zero_mul] at ht'; omega
    have htW := Nat.mul_div_le W t
    have hlow := Nat.mul_le_mul_right W hc
    rw [show W^2*n = W*n*W by ring, Nat.mul_div_cancel _ hw]
    calc
      _ = n*(2*(t*(W/t)+t)) := by ring
      _ ≤ n*(2*(W+2*c*W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add htW ht'))
      _ ≤ n*(2*(c*W+2*c*W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (by simpa using hlow) _))
      _ ≤ _ := by nlinarith [Nat.zero_le (n*c*W)]
end Smith



-- ===== SquarePair =====

namespace Smith

private theorem window_close {x y D W : ℕ} (hD : 0 < D) (hW : 0 < W)
    (h : x / D % W = y / D % W) :
    x % (D*W) < y % (D*W) + D ∧ y % (D*W) < x % (D*W) + D := by
  have dec (n : ℕ) : n % (D*W) = n % D + D*(n/D % W) := by
    have hl := Nat.mod_lt n hD
    have hu := Nat.mul_le_mul_left D (show n/D % W + 1 ≤ W from Nat.mod_lt _ hW)
    rw [mul_add, mul_one] at hu
    have e : n = n % D + D*(n/D % W) + D*W*(n/D/W) := by
      calc
        _ = n % D + D*(n/D) := (Nat.mod_add_div n D).symm
        _ = n % D + D*(n/D % W + W*(n/D/W)) := by rw [Nat.mod_add_div (n/D) W]
        _ = _ := by ring
    nth_rw 1 [e]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [dec x, dec y, h]
  have := Nat.mod_lt x hD
  have := Nat.mod_lt y hD
  omega

private theorem small_shift {x y H W p z : ℕ} (hH : 0 < H) (hW : 0 < W)
    (e : x = y + H*p + H*W*W*z)
    (h : x / (H*W) % W = y / (H*W) % W) :
    p % (W^2) < W ∨ W^2 ≤ p % (W^2) + W := by
  have hc := window_close (Nat.mul_pos hH hW) hW h
  have eq : x % (H*W*W) = (y % (H*W*W) + H*(p % (W^2))) % (H*W*W) := by
    rw [e, Nat.add_mul_mod_self_left]
    have eq' : y + H*p = y + H*(p % W^2) + H*W*W*(p/W^2) := by
      calc
        _ = y + H*(p % W^2 + W^2*(p/W^2)) := by rw [Nat.mod_add_div p (W^2)]
        _ = _ := by ring
    rw [eq', Nat.add_mul_mod_self_left, Nat.mod_add_mod]
  by_contra! hn
  have lo := Nat.mul_le_mul_left H hn.1
  have hi := Nat.mul_le_mul_left H hn.2.le
  rw [mul_add, pow_two W, ← mul_assoc H W W] at hi
  rw [← pow_two W] at hi
  have hy := Nat.mod_lt y (show 0 < H*W*W by positivity)
  by_cases hl : y % (H*W*W) + H*(p % (W^2)) < H*W*W
  · rw [Nat.mod_eq_of_lt hl] at eq
    omega
  · have st : H*W*W ≤ y % (H*W*W) + H*(p % (W^2)) := by omega
    have st2 : y % (H*W*W) + H*(p % (W^2)) - H*W*W < H*W*W := by omega
    rw [Nat.mod_eq_sub_mod st, Nat.mod_eq_of_lt st2] at eq
    omega

private theorem square_shift {W R c v a b d : ℕ} (hw : 0 < W) (hr : 0 < R)
    (h : c * (v * (a + R*W^2*(d+b)))^2 / (R*W^2*W) % W =
      c * (v * (a + R*W^2*d))^2 / (R*W^2*W) % W) :
    (v^2*(2*c*b)*a) % (W^2) < W ∨ W^2 ≤ (v^2*(2*c*b)*a) % (W^2) + W := by
  exact small_shift (by positivity) hw (z := c*v^2*R*(2*d*b+b^2)) (by ring) h


private theorem pair_subset (c k b d : ℕ) (hc : 0<c) (hb : b < 10^(4*k))
    (hd : d < 10^(4*k)) (hne : b ≠ d) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 2*c*10^(4*k) ∧
    ((Finset.range (10^(9996*k))).filter (fun a =>
      c * (101^k * (a+10^(9996*k)*b))^2 / 10^(10000*k) % 10^(4*k) =
      c * (101^k * (a+10^(9996*k)*d))^2 / 10^(10000*k) % 10^(4*k))) ⊆
    ((Finset.range (10^(9996*k))).filter (fun a =>
      ((101^k)^2*t*a) % ((10^(4*k))^2) < 10^(4*k) ∨
      (10^(4*k))^2 ≤ ((101^k)^2*t*a) % ((10^(4*k))^2) + 10^(4*k))) := by
  have hH : (10:ℕ)^(9996*k) = 10^(9988*k)*(10^(4*k))^2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hD : (10:ℕ)^(10000*k) = 10^(9996*k)*10^(4*k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hD, hH]
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨2*c*(d-b), Nat.mul_pos (by positivity) (by omega), Nat.mul_le_mul_left _ (by omega), ?_⟩
    intro a ha
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    apply square_shift (d := b) (R := 10^(9988*k)) (by positivity) (by positivity)
    rw [show b+(d-b) = d by omega]
    exact he.symm
  · refine ⟨2*c*(b-d), Nat.mul_pos (by positivity) (by omega), Nat.mul_le_mul_left _ (by omega), ?_⟩
    intro a ha
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    apply square_shift (d := d) (R := 10^(9988*k)) (by positivity) (by positivity)
    rw [show d+(b-d) = b by omega]
    exact he



theorem pair_count (c k b d : ℕ) (hc : 0<c) (hb : b < 10^(4*k)) (hd : d < 10^(4*k)) (hne : b ≠ d) :
    ((Finset.range (10^(9996*k))).filter (fun a =>
      c * (101^k * (a+10^(9996*k)*b))^2 / 10^(10000*k) % 10^(4*k) =
      c * (101^k * (a+10^(9996*k)*d))^2 / 10^(10000*k) % 10^(4*k))).card ≤
      (100*c)*10^(9992*k) := by
  obtain ⟨t,ht,ht',hs⟩ := pair_subset c k b d hc hb hd hne
  have hh : ((10:ℕ)^(4*k))^2 ∣ 10^(9996*k) := by
    rw [← pow_mul]
    apply pow_dvd_pow
    omega
  have hu : Nat.Coprime ((101^k)^2) (10^(9996*k)) := by
    exact (((show Nat.Coprime 101 10 by decide).pow_left k).pow_left 2).pow_right _
  have hdiv : (10:ℕ)^(9996*k)/10^(4*k) = 10^(9992*k) := by
    rw [show 9996*k = 9992*k + 4*k by omega, pow_add, Nat.mul_div_cancel _ (by positivity)]
  exact (Finset.card_le_card hs).trans (by
    simpa only [hdiv] using remainder_bound _ _ _ _ _ (by positivity) hh ht ht' hu)

end Smith

-- ===== SquareSparse =====

namespace Smith

/-- Almost every square in this dilated family has a large decimal digit sum. -/
theorem S_sparse (c : ℕ) (hc : 0 < c) :
    Filter.Tendsto (fun k : ℕ =>
      (((Finset.range (10^(10000*k))).filter
        (fun m => S (c * (101^k * m)^2) < 90008*k)).card : ℝ) / ((10:ℝ)^(10000*k)))
      Filter.atTop (nhds 0) :=
  square_join low_count pair_count collision_count c hc

end Smith


-- ===== Main =====

namespace Smith

/-- Each of the two requested families has arbitrarily large square roots
after removing the fixed multiplier. -/
theorem powerful_family (D : ℕ) (hD : D = 1 ∨ D = 27) :
    ∀ M : ℕ, ∃ x : ℕ, M < x ∧ F (D*x^2) = S (D*x^2) := by
  have hd : 0 < D := by omega
  obtain ⟨t, ht, hlt, hi⟩ := multipliers
  refine combine D hd t ht ?_ F_sparse ?_
  · exact joint D hD t ht hlt hi (target D t) (fun _ => Nat.mod_lt _ (by decide))
  · intro i
    exact S_sparse (D * t i ^ 2) (Nat.mul_pos hd (pow_pos (ht i).pos 2))

/-- McDaniel's first question in §4 of Powerful k-Smith Numbers (1987). -/
theorem mcdaniel :
    Set.Infinite {n : ℕ | SmithNumber n ∧ Powerful n ∧ IsSquare n} ∧
    Set.Infinite {n : ℕ | SmithNumber n ∧ Powerful n ∧ ¬ IsSquare n} :=
  families powerful_family

theorem prescribed_forms (D : ℕ) (hd : D = 1 ∨ D = 27) :
    Set.Infinite {n : ℕ | SmithNumber n ∧ ∃ x : ℕ, 0 < x ∧ n = D*x^2} :=
  form_infinite hd (powerful_family D hd)

end Smith





