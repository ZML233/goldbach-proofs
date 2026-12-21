import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinateEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MertensHarmonicBands

/- A finite moment estimate for sums of periodic observables. The entire
   argument over integers replaces the averaging over primes in Section 5
   of OpenAI, The additive indecomposability of the primes (2026). -/

namespace E432.Weight
open Finset Real

private lemma sumShift (f : ℕ → ℝ) (m h : ℕ) :
    (∑ x ∈ Ioc 0 m, f x) + ∑ x ∈ Ioc 0 h, f (m+x) =
      ∑ x ∈ Ioc 0 (m+h), f x := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le h), ← add_assoc, ih, Nat.add_succ,
        sum_Ioc_succ_top (Nat.zero_le (m+h))]

private lemma shiftBudget (f : ℕ → ℝ) (hf : ∀ m, |f m| ≤ 1)
    (X h : ℕ) :
    (∑ x ∈ Ioc 0 X, f x) ≤ ∑ x ∈ Ioc 0 X, f (h+x) + 2 * (h : ℝ) := by
  have eq := sumShift f h X
  rw [Nat.add_comm h X, ← sumShift f X h] at eq
  have hdiff : (∑ x ∈ Ioc 0 h, f x) - (∑ x ∈ Ioc 0 h, f (X+x)) ≤ 2 * h := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _x ∈ Ioc 0 h, (2 : ℝ) := by
        apply sum_le_sum
        intro x _
        linarith only [(abs_le.mp (hf x)).2, (abs_le.mp (hf (X+x))).1]
      _ = _ := by simp [Nat.card_Ioc, mul_comm]
  linarith only [eq, hdiff]

private lemma residueLift {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (y : ∀ i, ZMod (p i)) : ∃ r : ℕ, ∀ i, (r : ZMod (p i)) = y i := by
  have hP : 0 < ∏ i, p i := Finset.prod_pos (fun i _ => NeZero.pos (p i))
  let _ : NeZero (∏ i, p i) := ⟨hP.ne'⟩
  let e := ZMod.prodEquivPi p hc
  let z := e.symm y
  refine ⟨z.val, ?_⟩
  intro i
  have hy : e (z.val : ZMod (∏ i, p i)) = y := by
    rw [ZMod.natCast_zmod_val]
    exact e.apply_symm_apply y
  rw [map_natCast] at hy
  exact congrFun hy i

private lemma slotBudget {n d : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (ξ : ∀ i, ZMod (p i) → ℝ)
    (hξ : ∀ i x, |ξ i x| ≤ 1) {P : ℝ}
    (hp : ∀ i, (p i : ℝ) ≤ P)
    (X r : ℕ) (σ : Fin d → Fin n) :
    (∑ m ∈ Ioc 0 X, ∏ j, ξ (σ j) m) ≤
      (∑ m ∈ Ioc 0 X, ∏ j, ξ (σ j) ((r : ZMod (p (σ j))) + m)) + 2 * P ^ d := by
  let q := ∏ j, p (σ j)
  have hq : 0 < q := Finset.prod_pos (fun j _ => NeZero.pos (p (σ j)))
  have qle : (q : ℝ) ≤ P^d := by
    unfold q
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _j : Fin d, P := Finset.prod_le_prod₀ (by intros; positivity)
        (fun j _ => hp (σ j))
      _ = _ := by simp
  let h := r % q
  have hm : (h : ℝ) ≤ P^d :=
    le_trans (Nat.cast_le.mpr (Nat.le_of_lt (Nat.mod_lt r hq))) qle
  let f : ℕ → ℝ := fun m => ∏ j, ξ (σ j) m
  have habs (m : ℕ) : |f m| ≤ 1 := by
    unfold f
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _j : Fin d, (1 : ℝ) :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hξ (σ j) m)
      _ = _ := by simp
  have heq (m : ℕ) : f (h+m) = ∏ j, ξ (σ j) ((r : ZMod (p (σ j))) + m) := by
    apply Finset.prod_congr rfl
    intro j _
    have hd : p (σ j) ∣ q := Finset.dvd_prod_of_mem (fun j => p (σ j)) (mem_univ j)
    have he : (h : ZMod (p (σ j))) = r := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      exact Nat.mod_mod_of_dvd r hd
    rw [Nat.cast_add, he]
  have hh := shiftBudget f habs X h
  simp_rw [heq] at hh
  exact hh.trans (add_le_add_right (by gcongr) _)

private lemma powerExpansion {n : ℕ} (v : Fin n → ℝ) (d : ℕ) :
    (∑ i, v i) ^ d = ∑ σ : Fin d → Fin n, ∏ j, v (σ j) := by
  simpa using Fintype.prod_sum (fun (_j : Fin d) (i : Fin n) => v i)

private lemma translatedBudget {n d : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (ξ : ∀ i, ZMod (p i) → ℝ) (hξ : ∀ i x, |ξ i x| ≤ 1)
    {P : ℝ} (hp : ∀ i, (p i : ℝ) ≤ P) (hn : (n : ℝ) ≤ P)
    (X : ℕ) (y : ∀ i, ZMod (p i)) :
    (∑ m ∈ Ioc 0 X, (∑ i, ξ i m) ^ d) ≤
      (∑ m ∈ Ioc 0 X, (∑ i, ξ i (y i + m)) ^ d) + 2 * P ^ (2*d) := by
  obtain ⟨r, hr⟩ := residueLift p hc y
  have hs := sum_le_sum (s := univ) (fun (σ : Fin d → Fin n) _ => slotBudget p ξ hξ hp X r σ)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hs
  have e : (n : ℝ)^d * (2 * P^d) ≤ 2 * P^(2*d) := by
    have hP := le_trans (Nat.cast_nonneg (α := ℝ) n) hn
    rw [two_mul d, pow_add]
    calc
      _ ≤ P^d * (2 * P^d) := by gcongr
      _ = _ := by ring
  simp_rw [powerExpansion, ← hr]
  rw [sum_comm, sum_comm (s := Ioc 0 X)]
  exact hs.trans (add_le_add_right e _)

private lemma smallExp (u : ℝ) (hu : |u| ≤ 1/2) :
    exp u ≤ 1 + u + 2*u^2 := by
  have hx := (abs_le.mp hu).2
  have h : (1-u)*exp u ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₁
    linarith only [h₁]
  apply le_of_mul_le_mul_left _ (show 0 < 1-u by linarith only [hx])
  exact h.trans (by nlinarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith only [hx])])

private lemma localExp {p : ℕ} [NeZero p] (g : ZMod p → ℝ)
    (hg : ∀ i, |g i| ≤ 1 / 1000000)
    (hs : |∑ i, g i| ≤ 1 / 1000000) (he : ∑ i, g i ^ 2 ≤ 1 / 1000000)
    (u : ℝ) (hu : |u| = 800) :
    (∑ i, exp (u * g i)) ≤ p * exp (3/2 * (p : ℝ)⁻¹) := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hu2 : u^2 = 800^2 := by rw [← sq_abs, hu]
  calc
    _ ≤ ∑ i, (1 + u * g i + (2 * 800^2) * (g i)^2) := by
      apply sum_le_sum
      intro i _
      have hl : |u * g i| ≤ 1 / 2 := by
        rw [abs_mul, hu]
        linarith only [hg i]
      have hb := smallExp (u * g i) hl
      rw [mul_pow, hu2] at hb
      exact hb.trans_eq (by ring)
    _ ≤ (p : ℝ) + 3/2 := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
      have hb := le_abs_self (u * ∑ i, g i)
      rw [abs_mul, hu] at hb
      linarith only [he, hs, hb]
    _ ≤ _ := by
      have h := Real.add_one_le_exp (3/2 * (p : ℝ)⁻¹)
      apply le_trans _ (mul_le_mul_of_nonneg_left h hp.le)
      exact le_of_eq (by field_simp; ring)

private lemma mgf {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (g : ∀ i, ZMod (p i) → ℝ)
    (hg : ∀ i x, |g i x| ≤ 1 / 1000000)
    (hs : ∀ i, |∑ x, g i x| ≤ 1 / 1000000) (he : ∀ i, ∑ x, g i x ^ 2 ≤ 1 / 1000000)
    {L : ℝ} (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L) (u : ℝ) (hu : |u| = 800) (m : ℕ) :
    (∑ y : ∀ i, ZMod (p i), exp (u * ∑ i, g i (y i + m))) ≤
      (Fintype.card (∀ i, ZMod (p i)) : ℝ) * exp (3/2 * L) := by
  let f : ∀ i, ZMod (p i) → ℝ := fun i x => exp (u * g i (x+m))
  have hf (i : Fin n) : (∑ x, f i x) ≤ p i * exp (3/2 * (p i : ℝ)⁻¹) := by
    have h := Equiv.sum_comp (Equiv.addRight (m : ZMod (p i))) (fun x => exp (u * g i x))
    exact h.trans_le (localExp (g i) (hg i) (hs i) (he i) u hu)
  calc
    _ = ∏ i, ∑ x, f i x := by
      rw [Fintype.prod_sum f]
      apply sum_congr rfl
      intro y _
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ i, ((p i : ℝ) * exp (3/2 * (p i : ℝ)⁻¹)) := by
      exact prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => (exp_pos _).le)) (fun i _ => hf i)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, Fintype.card_pi]
      simp only [ZMod.card, Nat.cast_prod]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hH])) (by positivity)

private lemma pointMoment {d : ℕ} (hd : Even d) (hd₀ : 0 < (d : ℝ))
    {t : ℝ} (hdt : (d : ℝ) ≤ 800*t) (x : ℝ) :
    x ^ d ≤ t ^ d * exp (-(d : ℝ)) * (exp (800*x) + exp (-800*x)) := by
  have ht : 0 < t := by linarith only [hdt, hd₀]
  have hx : |x| ≤ t * exp (800*|x|/d - 1) := by
    have h : |x|/t ≤ 800*|x|/d := by
      rw [div_le_div_iff₀ ht hd₀]
      linarith only [mul_le_mul_of_nonneg_right hdt (abs_nonneg x)]
    rw [mul_comm, ← div_le_iff₀ ht]
    exact h.trans (by linarith only [add_one_le_exp (800*|x|/d - 1)])
  rw [← hd.pow_abs x]
  calc
    _ ≤ (t * exp (800*|x|/d - 1))^d := pow_le_pow_left₀ (abs_nonneg _) hx d
    _ = t^d * exp (-(d : ℝ)) * exp (800 * |x|) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← exp_add]
      congr 2
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos h, mul_neg, neg_mul]
        exact le_add_of_nonneg_left (exp_pos _).le

private lemma residueMoment {n d : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (g : ∀ i, ZMod (p i) → ℝ)
    (hg : ∀ i x, |g i x| ≤ 1 / 1000000)
    (hs : ∀ i, |∑ x, g i x| ≤ 1 / 1000000) (he : ∀ i, ∑ x, g i x ^ 2 ≤ 1 / 1000000)
    {L : ℝ} (hL : 10000 ≤ L) (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L)
    (hd : Even d) (hd₁ : 4 * L ≤ (d : ℝ)) (hd₂ : (d : ℝ) ≤ 5 * L) (m : ℕ) :
    (∑ y : ∀ i, ZMod (p i), (∑ i, g i (y i + m)) ^ d) ≤
      (Fintype.card (∀ i, ZMod (p i)) : ℝ) * ((L/150)^d * (2 * exp (-(5/2)*L))) := by
  have hd₀ : 0 < (d : ℝ) := by linarith only [hL, hd₁]
  have hdt : (d : ℝ) ≤ 800 * (L/150) := by linarith only [hL, hd₂]
  have hpos : 0 < L := by linarith only [hL]
  let Y := ∀ i, ZMod (p i)
  let s : Y → ℝ := fun y => ∑ i, g i (y i + m)
  have hmgf (u : ℝ) (hu : |u| = 800) :
      (∑ y : Y, exp (u * s y)) ≤ (Fintype.card Y : ℝ) * exp (3/2 * L) :=
    mgf p g hg hs he hH u hu m
  calc
    _ ≤ ∑ y : Y, (L/150)^d * exp (-(d : ℝ)) * (exp (800*s y)+exp (-800*s y)) :=
      sum_le_sum (fun y _ => pointMoment hd hd₀ hdt (s y))
    _ ≤ (L/150)^d * exp (-(d : ℝ)) *
        (Fintype.card Y * exp (3/2 * L) + Fintype.card Y * exp (3/2 * L)) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hmgf 800 (by norm_num)) (hmgf (-800) (by norm_num))) (by positivity)
    _ = (Fintype.card Y : ℝ) * ((L/150)^d * (2 * exp (-(d : ℝ) + 3/2 * L))) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      have hex : exp (-(d : ℝ) + 3/2*L) ≤ exp (-(5/2)*L) :=
        Real.exp_le_exp.mpr (by linarith only [hd₁])
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hex (by norm_num)) (by positivity)) (by positivity)

private lemma transferredMoment {n d : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (g : ∀ i, ZMod (p i) → ℝ)
    (hg : ∀ i x, |g i x| ≤ 1 / 1000000)
    (hs : ∀ i, |∑ x, g i x| ≤ 1 / 1000000) (he : ∀ i, ∑ x, g i x ^ 2 ≤ 1 / 1000000)
    {L P : ℝ} (hL : 10000 ≤ L) (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L)
    (hp : ∀ i, (p i : ℝ) ≤ P) (hn : (n : ℝ) ≤ P)
    (hd : Even d) (hd₁ : 4 * L ≤ (d : ℝ)) (hd₂ : (d : ℝ) ≤ 5 * L) (X : ℕ) :
    (∑ m ∈ Ioc 0 X, (∑ i, g i m)^d) ≤
      X * ((L/150)^d * (2 * exp (-(5/2)*L))) + 2 * P^(2*d) := by
  let Y := ∀ i, ZMod (p i)
  let W := (L/150)^d * (2 * exp (-(5/2)*L))
  let S := ∑ m ∈ Ioc 0 X, (∑ i, g i m)^d
  let V : ℕ → Y → ℝ := fun m y => (∑ i, g i (y i + m)) ^ d
  have hcount : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hξ (i : Fin n) (x : ZMod (p i)) : |g i x| ≤ 1 :=
    (hg i x).trans (by norm_num)
  have hV (m : ℕ) : (∑ y, V m y) ≤ (Fintype.card Y : ℝ) * W :=
    residueMoment p g hg hs he hL hH hd hd₁ hd₂ m
  apply le_of_mul_le_mul_left _ hcount
  calc
    (Fintype.card Y : ℝ) * S = ∑ _y : Y, S := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ y : Y, ((∑ m ∈ Ioc 0 X, V m y) + 2 * P^(2*d)) :=
      sum_le_sum (fun y _ => translatedBudget p hc g hξ hp hn X y)
    _ ≤ (∑ _m ∈ Ioc 0 X, (Fintype.card Y : ℝ)*W) + ∑ _y : Y, 2 * P^(2*d) := by
      rw [sum_add_distrib, sum_comm]
      exact add_le_add_left (sum_le_sum (fun m _ => hV m)) _
    _ = (Fintype.card Y : ℝ) * (X * W + 2 * P^(2*d)) := by
      rw [sum_const, Nat.card_Ioc, Nat.sub_zero, sum_const, card_univ, nsmul_eq_mul,
        nsmul_eq_mul]
      ring

private lemma periodSmall {L : ℝ} (hL : 10000 ≤ L) {d : ℕ}
    (hd : (d : ℝ) ≤ 5 * L) :
    2 * (exp (exp (9/10*L)))^(2*d) ≤ exp (exp L) * exp (-3 * L) := by
  have hL₀ : 0 < L := by linarith only [hL]
  have h₁ : 25*L ≤ exp (L/10) := by
    have ha : L/20 ≤ exp (L/20) := by linarith only [Real.add_one_le_exp (L/20)]
    calc
      _ ≤ (L/20)^2 := by nlinarith only [mul_nonneg hL₀.le (sub_nonneg.mpr hL)]
      _ ≤ exp (L/20)^2 := pow_le_pow_left₀ (by positivity) ha 2
      _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have he : 25*L * exp (9/10*L) ≤ exp L := by
    have hh := mul_le_mul_of_nonneg_right h₁ (exp_pos (9/10*L)).le
    rwa [← exp_add, show L/10 + 9/10*L = L by ring] at hh
  have hη : 1 ≤ exp (9/10*L) := by linarith only [add_one_le_exp (9/10*L), hL]
  rw [← exp_nat_mul, ← exp_add]
  calc
    _ ≤ exp 1 * exp (((2*d : ℕ) : ℝ) * exp (9/10*L)) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      push_cast
      linarith only [hL, he, mul_le_mul_of_nonneg_left hη hL₀.le,
        mul_le_mul_of_nonneg_right hd (exp_pos (9/10*L)).le]

private lemma distinctCount {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ i, (p i : ℝ) ≤ P) : (n : ℝ) ≤ P := by
  have pos (i : Fin n) : 0 < p i := (Fact.out : (p i).Prime).pos
  let f : Fin n → Fin ⌊P⌋₊ := fun i =>
    ⟨p i - 1, by have h := Nat.le_floor (hp i); have := pos i; omega⟩
  have hi : Function.Injective f := by
    intro i j he
    have he' : p i - 1 = p j - 1 := congrArg Fin.val he
    have p_eq : p i = p j := by have := pos i; have := pos j; omega
    by_contra hne
    have hprim : (p i).Prime := Fact.out
    exact (hprim.coprime_iff_not_dvd.mp (hc hne)) (p_eq ▸ dvd_refl _)
  have hn : n ≤ ⌊P⌋₊ := by simpa using Fintype.card_le_of_injective f hi
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hP)

private lemma tailMoment {n X d : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (g : ∀ i, ZMod (p i) → ℝ) {t : ℝ} (ht : 0 < t) (hd : Even d) :
    (((Ioc 0 X).filter (fun m => t < |∑ i, g i m|)).card : ℝ) * t^d ≤
      ∑ m ∈ Ioc 0 X, (∑ i, g i m)^d := by
  let A := (Ioc 0 X).filter (fun m => t < |∑ i, g i m|)
  calc
    _ = ∑ _m ∈ A, t^d := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ A, (∑ i, g i m)^d := by
      apply sum_le_sum
      intro m hm
      rw [← hd.pow_abs (∑ i, g i m)]
      exact pow_le_pow_left₀ ht.le (mem_filter.mp hm).2.le d
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => hd.pow_nonneg _)

/-- A single interval estimate, using joint translates to transfer the even moment. -/
theorem badCount {n X : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (g : ∀ i, ZMod (p i) → ℝ)
    (hg : ∀ i x, |g i x| ≤ 1 / 1000000)
    (hs : ∀ i, |∑ x, g i x| ≤ 1 / 1000000) (he : ∀ i, ∑ x, g i x ^ 2 ≤ 1 / 1000000)
    (L : ℝ) (hL : 10000 ≤ L) (hX : (X : ℝ) = exp (exp L))
    (hp : ∀ i, (p i : ℝ) ≤ exp (exp (9/10*L)))
    (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L) :
    (((Ioc 0 X).filter (fun m => L/150 < |∑ i, g i m|)).card : ℝ) ≤
      X * (2 * exp (-(5/2)*L) + exp (-3*L)) := by
  let d : ℕ := 2 * ⌈2*L⌉₊
  have hd : Even d := even_two_mul _
  have hd₁ : 4 * L ≤ (d : ℝ) := by
    unfold d
    push_cast
    linarith only [Nat.le_ceil (2*L)]
  have hd₂ : (d : ℝ) ≤ 5 * L := by
    unfold d
    push_cast
    linarith only [hL, Nat.ceil_lt_add_one (show 0 ≤ 2*L by linarith only [hL])]
  have hn := distinctCount p hc (exp_pos _).le hp
  have htail := tailMoment (X := X) p g (show 0 < L/150 by linarith only [hL]) hd
  have hpow : 1 ≤ (L/150)^d := one_le_pow₀ (by linarith only [hL])
  have hper := (periodSmall hL hd₂).trans (le_mul_of_one_le_right
    (show 0 ≤ exp (exp L) * exp (-3*L) by positivity) hpow)
  rw [← hX] at hper
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hpow)
  apply le_trans (htail.trans (transferredMoment p hc g hg hs he hL hH hp hn hd hd₁ hd₂ X))
  apply le_trans (add_le_add_right hper _)
  exact le_of_eq (by ring)

theorem twoBad {L : ℝ} (hL : 10000 ≤ L) :
    2 * (2 * exp (-(5/2)*L) + exp (-3*L)) ≤ exp (-2*L) := by
  have he : 6 ≤ exp (L/2) := by linarith only [hL, Real.add_one_le_exp (L/2)]
  have ht : exp (-3*L) ≤ exp (-(5/2)*L) := exp_le_exp.mpr (by linarith only [hL])
  calc
    _ ≤ 6 * exp (-(5/2)*L) := by linarith only [ht]
    _ ≤ exp (L/2) * exp (-(5/2)*L) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end E432.Weight

/- The spectral application uses the finite polynomial, sparse kernel and
   local energy theorems in the public OAI.Ostmann library. -/

namespace E432.Weight
open OAI.Ostmann Finset Real

private lemma realLower (x : ℝ) (hx : |x| ≤ 1 / 2) : exp (x - 2*x^2) ≤ 1+x := by
  have hp : 0 ≤ 1+x := by linarith only [(abs_le.mp hx).1]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x+2*x^2)) hp
  apply le_of_mul_le_mul_right _ (exp_pos (-x+2*x^2))
  rw [← exp_add, show x-2*x^2+(-x+2*x^2)=0 by ring, exp_zero]
  apply le_trans _ h
  have hh : 0 ≤ 1+2*x := by linarith only [(abs_le.mp hx).1]
  nlinarith only [mul_nonneg hh (sq_nonneg x)]

private lemma productLower {n : ℕ} (b : Fin n → ℝ) (L : ℝ)
    (hb : ∀ i, |b i| ≤ 1/2) (hs : |∑ i, b i| ≤ L/150)
    (hq : ∑ i, (b i)^2 ≤ L/150) :
    exp (-L/25) ≤ (∏ i, (1+b i))^2 := by
  have h : exp (∑ i, (b i - 2 * b i ^ 2)) ≤ ∏ i, (1 + b i) := by
    rw [exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => realLower (b i) (hb i))
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h 2)
  rw [sq, ← exp_add, exp_le_exp, sum_sub_distrib, ← mul_sum]
  linarith only [(abs_le.mp hs).1, hq]

private lemma factorUpper (u : ℂ) (x : ℝ) :
    ‖1 + u * (x : ℂ)‖^2 ≤ exp (2 * u.re * x + ‖u‖^2 * x^2) := by
  apply le_trans _ (Real.add_one_le_exp _)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  exact le_of_eq (by ring)

private lemma productUpper {n : ℕ} (b : Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hs : |∑ i, b i| ≤ L/150) (hq : ∑ i, (b i)^2 ≤ L/150)
    (u : ℂ) (hu : ‖u‖ = 103/100) :
    ‖∏ i, (1 + u * (b i : ℂ))‖ ^ 2 ≤ exp (6*L) := by
  calc
    _ ≤ ∏ i, exp (2 * u.re * b i + ‖u‖^2 * b i ^ 2) := by
      rw [norm_prod, ← prod_pow]
      exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => factorUpper u (b i))
    _ ≤ _ := by
      rw [← exp_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hu, exp_le_exp]
      have hmul : u.re * ∑ i, b i ≤ (103/100) * (L/150) := by
        apply le_trans (le_abs_self _)
        rw [abs_mul]
        exact mul_le_mul ((Complex.abs_re_le_norm u).trans_eq hu) hs (abs_nonneg _) (by norm_num)
      linarith only [hL, hmul, hq]

private lemma squareApprox {n : ℕ} (b : Fin n → ℝ) (L : ℝ) (K : ℕ)
    (hL : 1 ≤ L) (hK : 1000*L ≤ K)
    (hs : |∑ i, b i| ≤ L/150) (hq : ∑ i, (b i)^2 ≤ L/150) :
    ‖((∏ i, (1 + b i))^2 : ℝ) - (elementaryTruncation (fun i => (b i : ℂ)) K)^2‖ ≤
      exp (-5*L) := by
  let z : Fin n → ℂ := fun i => b i
  let c : ℕ → ℕ → ℂ := fun i j => elementaryCoefficient z i * elementaryCoefficient z j
  have hmax (u v : ℂ) (hu : ‖u‖ = 103/100) (hv : ‖v‖ = 103/100) :
      ‖finitePolynomial₂ c (n+1) u v‖ ≤ exp (6*L) := by
    unfold c
    rw [elementaryCoefficient_product, norm_mul]
    have h₁ := productUpper b L (by linarith only [hL]) hs hq u hu
    have h₂ := productUpper b L (by linarith only [hL]) hs hq v hv
    unfold z
    nlinarith only [h₁,h₂, sq_nonneg
      (‖∏ i, (1 + u * (b i : ℂ))‖ - ‖∏ i, (1 + v * (b i : ℂ))‖)]
  have ha := finitePolynomial₂_truncation_error c (103/100) (exp (6*L))
    (by norm_num) (exp_pos _).le hmax K
  rw [show (103/100 : ℝ)⁻¹ = 100/103 by norm_num] at ha
  have hk := ha.trans (sparse_truncation_error_rate L L K hL le_rfl hK)
  unfold c at hk
  rw [elementaryCoefficient_product, elementaryTruncation_square] at hk
  simpa only [z, one_mul, Complex.ofReal_pow, Complex.ofReal_prod, Complex.ofReal_add,
    Complex.ofReal_one, ← sq] using hk

private lemma startMargin (L : ℝ) (hL : 10000 ≤ L) :
    exp (-L/20) + exp (-5*L) ≤ exp (-L/25) := by
  have hc : exp (-5*L) ≤ exp (-L/20) :=
    exp_le_exp.mpr (by linarith only [hL])
  calc
    _ ≤ 2 * exp (-L/20) := by linarith only [hc]
    _ ≤ exp (L/100) * exp (-L/20) :=
      mul_le_mul_of_nonneg_right (by linarith only [hL, add_one_le_exp (L/100)]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private noncomputable def kernelValue {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (x : ZMod p) : ℝ :=
  (localSparseKernel (largeTransformSpectrum (normalizedResidueTransform S)) x).re

private lemma kernelCast {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (x : ZMod p) : (kernelValue S x : ℂ) =
      localSparseKernel (largeTransformSpectrum (normalizedResidueTransform S)) x := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  · exact (Complex.ofReal_im _).trans (localSparseKernel_spectrum_real S x).symm

private lemma kernelEstimates {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (hS : S.Nonempty) (hSp : S.card < p) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1 / 1000000)
    (hL1 : (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform S b‖ ≤ ε ^ 2) :
    (∀ x, |kernelValue S x| ≤ 1 / 1000000) ∧ (∑ x, kernelValue S x) = 0 ∧
      (∑ x, kernelValue S x ^ 2) ≤ 1 / 1000000 := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let E := largeTransformSpectrum (normalizedResidueTransform S)
  have hl : (∑ b, ‖normalizedResidueTransform S b‖) ≤ ε ^ 2 * p := by
    rw [mul_comm (ε ^ 2)]
    exact (inv_mul_le_iff₀ hp).mp hL1
  have he : (E.card : ℝ) ≤ ε^2 * p :=
    (largeTransformSpectrum_bounds _ _ hl (normalizedResidueTransform_energy S hS hSp)).1
  have hE : (E.card : ℝ) / p ≤ 1/1000000 :=
    ((div_le_iff₀ hp).mpr he).trans (by nlinarith only [hε₁, hε])
  have hnorm (x : ZMod p) :
      |kernelValue S x| = ‖sparseAdditiveKernel E (17/20) x‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, kernelCast]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hnorm]
    apply le_trans (sparseAdditiveKernel_norm_le E (17/20) (by norm_num) x)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [hE]
  · have hz := largeTransformSpectrum_zero_not_mem _ (normalizedResidueTransform_zero S)
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, kernelCast, Complex.ofReal_zero]
    exact sparseAdditiveKernel_sum E hz (17/20)
  · calc
      _ = ∑ x, ‖sparseAdditiveKernel E (17/20) x‖^2 := by
        apply sum_congr rfl
        intro x _
        rw [← hnorm, sq_abs]
      _ ≤ _ := by
        rw [sparseAdditiveKernel_total_energy, mul_div_assoc]
        linarith only [hE]

private lemma goodWeight {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (S : ∀ i, Finset (ZMod (p i))) (m : ℕ)
    (L : ℝ) (hL : 10000 ≤ L) (K : ℕ) (hK : 1000*L ≤ K)
    (hb : ∀ i, |kernelValue (S i) m| ≤ 1/1000000)
    (hs : |∑ i, kernelValue (S i) m| ≤ L/150)
    (hq : (∑ i, kernelValue (S i) m ^ 2) ≤ L/150) :
    exp (-L/20) ≤ sparseSubsetWeight p S K (fun i => (m : ZMod (p i))) := by
  let b := fun i => kernelValue (S i) m
  have hl := productLower b L (fun i => (hb i).trans (by norm_num)) hs hq
  have hk := squareApprox b L K (by linarith only [hL]) hK hs hq
  have he : (elementaryTruncation (fun i => (b i : ℂ)) K)^2 =
      (sparseSubsetWeight p S K (fun i => (m : ZMod (p i))) : ℂ) := by
    rw [sparseSubsetWeight_complex]
    simp only [b, kernelCast]
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hk
  linarith only [hl, (abs_le.mp hk).2, startMargin L hL]

end E432.Weight

namespace E432
open OAI.Ostmann Finset Real Weight

theorem weight_exceptional {n X : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (hS : ∀ i, (S i).Nonempty)
    (hSp : ∀ i, (S i).card < p i)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 1000000)
    (hL1 : ∀ i, (p i : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (S i) b‖ ≤ ε ^ 2)
    (L : ℝ) (hL : 10000 ≤ L) (hX : (X : ℝ) = Real.exp (Real.exp L))
    (hp : ∀ i, p i ∈ logLogPrimeBand L)
    (hH : (∑ i, (p i : ℝ)⁻¹) ≤ L) (K : ℕ) (hK : 1000 * L ≤ K) :
    (((Finset.Ioc 0 X).filter (fun m =>
      sparseSubsetWeight p S K (fun i => (m : ZMod (p i))) < Real.exp (-L/20))).card : ℝ) ≤
      X * Real.exp (-2*L) := by
  let ξ : ∀ i, ZMod (p i) → ℝ := fun i => kernelValue (S i)
  let ψ : ∀ i, ZMod (p i) → ℝ := fun i x => ξ i x ^ 2
  have estimates (i : Fin n) :
      (∀ x, |ξ i x| ≤ 1 / 1000000) ∧ (∑ x, ξ i x) = 0 ∧
        (∑ x, ξ i x ^ 2) ≤ 1 / 1000000 :=
    kernelEstimates (S i) (hS i) (hSp i) hε hε1 (hL1 i)
  have hp' (i : Fin n) : (p i : ℝ) ≤ exp (exp (9/10*L)) := by
    have hpos : 0 < (p i : ℝ) := Nat.cast_pos.mpr (Fact.out : (p i).Prime).pos
    exact (Real.log_le_iff_le_exp hpos).mp (logLogPrimeBand_mem (hp i)).2.2
  have ξbd := badCount p hc ξ (fun i => (estimates i).1)
    (fun i => by rw [(estimates i).2.1]; norm_num) (fun i => (estimates i).2.2) L hL hX hp' hH
  have hψ (i : Fin n) (x : ZMod (p i)) : |ψ i x| ≤ 1 / 1000000 := by
    dsimp [ψ]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((estimates i).1 x) 2).trans (by norm_num)
  have hψs (i : Fin n) : |∑ x, ψ i x| ≤ 1 / 1000000 := by
    rw [abs_of_nonneg (sum_nonneg (fun x _ => sq_nonneg (ξ i x)))]
    exact (estimates i).2.2
  have hψe (i : Fin n) : ∑ x, ψ i x ^ 2 ≤ 1 / 1000000 := by
    apply le_trans _ (estimates i).2.2
    apply sum_le_sum
    intro x _
    have hle := (le_abs_self (ψ i x)).trans (hψ i x)
    change (ψ i x)^2 ≤ ψ i x
    nlinarith only [hle, (show 0 ≤ ψ i x from sq_nonneg _)]
  have ψbd := badCount p hc ψ hψ hψs hψe L hL hX hp' hH
  let Bad (g : ∀ i, ZMod (p i) → ℝ) :=
    (Ioc 0 X).filter (fun m => L/150 < |∑ i, g i m|)
  have hsub : ((Ioc 0 X).filter (fun m =>
      sparseSubsetWeight p S K (fun i => (m : ZMod (p i))) < Real.exp (-L/20))) ⊆
        Bad ξ ∪ Bad ψ := by
    intro m hm
    obtain ⟨hmem, hfail⟩ := mem_filter.mp hm
    by_cases hs : L/150 < |∑ i, ξ i m|
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hmem, hs⟩))
    by_cases hq : L/150 < |∑ i, ψ i m|
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hmem, hq⟩))
    exact (hfail.not_ge (goodWeight p S m L hL K hK (fun i => (estimates i).1 m)
      (le_of_not_gt hs) ((le_abs_self (∑ i, ψ i m)).trans (le_of_not_gt hq)))).elim
  calc
    _ ≤ (↑(Bad ξ).card : ℝ) + (↑(Bad ψ).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := by
      apply (add_le_add ξbd ψbd).trans
      rw [← mul_add, ← two_mul]
      exact mul_le_mul_of_nonneg_left (twoBad hL) (Nat.cast_nonneg _)

end E432
