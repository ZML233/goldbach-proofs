import Mathlib
import Conjectures.BenGreen.U4Sumset.Defs

namespace Conjectures.BenGreen.U4Sumset

open scoped Classical
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Indexed
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge (card_linear_fiber_le)

noncomputable section

-- Sections 23–24. Adapt the minimizer argument of U4Cubic.MiddleFit to the book.
variable {α β : Type} {s : Finset α}

private lemma avg_mono {f g : α → ℝ} (h : ∀ x ∈ s, f x ≤ g x) :
    avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private lemma avg_const (hs : s.Nonempty) (c : ℝ) :
    avg s (fun _ => c) = c := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [avg, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h]

private lemma le_avg (hs : s.Nonempty) {c : ℝ} {f : α → ℝ}
    (h : ∀ x ∈ s, c ≤ f x) : c ≤ avg s f :=
  (avg_const hs c).symm.le.trans (avg_mono h)

private lemma avg_add (s : Finset α) (f g : α → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by
  simp only [avg, sum_add_distrib, add_div]

private lemma avg_swap (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    avg s (fun x => avg t (f x)) = avg t (fun y => avg s (fun x => f x y)) := by
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]

private lemma avg_double (s : Finset α) (f : α → ℝ) :
    avg s (fun x => 2 * f x) = 2 * avg s f := by
  simp only [two_mul, avg_add]

variable {p n : ℕ} [Fact p.Prime]

private lemma rk_add (A B : Mat p n) : rk (A + B) ≤ rk A + rk B := by
  unfold rk
  exact_mod_cast (Submodule.finrank_mono (LinearMap.range_add_le A B)).trans
    (finrank_sup_le_add _ _)

private lemma rk_flip (A B : Mat p n) : rk (A - B) = rk (B - A) := by
  unfold rk
  rw [← LinearMap.range_neg (A - B), neg_sub]

private lemma rank_linear (hp : 5 ≤ p) {K : ℝ} (hK : rankBound K)
    (U : Submodule (ZMod p) (V p n)) (C : U → Mat p n) :
    ∃ L : Family p n,
      avg univ (fun v : U => rk (C v - L v)) ≤
        K * avg univ (fun v : U => avg univ (fun w : U =>
          rk (C v + C w - C (v + w)))) := by
  obtain ⟨l, hl⟩ := hK p hp n n U (fun v => LinearMap.toMatrix' (C v))
  let l₀ : U →ₗ[ZMod p] Mat p n :=
    Matrix.toLin'.toLinearMap.comp (l.toZModLinearMap p)
  obtain ⟨L, hL⟩ := l₀.exists_extend
  have he (v : U) : L v = Matrix.toLin' (l v) :=
    DFunLike.congr_fun hL v
  refine ⟨L, ?_⟩
  have hr (X : Mat p n) : rk X = ((LinearMap.toMatrix' X).rank : ℝ) := by
    rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', rk]
  have hc : (0 : ℝ) < Fintype.card U := by positivity
  simp only [avg, card_univ, ← sum_div, ← mul_div_assoc]
  rw [div_le_div_iff_of_pos_right hc, le_div_iff₀ hc, mul_comm]
  simp only [hr, he, map_sub, map_add, LinearMap.toMatrix'_toLin']
  exact hl

section Representatives

variable {ι : Type} (A : ι → Mat p n)

private def rankCost (s : Finset ι) (B : Mat p n) : ℝ :=
  avg s fun i => rk (A i - B)

private def repDefect (s t u : Finset ι) : ℝ :=
  avg s fun i => avg t fun j => avg u fun k => rk (A i + A j - A k)

private lemma minimizer (s : Finset ι) :
    ∃ B : Mat p n, ∀ D, rankCost A s B ≤ rankCost A s D := by
  let : Fintype (Mat p n) :=
    Fintype.ofEquiv (Matrix (Fin n) (Fin n) (ZMod p)) Matrix.toLin'.toEquiv
  obtain ⟨B, _, h⟩ := univ.exists_min_image (rankCost A s) univ_nonempty
  exact ⟨B, fun D => h D (mem_univ _)⟩

private lemma min_le_defect {s t u : Finset ι} {B : Mat p n}
    (h : ∀ D, rankCost A s B ≤ rankCost A s D) (ht : t.Nonempty) (hu : u.Nonempty) :
    rankCost A s B ≤ repDefect A s t u := by
  unfold repDefect
  rw [avg_swap s t]
  refine le_avg ht fun j _ => ?_
  rw [avg_swap s u]
  refine le_avg hu fun k _ => ?_
  refine (h (A k - A j)).trans (avg_mono fun i _ => ?_)
  exact le_of_eq (congrArg rk (by abel))

private lemma rk_defect (B C D X Y Z : Mat p n) :
    rk (B + C - D) ≤
      rk (X - B) + rk (Y - C) + rk (Z - D) + rk (X + Y - Z) := by
  rw [rk_flip X B, rk_flip Y C]
  calc
    _ = rk (B - X + (C - Y) + (Z - D) + (X + Y - Z)) := by congr 1; abel
    _ ≤ _ := (rk_add _ _).trans (add_le_add_left
      ((rk_add _ _).trans (add_le_add_left (rk_add _ _) _)) _)

private lemma defect_bound {s t u : Finset ι} (hs : s.Nonempty)
    (ht : t.Nonempty) (hu : u.Nonempty) (B C D : Mat p n) :
    rk (B + C - D) ≤
      rankCost A s B + rankCost A t C + rankCost A u D + repDefect A s t u := by
  have h := le_avg hs (f := fun i => avg t fun j => avg u fun k =>
      rk (A i - B) + rk (A j - C) + rk (A k - D) + rk (A i + A j - A k))
    (fun i _ => le_avg ht fun j _ => le_avg hu fun k _ =>
      rk_defect B C D (A i) (A j) (A k))
  simp only [avg_add, avg_const hu, avg_const ht, avg_const hs] at h
  exact h

private lemma avg_pair [AddCommGroup α] [Fintype α] (e : α → ℝ) (d : α → α → ℝ) :
    avg univ (fun v => avg univ (fun w =>
      e v + e w + e (v + w) + d v w)) =
      3 * avg univ e + avg univ (fun v => avg univ (d v)) := by
  have h (v : α) : avg univ (fun w => e (v + w)) = avg univ e :=
    congrArg (fun a : ℝ => a / (univ : Finset α).card)
      (Equiv.sum_comp (Equiv.addLeft v) e)
  simp only [avg_add, h, avg_const univ_nonempty]
  ring

private lemma rankCost_triangle (s : Finset ι) (hs : s.Nonempty) (B C : Mat p n) :
    rankCost A s C ≤ rankCost A s B + rk (B - C) := by
  unfold rankCost
  conv_rhs => rhs; rw [← avg_const hs (rk (B - C))]
  rw [← avg_add]
  refine avg_mono fun i _ => ?_
  exact (congrArg rk (show A i - C = A i - B + (B - C) by abel)).le.trans (rk_add _ _)

-- Pass from the sample of representatives to a single linear family.
private lemma fit_linear (hp : 5 ≤ p) {K b : ℝ} (hK : 0 < K) (hr : rankBound K)
    (U : Submodule (ZMod p) (V p n)) (r : U → Finset ι)
    (full : ∀ v, (r v).Nonempty)
    (triple : avg univ (fun v => avg univ (fun w =>
      repDefect A (r v) (r w) (r (v + w)))) ≤ 10 * b) :
    ∃ L : Family p n, avg univ (fun v : U => rankCost A (r v) (L v)) ≤
      (10 + 40 * K) * b := by
  choose C hC using fun v => minimizer A (r v)
  let e := fun v => rankCost A (r v) (C v)
  let d := fun v w => repDefect A (r v) (r w) (r (v + w))
  have h₁ : avg univ e ≤ 10 * b := by
    refine le_trans (avg_mono ?_) triple
    intro v _
    exact le_avg univ_nonempty fun w _ =>
      min_le_defect A (hC v) (full w) (full (v + w))
  have h₂ : avg univ (fun v => avg univ (fun w =>
      rk (C v + C w - C (v + w)))) ≤ 40 * b := by
    refine le_trans ?_ ((avg_pair e d).le.trans ?_)
    · exact avg_mono fun v _ => avg_mono fun w _ =>
        defect_bound A (full v) (full w) (full (v + w)) _ _ _
    · change avg univ (fun v => avg univ (d v)) ≤ 10 * b at triple
      linarith
  obtain ⟨L, hL⟩ := rank_linear hp hr U C
  refine ⟨L, ?_⟩
  calc
    _ ≤ avg univ (fun v => e v + rk (C v - L v)) :=
      avg_mono fun v _ => rankCost_triangle A _ (full v) _ _
    _ ≤ 10 * b + K * (40 * b) := by
      rw [avg_add]
      exact add_le_add h₁ (hL.trans (mul_le_mul_of_nonneg_left h₂ hK.le))
    _ = _ := by ring

end Representatives

variable {f : V p n → ℂ} {a d b w : ℝ} {P : Packet f d a}

-- Section 25. The same representative must pay for rank and support.
private lemma full_reps (B : Book P b) {h : V p n} (hh : h ∈ P.H)
    (x : B.U h) : (B.r h x).Nonempty := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (Real.rpow_pos_of_pos hp0 (-b)) B.pos).trans_le
      (B.many h hh x x.property)))

private lemma choose_rep (B : Book P b) {h : V p n} (hh : h ∈ P.H)
    (Λ : Family p n) (x : B.U h) :
    ∃ i ∈ B.r h x,
      2 * loss p n (support B x i) + rk (B.A i - Λ x) ≤
        2 * avg (B.r h x) (fun j => loss p n (support B x j)) +
          rankCost B.A (B.r h x) (Λ x) := by
  let cost := fun i => 2 * loss p n (support B x i) + rk (B.A i - Λ x)
  have hs := full_reps B hh x
  obtain ⟨i, hi, hmin⟩ := (B.r h x).exists_min_image cost hs
  refine ⟨i, hi, (le_avg hs hmin).trans_eq ?_⟩
  unfold cost rankCost
  rw [avg_add, avg_double]

private lemma mean_rep_cost (hp : 5 ≤ p) {K : ℝ} (hK : 0 < K) (hr : rankBound K)
    (B : Book P b) {h : V p n} (hs : Selected B h) :
    ∃ (Λ : Family p n) (u : B.U h → B.I), (∀ x : B.U h, u x ∈ B.r h x) ∧
      avg univ (fun x : B.U h =>
        2 * loss p n (support B x (u x)) + rk (B.A (u x) - Λ x)) ≤
          (30 + 40 * K) * b := by
  obtain ⟨hh, hloss, htriple⟩ := hs
  obtain ⟨Λ, hΛ⟩ := fit_linear B.A hp hK hr (B.U h)
    (fun x => B.r h x) (full_reps B hh) htriple
  choose u hu hcost using choose_rep B hh Λ
  refine ⟨Λ, u, hu, ?_⟩
  refine (avg_mono (s := univ) (fun x _ => hcost x)).trans ?_
  rw [avg_add, avg_double]
  linarith only [hloss, hΛ]

-- Section 26. Count equal-error pairs as in U4Indexed.Recovery.
private lemma card_space (p n : ℕ) [Fact p.Prime] :
    ((univ : Finset (V p n)).card : ℝ) = (p : ℝ) ^ n := by
  simp [V, ZMod.card]

private def paired (K : Finset (V p n)) (D : Mat p n) (z v : V p n) : Prop :=
  z ∈ K ∧ v ∈ K ∧ D v = D z

private lemma equal_error_pairs (K : Finset (V p n)) (D : Mat p n) :
    (K.card : ℝ) ^ 2 * (p : ℝ) ^ (-rk D) ≤
      ∑ z, ∑ v, if paired K D z v then (1 : ℝ) else 0 := by
  let g := D.rangeRestrict
  let m := fun y : LinearMap.range D =>
    ((K.filter fun v => g v = y).card : ℝ)
  have hsum : ∑ y, m y = K.card := by
    simpa only [m, sum_const, nsmul_eq_mul, mul_one] using
      sum_fiberwise K g (fun _ => (1 : ℝ))
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hc : (Fintype.card (LinearMap.range D) : ℝ) = (p : ℝ) ^ rk D := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.range D),
      ZMod.card, Nat.cast_pow, rk, Real.rpow_natCast]
  have hcs := sum_mul_sq_le_sq_mul_sq univ m (fun _ => (1 : ℝ))
  simp only [mul_one, hsum, one_pow, sum_const, nsmul_eq_mul, card_univ, hc] at hcs
  calc
    _ ≤ ∑ y, (m y) ^ 2 := by
      rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact hcs
    _ = ∑ z ∈ K, m (g z) := by
      simpa only [sum_const, nsmul_eq_mul, m, sq] using sum_fiberwise' K g m
    _ = _ := by
      rw [← sum_ite_mem_eq K (fun z => m (g z))]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ K
      · rw [ite_eq_left hz, sum_boole]
        have he (v : V p n) : g v = g z ↔ D v = D z := Subtype.ext_iff
        unfold m
        congr 2
        ext v
        simp only [mem_filter, mem_univ, true_and, paired, hz, he]
      · simp [paired, hz]

private lemma scaled_pairs (hp : 5 ≤ p) (K : Finset (V p n)) (hK : K.Nonempty)
    (D : Mat p n) :
    (p : ℝ) ^ (-(2 * loss p n K) - rk D) * ((p : ℝ) ^ n) ^ 2 ≤
      ∑ z, ∑ v, if paired K D z v then (1 : ℝ) else 0 := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hk : (0 : ℝ) < K.card := Nat.cast_pos.mpr hK.card_pos
  refine le_trans (le_of_eq ?_) (equal_error_pairs K D)
  rw [sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_neg hp0.le,
    mul_comm (2 : ℝ), Real.rpow_mul hp0.le, Real.rpow_two, loss,
    Real.rpow_logb hp0 hp1.ne' (by positivity), ← inv_pow, inv_div,
    div_pow, mul_right_comm, div_mul_cancel₀ _ (by positivity)]

-- Jensen gives the pair count on U. Its relative size costs one further b.
private lemma many_pairs_subspace (hp : 5 ≤ p)
    (U : Submodule (ZMod p) (V p n))
    (hU : (p : ℝ) ^ (-b) * (p : ℝ) ^ n ≤ Fintype.card U)
    (S : U → Finset (V p n)) (hS : ∀ x, (S x).Nonempty)
    (D : U → Mat p n) {c : ℝ}
    (hc : avg univ (fun x => 2 * loss p n (S x) + rk (D x)) ≤ c)
    (hw : c + b ≤ w) :
    (p : ℝ) ^ (-w) * ((p : ℝ) ^ n) ^ 3 ≤
      ∑ x, ∑ z, ∑ v, if paired (S x) (D x) z v then (1 : ℝ) else 0 := by
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  let t := fun x => -(2 * loss p n (S x)) - rk (D x)
  have ht : -c ≤ avg univ t := by
    simpa only [avg, t, ← neg_add', sum_neg_distrib, neg_div] using neg_le_neg hc
  have hj := (Real.rpow_le_rpow_of_exponent_le hp1 ht).trans
    (mean_pow univ_nonempty t hp0)
  rw [avg, card_univ, le_div_iff₀ (by positivity)] at hj
  have hsum : (p : ℝ) ^ (-w) * (p : ℝ) ^ n ≤ ∑ x, (p : ℝ) ^ t x := by
    calc
      _ ≤ (p : ℝ) ^ (-c + -b) * (p : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hw])) (by positivity)
      _ ≤ _ := by
        rw [Real.rpow_add hp0, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hU (by positivity)).trans hj
  rw [pow_succ, mul_comm (((p : ℝ) ^ n) ^ 2), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hsum (sq_nonneg _)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun x _ => scaled_pairs hp _ (hS x) (D x)

-- Section 27. Flip the fitted family and count the possible residual values.
variable {U : Submodule (ZMod p) (V p n)}

private def success (B : Book P b) (Λ : Family p n) (u : U → B.I)
    (x : U) (z v : V p n) : Prop :=
  paired (support B x (u x)) (B.A (u x) - Λ x) z v

private def residual (M : V p n → Mat p n) (L : Family p n) (z v : V p n) :=
  M v - M z - L (v - z)

private lemma residual_identity (B : Book P b) (Λ : Family p n)
    (x z v : V p n) (i : B.I) (hz : z ∈ support B x i) (hv : v ∈ support B x i)
    (he : (B.A i - Λ x) v = (B.A i - Λ x) z) :
    residual P.M Λ.flip z v x =
      (B.L z x - P.M z x) - (B.L v x - P.M v x) := by
  obtain ⟨hzH, hiz⟩ := mem_filter.mp hz
  obtain ⟨hvH, hiv⟩ := mem_filter.mp hv
  rw [← B.eqn z hzH x i hiz, ← B.eqn v hvH x i hiv]
  simp only [residual, LinearMap.sub_apply, LinearMap.flip_apply, map_sub]
  rw [← sub_eq_zero]
  calc
    _ = (B.A i - Λ x) v - (B.A i - Λ x) z := by
      simp only [LinearMap.sub_apply]
      abel
    _ = 0 := sub_eq_zero.mpr he

-- Count each fiber in the ambient space, even when U is a proper subspace.
private lemma pair_upper (B : Book P b) (Λ : Family p n) (u : U → B.I)
    (z v : V p n) (hz : z ∈ P.H) (hv : v ∈ P.H) :
    (∑ x, if success B Λ u x z v then (1 : ℝ) else 0) ≤
      (p : ℝ) ^ n * (p : ℝ) ^ (2 * b - rk (residual P.M Λ.flip z v)) := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let R := residual P.M Λ.flip z v
  let F := univ.filter fun x => success B Λ u x z v
  let offsets := ((B.E z) ×ˢ (B.E v)).image fun e => e.1 - e.2
  have hW : (offsets.card : ℝ) ≤ (p : ℝ) ^ (2 * b) := by
    unfold offsets
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product, Nat.cast_mul, two_mul, Real.rpow_add hp0]
    exact mul_le_mul (B.size z hz) (B.size v hv) (by positivity) (by positivity)
  have hF : ∀ x ∈ F, R x ∈ offsets := by
    intro x hx
    obtain ⟨hzs, hvs, he⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨(B.L z x - P.M z x, B.L v x - P.M v x),
      mem_product.mpr ⟨B.mem z hz x (u x) (mem_filter.mp hzs).2,
        B.mem v hv x (u x) (mem_filter.mp hvs).2⟩,
      (residual_identity B Λ x z v (u x) hzs hvs he).symm⟩
  calc
    _ = (F.card : ℝ) := sum_boole _ _
    _ = ∑ y ∈ offsets, ((F.filter fun x : U => R x = y).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise (f := fun x : U => R x) hF
    _ ≤ ∑ _y ∈ offsets, (p : ℝ) ^ n * (p : ℝ) ^ (-rk R) := by
      refine sum_le_sum fun y _ => ?_
      refine le_trans ?_ (card_linear_fiber_le R y)
      refine Nat.cast_le.mpr (card_le_card_of_injOn (fun x : U => x.val) ?_
        Subtype.val_injective.injOn)
      exact fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    _ ≤ (p : ℝ) ^ (2 * b) * ((p : ℝ) ^ n * (p : ℝ) ^ (-rk R)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by rw [mul_left_comm, sub_eq_add_neg, Real.rpow_add hp0]

-- Section 28. Bound the bad pairs and choose a row with many good partners.
omit [Fact p.Prime] in
private lemma rpow_half (hp : 5 ≤ p) {b c : ℝ} (h : b + 1 ≤ c) :
    (p : ℝ) ^ b ≤ (p : ℝ) ^ c / 2 := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (p : ℝ) ^ b * p := mul_le_mul_of_nonneg_left hp2 (by positivity)
    _ = (p : ℝ) ^ (b + 1) := by rw [Real.rpow_add hp0, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) h

private def goodRows (P : Packet f d a) (L : Family p n) (w : ℝ) (z : V p n) :=
  univ.filter fun v => z ∈ P.H ∧ v ∈ P.H ∧ rk (residual P.M L z v) ≤ 3 * w

private lemma pair_bound (hp : 5 ≤ p) (hb : 1 ≤ b) (hw : 100 * b ≤ w)
    (B : Book P b) (Λ : Family p n) (u : U → B.I) (z v : V p n) :
    (∑ x, if success B Λ u x z v then (1 : ℝ) else 0) ≤
      (if v ∈ goodRows P Λ.flip w z then (p : ℝ) ^ n else 0) +
        (p : ℝ) ^ n * ((p : ℝ) ^ (-w) / 2) := by
  by_cases hg : v ∈ goodRows P Λ.flip w z
  · rw [ite_eq_left hg, sum_boole]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← card_space p n]
    exact Nat.cast_le.mpr (card_le_card_of_injOn (fun x : U => x.val)
      (fun _ _ => mem_univ _) Subtype.val_injective.injOn)
  rw [ite_eq_right hg, zero_add]
  by_cases ht : ∃ x, success B Λ u x z v
  · obtain ⟨x, hz, hv, _⟩ := ht
    have hzH : z ∈ P.H := (mem_filter.mp hz).1
    have hvH : v ∈ P.H := (mem_filter.mp hv).1
    have hbad : 3 * w < rk (residual P.M Λ.flip z v) := by
      exact lt_of_not_ge fun h => hg (mem_filter.mpr ⟨mem_univ _, hzH, hvH, h⟩)
    exact (pair_upper B Λ u z v hzH hvH).trans
      (mul_le_mul_of_nonneg_left (rpow_half hp (by linarith)) (by positivity))
  · have hn := not_exists.mp ht
    simp only [hn, ite_false, sum_const_zero]
    positivity

private lemma dense_good_pairs (hp : 5 ≤ p) (hb : 1 ≤ b) (hw : 100 * b ≤ w)
    (B : Book P b) (Λ : Family p n) (u : U → B.I)
    (hs : (p : ℝ) ^ (-w) * ((p : ℝ) ^ n) ^ 3 ≤
      ∑ x, ∑ z, ∑ v, if success B Λ u x z v then (1 : ℝ) else 0) :
    (p : ℝ) ^ (-w) / 2 * ((p : ℝ) ^ n) ^ 2 ≤
      ∑ z, ((goodRows P Λ.flip w z).card : ℝ) := by
  let N := (p : ℝ) ^ n
  let t := (p : ℝ) ^ (-w) / 2
  have hrow (z : V p n) :
      (∑ x, ∑ v, if success B Λ u x z v then (1 : ℝ) else 0) ≤
        (goodRows P Λ.flip w z).card * N + N * (N * t) := by
    rw [sum_comm]
    refine (sum_le_sum fun v _ => pair_bound hp hb hw B Λ u z v).trans_eq ?_
    rw [sum_add_distrib, sum_ite_mem_eq, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, card_space]
  rw [sum_comm] at hs
  have htotal := hs.trans (sum_le_sum fun z _ => hrow z)
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, card_space] at htotal
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply le_of_mul_le_mul_right _ (pow_pos hp0 n)
  unfold N t at htotal
  linarith only [htotal]

private lemma dense_rows (hp : 5 ≤ p) (hw : 1 ≤ w)
    {L : Family p n}
    (hpair : (p : ℝ) ^ (-w) / 2 * ((p : ℝ) ^ n) ^ 2 ≤
      ∑ z, ((goodRows P L w z).card : ℝ)) :
    ∃ z ∈ P.H, ∃ G ⊆ P.H, (p : ℝ) ^ (-(4 * w)) * (p : ℝ) ^ n ≤ G.card ∧
      ∀ v ∈ G, rk (P.M v - (P.M z - L z + L v)) ≤ 3 * w := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have havg : (∑ _z : V p n, (p : ℝ) ^ (-w) / 2 * (p : ℝ) ^ n) ≤
      ∑ z, ((goodRows P L w z).card : ℝ) := by
    rw [sum_const, nsmul_eq_mul, card_space]
    exact le_trans (le_of_eq (by ring)) hpair
  obtain ⟨z, _, hz⟩ := exists_le_of_sum_le univ_nonempty havg
  have hpos : (0 : ℝ) < (goodRows P L w z).card := lt_of_lt_of_le (by positivity) hz
  obtain ⟨v, hv⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  refine ⟨z, (mem_filter.mp hv).2.1, goodRows P L w z,
    fun _ h => (mem_filter.mp h).2.2.1, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (rpow_half hp (by linarith))
      (by positivity)).trans hz
  · intro y hy
    have he : P.M y - (P.M z - L z + L y) = residual P.M L z y := by
      unfold residual
      rw [map_sub]
      abel
    rw [he]
    exact (mem_filter.mp hy).2.2.2

-- Section 29. Symmetrize the constant and the slope by the same linear map.
private def symmetrizer : Mat p n →ₗ[ZMod p] Mat p n where
  toFun := symmetrizeLinear
  map_add' X Y := by
    have h : transposeLinear (X + Y) = transposeLinear X + transposeLinear Y := by
      ext x i
      simp [transposeLinear, dotV_add_left]
    unfold symmetrizeLinear
    rw [h, ← smul_add]
    congr 1
    abel
  map_smul' c X := by
    have h : transposeLinear (c • X) = c • transposeLinear X := by
      ext x i
      simp [transposeLinear, dotV_smul_left]
    unfold symmetrizeLinear
    rw [h, ← smul_add, smul_comm, RingHom.id_apply]

private lemma symmetric_fit (hp : 5 ≤ p) (B : Mat p n) (L : Family p n)
    (G : Finset (V p n)) (hG : G ⊆ P.H)
    (hmass : (p : ℝ) ^ (-(4 * w)) * (p : ℝ) ^ n ≤ G.card)
    (hclose : ∀ v ∈ G, rk (P.M v - (B + L v)) ≤ 3 * w) :
    Nonempty (Fit P.H P.M w (6 * w)) := by
  refine ⟨⟨symmetrizer B, symmetrizer.comp L, G, hG, hmass, ?_, ?_⟩⟩
  · intro v
    rw [LinearMap.comp_apply, ← map_add]
    exact symmetrizeLinear_symm _
  · intro v hv
    rw [LinearMap.comp_apply, ← map_add]
    calc
      _ ≤ 2 * rk (P.M v - (B + L v)) := by
        unfold rk
        exact_mod_cast finrank_sub_symmetrize_le hp (P.M v) (B + L v)
          (P.sym v (hG hv))
      _ ≤ 6 * w := by linarith only [hclose v hv]

theorem recoverFit : Conjectures.BenGreen.U4Sumset.RecoverFit := by
  intro K hK hr p n _ hp f d a b w P hb hw B h hs
  have hKb : 0 ≤ K * b := mul_nonneg hK.le (by linarith)
  have hw' : 100 * b ≤ w := by linarith only [hw, hKb]
  obtain ⟨Λ, u, hu, hc⟩ := mean_rep_cost hp hK hr B hs
  let S := fun x : B.U h => support B x (u x)
  let D := fun x : B.U h => B.A (u x) - Λ x
  have hS (x : B.U h) : (S x).Nonempty :=
    ⟨h, mem_filter.mpr ⟨hs.1, hu x⟩⟩
  have htotal := many_pairs_subspace hp (B.U h) (B.large h hs.1) S hS D hc
    (w := w) (by linarith only [hw, hKb, hb])
  have hpairs := dense_good_pairs hp hb hw' B Λ u htotal
  obtain ⟨z, _, G, hG, hmass, hclose⟩ := dense_rows hp (by linarith only [hw', hb]) hpairs
  exact symmetric_fit hp (P.M z - Λ.flip z) Λ.flip G hG hmass hclose

end

end Conjectures.BenGreen.U4Sumset
