import Mathlib
import Conjectures.BenGreen.U4Indexed.Defs

namespace Conjectures.BenGreen.U4Indexed

open scoped Classical
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge

noncomputable section

variable {p n : ℕ} [Fact p.Prime]
  {f : V p n → ℂ} {a d q : ℝ} {P : Packet f d a}

-- Section 8. Transport the indexed approximation through the standard basis.
theorem indexed_maps (H : ℝ) (hyp : Hyp H)
    (hp : 5 ≤ p)
    (ha : 1 ≤ a) (hq : 0 ≤ q)
    (E : Seed P q) :
    ∃ (S : Finset (Mat p n × Family p n))
      (u : V p n → Mat p n × Family p n),
      (S.card : ℝ) ≤ (p : ℝ)^(bill p H a q) ∧
      (∀ x, u x ∈ S) ∧
      (∑ x, rk (E.C x -
        ((u x).1 + (u x).2 x))) ≤
          bill p H a q * (p : ℝ)^n := by
  let M := Matrix (Fin n) (Fin n) (ZMod p)
  let e : Mat p n ≃ₗ[ZMod p] M :=
    LinearMap.toMatrix'
  have hr (X : Mat p n) :
      ((e X).rank : ℝ) = rk X := by
    rw [Matrix.rank, ← Matrix.toLin'_apply']
    unfold e
    rw [Matrix.toLin'_toMatrix', rk]
  have hD : E.D.Nonempty := ⟨_, E.entry 0 0⟩
  obtain ⟨S,u,hS,hu,he⟩ :=
    hyp p hp n n n
      (fun x => e (E.C x)) (E.D.image e)
      q (45*a) (hD.image _) hq (by linarith)
      ((Nat.cast_le.mpr card_image_le).trans E.card)
      ⟨fun x y => e (E.Z x y),
        fun x y => mem_image_of_mem e (E.entry x y),
        by
          simp only [← map_add, ← map_sub, hr]
          exact E.bound⟩
  let decode (s : M × (V p n →ₗ[ZMod p] M)) :
      Mat p n × Family p n :=
    (e.symm s.1, e.symm.toLinearMap.comp s.2)
  refine ⟨S.image decode, fun x => decode (u x),
    (Nat.cast_le.mpr card_image_le).trans hS,
    fun x => mem_image_of_mem _ (hu x), ?_⟩
  simp only [← hr, decode, LinearMap.comp_apply,
    LinearEquiv.coe_coe, map_sub, map_add,
    LinearEquiv.apply_symm_apply]
  exact he

private lemma card_space (p n : ℕ) [Fact p.Prime] :
    ((univ : Finset (V p n)).card : ℝ) = (p : ℝ) ^ n := by
  simp [V, ZMod.card]

-- Lemma 14. The second moment of the fiber sizes counts ordered pairs.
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

-- Lemma 15. Jensen uses the two average costs before the index is fixed.
private lemma many_pairs (hp : 5 ≤ p) (E : Seed P q)
    (D : V p n → Mat p n) {B : ℝ}
    (hr : (∑ x, rk (D x)) ≤ B * (p : ℝ) ^ n) :
    (p : ℝ) ^ (-(90 * a) - B) * ((p : ℝ) ^ n) ^ 3 ≤
      ∑ x, ∑ z, ∑ v, if paired (E.keep x) (D x) z v then (1 : ℝ) else 0 := by
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hN := pow_pos hp0 n
  let t := fun x => -(2 * loss p n (E.keep x)) - rk (D x)
  have ht : -(90 * a) - B ≤ avg univ t := by
    have hkeep := E.retain
    rw [avg, card_space, div_le_iff₀ hN] at hkeep
    rw [avg, card_space, le_div_iff₀ hN]
    simp only [t, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
    linarith only [hkeep, hr]
  have hj := (Real.rpow_le_rpow_of_exponent_le hp1 ht).trans
    (mean_pow univ_nonempty t hp0)
  rw [avg, card_space, le_div_iff₀ hN] at hj
  rw [pow_succ, mul_comm (((p : ℝ) ^ n) ^ 2), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun x _ => scaled_pairs hp _ (E.full x) (D x)

private def success (E : Seed P q)
    (u : V p n → Mat p n × Family p n) (s : Mat p n × Family p n)
    (x z v : V p n) : Prop :=
  u x = s ∧ paired (E.keep x) (E.C x - (s.1 + s.2 x)) z v

private lemma fixed_index (H : ℝ) (hp : 5 ≤ p) (E : Seed P q)
    (S : Finset (Mat p n × Family p n))
    (u : V p n → Mat p n × Family p n)
    (hS : (S.card : ℝ) ≤ (p : ℝ) ^ bill p H a q)
    (hu : ∀ x, u x ∈ S)
    (hr : (∑ x, rk (E.C x - ((u x).1 + (u x).2 x))) ≤
      bill p H a q * (p : ℝ) ^ n) :
    ∃ s ∈ S, (p : ℝ) ^ (-(2 * width p H a q)) * ((p : ℝ) ^ n) ^ 3 ≤
      ∑ x, ∑ z, ∑ v, if success E u s x z v then (1 : ℝ) else 0 := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let D := fun x => E.C x - ((u x).1 + (u x).2 x)
  have htotal := many_pairs hp E D hr
  have budget :
      (∑ _s ∈ S, (p : ℝ) ^ (-(2 * width p H a q)) * ((p : ℝ) ^ n) ^ 3) ≤
        (p : ℝ) ^ (-(90 * a) - bill p H a q) * ((p : ℝ) ^ n) ^ 3 := by
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add hp0,
      show bill p H a q + -(2 * width p H a q) = -(90 * a) - bill p H a q by
        unfold width
        ring]
  have partition :
      (∑ s ∈ S, ∑ x, ∑ z, ∑ v, if success E u s x z v then (1 : ℝ) else 0) =
        ∑ x, ∑ z, ∑ v, if paired (E.keep x) (D x) z v then (1 : ℝ) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single_of_mem (u x) (hu x)]
    · simp [success, D]
    · intro s _ hne
      simp [success, Ne.symm hne]
  exact exists_le_of_sum_le ⟨_, hu 0⟩ ((budget.trans htotal).trans_eq partition.symm)

-- Lemma 16. With the index fixed, the residual applied to x is determined
-- by the offsets of the two rows.
private def residual (M : V p n → Mat p n) (L : Family p n) (z v : V p n) :=
  M v - M z - L (v - z)

private lemma offset_identity (E : Seed P q)
    (s : Mat p n × Family p n) (x z v : V p n)
    (he : (E.C x - (s.1 + s.2 x)) v = (E.C x - (s.1 + s.2 x)) z) :
    residual P.M s.2.flip z v x =
      s.1 (v - z) - (E.C x v + E.b x - P.M v x) + (E.C x z + E.b x - P.M z x) := by
  simp only [residual, LinearMap.sub_apply, LinearMap.flip_apply, map_sub]
  rw [← sub_eq_zero]
  calc
    _ = (E.C x - (s.1 + s.2 x)) v - (E.C x - (s.1 + s.2 x)) z := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply]
      abel
    _ = 0 := sub_eq_zero.mpr he

private lemma success_bound (E : Seed P q)
    (u : V p n → Mat p n × Family p n) (s : Mat p n × Family p n)
    (z v : V p n) :
    (∑ x, if success E u s x z v then (1 : ℝ) else 0) ≤
      (p : ℝ) ^ n * (p : ℝ) ^ (4 * a - rk (residual P.M s.2.flip z v)) := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let R := residual P.M s.2.flip z v
  let F := univ.filter fun x => success E u s x z v
  let W := ((E.offsets v) ×ˢ (E.offsets z)).image fun o => s.1 (v - z) - o.1 + o.2
  have hW : (W.card : ℝ) ≤ (p : ℝ) ^ (4 * a) := by
    unfold W
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product, Nat.cast_mul, show 4 * a = 2 * a + 2 * a by ring, Real.rpow_add hp0]
    exact mul_le_mul (E.size v) (E.size z) (by positivity) (by positivity)
  have hF : ∀ x ∈ F, R x ∈ W := by
    intro x hx
    obtain ⟨_, hz, hv, he⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨(E.C x v + E.b x - P.M v x, E.C x z + E.b x - P.M z x),
      mem_product.mpr ⟨E.mem x v hv, E.mem x z hz⟩,
      (offset_identity E s x z v he).symm⟩
  calc
    _ = (F.card : ℝ) := sum_boole _ _
    _ = ∑ y ∈ W, ((F.filter fun x => R x = y).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise (f := R) hF
    _ ≤ ∑ _y ∈ W, (p : ℝ) ^ n * (p : ℝ) ^ (-rk R) := by
      refine sum_le_sum fun y _ => ?_
      exact (Nat.cast_le.mpr (card_le_card
        (filter_subset_filter _ (subset_univ F)))).trans (card_linear_fiber_le R y)
    _ ≤ (p : ℝ) ^ (4 * a) * ((p : ℝ) ^ n * (p : ℝ) ^ (-rk R)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by rw [mul_left_comm, sub_eq_add_neg, Real.rpow_add hp0]

-- Lemma 17. An exponent gap of at least one absorbs the factor of two.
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

private lemma pair_bound (hp : 5 ≤ p) (ha : 1 ≤ a) {w : ℝ} (hw : 45 * a ≤ w)
    (E : Seed P q) (u : V p n → Mat p n × Family p n) (s : Mat p n × Family p n)
    (z v : V p n) :
    (∑ x, if success E u s x z v then (1 : ℝ) else 0) ≤
      (if v ∈ goodRows P s.2.flip w z then (p : ℝ) ^ n else 0) +
        (p : ℝ) ^ n * ((p : ℝ) ^ (-(2 * w)) / 2) := by
  by_cases hg : v ∈ goodRows P s.2.flip w z
  · rw [ite_eq_left hg, sum_boole]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← card_space p n]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  rw [ite_eq_right hg, zero_add]
  by_cases ht : ∃ x, success E u s x z v
  · obtain ⟨x, _, hz, hv, _⟩ := ht
    have hbad : 3 * w < rk (residual P.M s.2.flip z v) := by
      exact lt_of_not_ge fun h => hg (mem_filter.mpr
        ⟨mem_univ _, E.sub x hz, E.sub x hv, h⟩)
    exact (success_bound E u s z v).trans
      (mul_le_mul_of_nonneg_left (rpow_half hp (by linarith)) (by positivity))
  · have hn := not_exists.mp ht
    simp only [hn, ite_false, sum_const_zero]
    positivity

private lemma good_pairs (hp : 5 ≤ p) (ha : 1 ≤ a) {w : ℝ} (hw : 45 * a ≤ w)
    (E : Seed P q) (u : V p n → Mat p n × Family p n) (s : Mat p n × Family p n)
    (hs : (p : ℝ) ^ (-(2 * w)) * ((p : ℝ) ^ n) ^ 3 ≤
      ∑ x, ∑ z, ∑ v, if success E u s x z v then (1 : ℝ) else 0) :
    (p : ℝ) ^ (-(2 * w)) / 2 * ((p : ℝ) ^ n) ^ 2 ≤
      ∑ z, ((goodRows P s.2.flip w z).card : ℝ) := by
  let N := (p : ℝ) ^ n
  let t := (p : ℝ) ^ (-(2 * w)) / 2
  have hrow (z : V p n) :
      (∑ x, ∑ v, if success E u s x z v then (1 : ℝ) else 0) ≤
        (goodRows P s.2.flip w z).card * N + N * (N * t) := by
    rw [sum_comm]
    refine (sum_le_sum fun v _ => pair_bound hp ha hw E u s z v).trans_eq ?_
    rw [sum_add_distrib, sum_ite_mem_eq, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, card_space]
  rw [sum_comm] at hs
  have htotal := hs.trans (sum_le_sum fun z _ => hrow z)
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, card_space] at htotal
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply le_of_mul_le_mul_right _ (pow_pos hp0 n)
  unfold N t at htotal
  linarith only [htotal]

private lemma dense_rows (hp : 5 ≤ p) (ha : 1 ≤ a) {w : ℝ} (hw : 45 * a ≤ w)
    {L : Family p n}
    (hpair : (p : ℝ) ^ (-(2 * w)) / 2 * ((p : ℝ) ^ n) ^ 2 ≤
      ∑ z, ((goodRows P L w z).card : ℝ)) :
    ∃ z ∈ P.H, ∃ G ⊆ P.H, (p : ℝ) ^ (-(4 * w)) * (p : ℝ) ^ n ≤ G.card ∧
      ∀ v ∈ G, rk (P.M v - (P.M z - L z + L v)) ≤ 3 * w := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have havg : (∑ _z : V p n, (p : ℝ) ^ (-(2 * w)) / 2 * (p : ℝ) ^ n) ≤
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

-- Section 11. Apply the same linear symmetrization to the constant and the slope.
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

private lemma symmetric_fit (hp : 5 ≤ p) {w : ℝ} (B : Mat p n) (L : Family p n)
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

theorem recover : Conjectures.BenGreen.U4Indexed.Recover := by
  intro H hH hyp p _ hp n f d a q P ha hq E
  have hw : 45 * a ≤ width p H a q := by
    have hl := Real.log_nonneg (show 1 ≤ (p : ℝ) by
      exact_mod_cast (show 1 ≤ p by omega))
    have ha0 : 0 ≤ a := by linarith
    unfold width bill
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨S, u, hS, hu, hr⟩ := indexed_maps H hyp hp ha hq E
  obtain ⟨s, _, hs⟩ := fixed_index H hp E S u hS hu hr
  have hpair := good_pairs hp ha hw E u s hs
  obtain ⟨z, _, G, hG, hmass, hclose⟩ := dense_rows hp ha hw hpair
  exact symmetric_fit hp (P.M z - s.2.flip z) s.2.flip G hG hmass hclose

end

end Conjectures.BenGreen.U4Indexed
