import Mathlib
import Conjectures.BenGreen.U4Indexed.Defs

namespace Conjectures.BenGreen.U4Indexed

open scoped Classical
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Transfer.QuadLift (VSpace)

noncomputable section

namespace Dictionary

section Averages

variable {ι κ : Type} {s : Finset ι} {r : Finset κ} {g g' : ι → ℝ}

private lemma avg_mono (h : ∀ i ∈ s, g i ≤ g' i) : avg s g ≤ avg s g' :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

private lemma avg_nonneg (h : ∀ i ∈ s, 0 ≤ g i) : 0 ≤ avg s g :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

private lemma avg_const (hs : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [avg, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc.ne']

private lemma avg_le (hs : s.Nonempty) {c : ℝ} (h : ∀ i ∈ s, g i ≤ c) :
    avg s g ≤ c :=
  (avg_mono (g' := fun _ => c) h).trans_eq (avg_const hs c)

private lemma le_avg (hs : s.Nonempty) {c : ℝ} (h : ∀ i ∈ s, c ≤ g i) :
    c ≤ avg s g :=
  (avg_const hs c).symm.le.trans (avg_mono h)

private lemma avg_add (s : Finset ι) (g g' : ι → ℝ) :
    avg s (fun i => g i + g' i) = avg s g + avg s g' := by
  simp only [avg, sum_add_distrib, add_div]

private lemma avg_sub (s : Finset ι) (g g' : ι → ℝ) :
    avg s (fun i => g i - g' i) = avg s g - avg s g' := by
  simp only [avg, sum_sub_distrib, sub_div]

private lemma avg_comm (s : Finset ι) (r : Finset κ) (g : ι → κ → ℝ) :
    avg s (fun i => avg r (g i)) = avg r (fun j => avg s (fun i => g i j)) := by
  simp only [avg, ← Finset.sum_div]
  rw [sum_comm, div_right_comm]

end Averages

variable {p n : ℕ} [Fact p.Prime] {f : V p n → ℂ} {d a q : ℝ}
  {P : Packet f d a} {W : Rows P q} (A : Labels W)

private lemma card_V : ((univ : Finset (V p n)).card : ℝ) = (p : ℝ) ^ n := by
  simp only [card_univ, V, VSpace, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow]

private lemma card_pair :
    ((univ : Finset (Pair p n)).card : ℝ) = ((p : ℝ) ^ n) ^ 2 := by
  unfold Pair
  rw [card_univ, Fintype.card_prod, Nat.cast_mul, ← card_univ, card_V, sq]

private lemma rows_pos (W : Rows P q) : (0 : ℝ) < W.U.card := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact lt_of_lt_of_le (by positivity) W.mass

private lemma rows_ne (W : Rows P q) : W.U.Nonempty :=
  card_pos.mp (Nat.cast_pos.mp (rows_pos W))

private def F (h x : V p n) := valAt (A.A h x) h

private def e (h : V p n) (t : Pair p n) := defect (F A h) t

private def Δ (h : V p n) (t : Pair p n) := (defect (A.A h) t).1

private lemma eval_defect (h : V p n) (t : Pair p n) :
    valAt (defect (A.A h) t) h = e A h t := by
  simp only [e, F, defect, valAt, Prod.fst_sub, Prod.fst_add, Prod.snd_sub,
    Prod.snd_add, LinearMap.sub_apply, LinearMap.add_apply]
  abel

private def values (h : V p n) := univ.image (e A h)

private def fiber (h z : V p n) := univ.filter fun t => e A h t = z

private def cls (h : V p n) (t : Pair p n) := fiber A h (e A h t)

private def τ (h : V p n) (t : Pair p n) :=
  Real.logb (p : ℝ) (((p : ℝ) ^ n) ^ 2 / (cls A h t).card)

private lemma cls_ne (h : V p n) (t : Pair p n) : (cls A h t).Nonempty :=
  ⟨t, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

private lemma fiber_ne (h z : V p n) (hz : z ∈ values A h) :
    (fiber A h z).Nonempty := by
  obtain ⟨t, _, rfl⟩ := mem_image.mp hz
  exact cls_ne A h t

private lemma sum_by_value (h : V p n) (g : Pair p n → ℝ) :
    ∑ t, g t = ∑ z ∈ values A h, ∑ t ∈ fiber A h z, g t :=
  (sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (e A h)) g).symm

private lemma values_card (h : V p n) (hh : h ∈ W.U) :
    ((values A h).card : ℝ) ≤ (p : ℝ) ^ q :=
  (W.small h hh (F A h) (A.valid h hh)).1

private lemma pow_τ (hp : 1 < (p : ℝ)) (h : V p n) (t : Pair p n) :
    (p : ℝ) ^ τ A h t = ((p : ℝ) ^ n) ^ 2 / (cls A h t).card := by
  have hp0 := zero_lt_one.trans hp
  have hc : (0 : ℝ) < (cls A h t).card := Nat.cast_pos.mpr (cls_ne A h t).card_pos
  exact Real.rpow_logb hp0 hp.ne' (by positivity)

-- Lemma 11. Each nonempty fiber contributes one copy of the whole pair count.
private lemma mean_cost (hp : 1 < (p : ℝ)) (h : V p n) (hh : h ∈ W.U) :
    avg univ (τ A h) ≤ q := by
  have hp0 := zero_lt_one.trans hp
  apply (Real.rpow_le_rpow_left_iff hp).mp
  refine (mean_pow univ_nonempty _ hp0).trans (le_trans ?_ (values_card A h hh))
  rw [avg, card_pair, div_le_iff₀ (by positivity), sum_by_value A h,
    ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun z hz => le_of_eq ?_
  have hc : (0 : ℝ) < (fiber A h z).card := Nat.cast_pos.mpr (fiber_ne A h z hz).card_pos
  calc
    _ = ∑ _ ∈ fiber A h z, ((p : ℝ) ^ n) ^ 2 / (fiber A h z).card := by
      refine sum_congr rfl fun t ht => ?_
      rw [pow_τ A hp, cls, (mem_filter.mp ht).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']

-- Picking a uniform pair and then a uniform member of its class preserves the mean.
private lemma avg_cls (h : V p n) (g : Pair p n → ℝ) :
    avg univ (fun t => avg (cls A h t) g) = avg univ g := by
  unfold avg
  congr 1
  rw [sum_by_value A h, sum_by_value A h g]
  refine sum_congr rfl fun z hz => ?_
  have hc : (0 : ℝ) < (fiber A h z).card := Nat.cast_pos.mpr (fiber_ne A h z hz).card_pos
  calc
    _ = ∑ _ ∈ fiber A h z, avg (fiber A h z) g := by
      refine sum_congr rfl fun t ht => ?_
      rw [cls, (mem_filter.mp ht).2, avg]
    _ = _ := by rw [sum_const, nsmul_eq_mul, avg, mul_div_cancel₀ _ hc.ne']

private def R (h : V p n) (t u : Pair p n) :=
  rk (Δ A h t - Δ A h u)

private def Y (h : V p n) (t u : Pair p n) :=
  R A h t u - fee (A.k h) t - fee (A.k h) u - τ A h t

private def probeTerm (h : V p n) (t u : Pair p n) : ℝ :=
  if e A h t = e A h u then
    (p : ℝ) ^ (R A h t u - fee (A.k h) t - fee (A.k h) u)
  else 0

private lemma pow_neg_τ (hp : 1 < (p : ℝ)) (h : V p n) (t : Pair p n) :
    (p : ℝ) ^ (-τ A h t) = (cls A h t).card / ((p : ℝ) ^ n) ^ 2 := by
  rw [Real.rpow_neg (zero_lt_one.trans hp).le, pow_τ A hp, inv_div]

-- The factor coming from the conditioning cost cancels the class denominator.
private lemma cancel_class (hp : 1 < (p : ℝ)) (h : V p n) (t : Pair p n) :
    avg (cls A h t) (fun u => (p : ℝ) ^ Y A h t u) = avg univ (probeTerm A h t) := by
  have hp0 := zero_lt_one.trans hp
  have hc : (0 : ℝ) < (cls A h t).card := Nat.cast_pos.mpr (cls_ne A h t).card_pos
  have he (u : Pair p n) : (p : ℝ) ^ Y A h t u =
      (p : ℝ) ^ (R A h t u - fee (A.k h) t - fee (A.k h) u) *
      ((cls A h t).card / ((p : ℝ) ^ n) ^ 2) := by
    rw [Y, sub_eq_add_neg _ (τ A h t), Real.rpow_add hp0, pow_neg_τ A hp]
  rw [avg, avg, card_pair]
  have heq (u : Pair p n) : e A h t = e A h u ↔ e A h u = e A h t := eq_comm
  simp_rw [he, probeTerm, heq]
  rw [← sum_filter, ← sum_mul, ← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ hc.ne']
  rfl

private lemma probe_avg (hp : 1 < (p : ℝ)) (t u : Pair p n) :
    avg W.U (fun h => probeTerm A h t u) ≤ (p : ℝ) ^ (25 * a) := by
  have hp0 := zero_lt_one.trans hp
  have hb := A.probe t u
  simp only [eval_defect A] at hb
  rw [avg, div_le_iff₀ (rows_pos W)]
  refine hb.trans ?_
  calc
    _ = (p : ℝ) ^ (25 * a) * ((p : ℝ) ^ (-a) * (p : ℝ) ^ n) := by
      rw [← mul_assoc, ← Real.rpow_add hp0, show 25 * a + -a = 24 * a by ring, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left W.mass (by positivity)

private lemma moment (hp : 1 < (p : ℝ)) :
    avg W.U (fun h => avg univ (fun t =>
      avg (cls A h t) (fun u => (p : ℝ) ^ Y A h t u))) ≤ (p : ℝ) ^ (25 * a) := by
  simp_rw [cancel_class A hp]
  rw [avg_comm]
  refine avg_le univ_nonempty fun t _ => ?_
  rw [avg_comm]
  exact avg_le univ_nonempty fun u _ => probe_avg A hp t u

-- Apply Jensen successively to the row, the pair, and its conditional partner.
private lemma mean_Y (hp : 1 < (p : ℝ)) :
    avg W.U (fun h => avg univ (fun t => avg (cls A h t) (Y A h t))) ≤ 25 * a := by
  have hp0 := zero_lt_one.trans hp
  apply (Real.rpow_le_rpow_left_iff hp).mp
  refine (mean_pow (rows_ne W) _ hp0).trans (le_trans ?_ (moment A hp))
  refine avg_mono fun h _ => (mean_pow univ_nonempty _ hp0).trans ?_
  exact avg_mono fun t _ => mean_pow (cls_ne A h t) _ hp0

private lemma mean_fee :
    avg W.U (fun h => avg univ (fee (A.k h))) ≤ 6 := by
  rw [avg_comm]
  refine avg_le univ_nonempty fun t _ => ?_
  simp only [fee, avg_add]
  linarith only [A.cheap t.1, A.cheap t.2, A.cheap (t.1 + t.2)]

private def rowRank (h : V p n) :=
  avg univ (fun t => avg (cls A h t) (R A h t))

private lemma row_Y (h : V p n) :
    avg univ (fun t => avg (cls A h t) (Y A h t)) =
      rowRank A h - avg univ (fee (A.k h)) - avg univ (fee (A.k h)) -
        avg univ (τ A h) := by
  unfold Y
  simp only [avg_sub, avg_const (cls_ne A h _), avg_cls A, rowRank]

-- Lemma 12. Both fee terms have the same mean even after conditioning.
private lemma mean_rank (hp : 1 < (p : ℝ)) (ha : 1 ≤ a) (hqa : q ≤ a) :
    avg W.U (rowRank A) ≤ 38 * a := by
  have hc : avg W.U (fun h => avg univ (τ A h)) ≤ q :=
    avg_le (rows_ne W) (mean_cost A hp)
  have hy := mean_Y A hp
  simp only [row_Y A, avg_sub] at hy
  linarith only [hy, mean_fee A, hc, ha, hqa]

private def rowLoss (h : V p n) :=
  avg univ (fun x => loss p n (A.keep h x))

private lemma loss_nonneg (hp : 1 < (p : ℝ)) (h : V p n) (hh : h ∈ W.U) :
    0 ≤ rowLoss A h := by
  refine avg_nonneg fun x _ => ?_
  have hc : (0 : ℝ) < (A.keep h x).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨h, A.selfMem h hh x⟩)
  apply Real.logb_nonneg hp
  rw [one_le_div hc, ← card_V]
  exact Nat.cast_le.mpr (card_le_card (subset_univ _))

private lemma rank_nonneg (h : V p n) : 0 ≤ rowRank A h := by
  refine avg_nonneg fun t _ => avg_nonneg fun u _ => ?_
  exact Nat.cast_nonneg _

-- Lemma 13. Minimize the sum to obtain simultaneous bounds on the same row.
private lemma select_row (hp : 1 < (p : ℝ)) (ha : 1 ≤ a) (hqa : q ≤ a) :
    ∃ h ∈ W.U, rowLoss A h ≤ 45 * a ∧ rowRank A h ≤ 45 * a := by
  have hl : avg W.U (rowLoss A) ≤ 7 * a := by
    unfold rowLoss
    rw [avg_comm]
    exact avg_le univ_nonempty fun x _ => A.retain x
  let g := fun h => rowLoss A h + rowRank A h
  obtain ⟨h, hh, hm⟩ := W.U.exists_min_image g (rows_ne W)
  have hsum : rowLoss A h + rowRank A h ≤ 45 * a := by
    refine (le_avg (rows_ne W) (g := g) hm).trans ?_
    unfold g
    rw [avg_add]
    linarith only [hl, mean_rank A hp ha hqa]
  exact ⟨h, hh, (le_add_of_nonneg_right (rank_nonneg A h)).trans hsum,
    (le_add_of_nonneg_left (loss_nonneg A hp h hh)).trans hsum⟩

-- Choose by defect value, so a whole fiber uses one minimizing representative.
private lemma representatives (h : V p n) :
    ∃ rep : V p n → Pair p n, ∀ z ∈ values A h,
      rep z ∈ fiber A h z ∧
      ∀ u ∈ fiber A h z, (∑ t ∈ fiber A h z, R A h t (rep z)) ≤
        ∑ t ∈ fiber A h z, R A h t u := by
  have hm (z : V p n) (hz : z ∈ values A h) :=
    (fiber A h z).exists_min_image (fun u => ∑ t ∈ fiber A h z, R A h t u)
      (fiber_ne A h z hz)
  choose! rep hmem hmin using hm
  exact ⟨rep, fun z hz => ⟨hmem z hz, hmin z hz⟩⟩

private lemma fiber_bound (h z : V p n) (hz : z ∈ values A h) (v : Pair p n)
    (hm : ∀ u ∈ fiber A h z, (∑ t ∈ fiber A h z, R A h t v) ≤
      ∑ t ∈ fiber A h z, R A h t u) :
    (∑ t ∈ fiber A h z, R A h t v) ≤
      ∑ t ∈ fiber A h z, avg (fiber A h z) (R A h t) := by
  refine (le_avg (fiber_ne A h z hz) (g := fun u => ∑ t ∈ fiber A h z, R A h t u)
    hm).trans_eq ?_
  unfold avg
  rw [sum_comm, Finset.sum_div]

-- Equation (9). Sum the minimizing inequalities and clear the pair denominator.
private lemma dictionary_bound (h : V p n) (hr : rowRank A h ≤ 45 * a) :
    ∃ rep : V p n → Pair p n,
      (∀ z ∈ values A h, rep z ∈ fiber A h z) ∧
      (∑ t, R A h t (rep (e A h t))) ≤ 45 * a * ((p : ℝ) ^ n) ^ 2 := by
  obtain ⟨rep, hm⟩ := representatives A h
  refine ⟨rep, fun z hz => (hm z hz).1, ?_⟩
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [rowRank, avg, card_pair, div_le_iff₀ (by positivity)] at hr
  refine le_trans ?_ hr
  rw [sum_by_value A h, sum_by_value A h (fun t => avg (cls A h t) (R A h t))]
  refine sum_le_sum fun z hz => ?_
  have he (t : Pair p n) (ht : t ∈ fiber A h z) : e A h t = z := (mem_filter.mp ht).2
  calc
    _ = ∑ t ∈ fiber A h z, R A h t (rep z) := by
      exact sum_congr rfl fun t ht => by rw [he t ht]
    _ ≤ ∑ t ∈ fiber A h z, avg (fiber A h z) (R A h t) :=
      fiber_bound A h z hz _ (hm z hz).2
    _ = _ := by
      exact sum_congr rfl fun t ht => by rw [cls, he t ht]

private def offsets (h : V p n) : Finset (V p n) :=
  if h ∈ W.U then univ.image (fun x => F A h x - P.M h x) else ∅

private lemma offsets_card (h : V p n) :
    ((offsets A h).card : ℝ) ≤ (p : ℝ) ^ (2 * a) := by
  by_cases hh : h ∈ W.U
  · rw [offsets, ite_eq_left hh]
    exact (W.small h hh (F A h) (A.valid h hh)).2
  · rw [offsets, ite_eq_right hh, card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma offsets_mem (h₀ : V p n) (hh₀ : h₀ ∈ W.U) (x h : V p n)
    (hh : h ∈ A.keep h₀ x) :
    (A.A h₀ x).1 h + (A.A h₀ x).2 - P.M h x ∈ offsets A h := by
  rw [offsets, ite_eq_left (A.inside h₀ hh₀ x hh), ← A.same h₀ hh₀ x h hh]
  exact mem_image_of_mem (fun y => F A h y - P.M h y) (mem_univ x)

end Dictionary

open Dictionary in
theorem sampleSeed : SampleSeed := by
  intro p _ hp n f d a q P ha _ hqa W A
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨h₀, hh₀, hl, hr⟩ := select_row A hp1 ha hqa
  obtain ⟨rep, _, hsum⟩ := dictionary_bound A h₀ hr
  let entryOf := fun z => Δ A h₀ (rep z)
  refine ⟨{
    C := fun x => (A.A h₀ x).1
    b := fun x => (A.A h₀ x).2
    keep := A.keep h₀
    sub := fun x => Subset.trans (A.inside h₀ hh₀ x) W.sub
    full := fun x => ⟨h₀, A.selfMem h₀ hh₀ x⟩
    retain := hl
    offsets := offsets A
    size := offsets_card A
    mem := offsets_mem A h₀ hh₀
    D := (values A h₀).image entryOf
    Z := fun x y => entryOf (e A h₀ (x, y))
    card := ?_
    entry := ?_
    bound := ?_
  }⟩
  · exact le_trans (Nat.cast_le.mpr card_image_le) (values_card A h₀ hh₀)
  · intro x y
    exact mem_image_of_mem entryOf (mem_image_of_mem (e A h₀) (mem_univ (x, y)))
  · rw [Fintype.sum_prod_type] at hsum
    exact hsum

end

end Conjectures.BenGreen.U4Indexed
