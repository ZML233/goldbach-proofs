import Mathlib
import Conjectures.BenGreen.U4Indexed.Defs

namespace Conjectures.BenGreen.U4Indexed

open scoped Classical
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge (card_linear_fiber_le)

noncomputable section

private abbrev Tag (p n : ℕ) [Fact p.Prime] := ℕ × Aff p n

variable {p n : ℕ} [Fact p.Prime] {f : V p n → ℂ} {d a q : ℝ}
  {P : Packet f d a}

private def wt (z : Tag p n) : ℝ := (p : ℝ) ^ (-(z.1 : ℝ))

private lemma wt_nonneg (z : Tag p n) : 0 ≤ wt z :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

-- Count successful pairs of rows and menus in both orders.
private lemma half_menu (W : Rows P q) (x : V p n)
    (s : Finset (V p n)) (hs : s ⊆ W.U) :
    ∃ m, s.card ≤ 2 * (s.filter fun h =>
      ∃ A ∈ W.menu x m, W.ok h x (valAt A h)).card := by
  let R := fun h m => ∃ A ∈ W.menu x m, W.ok h x (valAt A h)
  have hsum : (∑ _m : V p n, (s.card : ℝ)) ≤
      ∑ m : V p n, 2 * ((s.filter fun h => R h m).card : ℝ) := by
    calc
      _ = ∑ _h ∈ s, (p : ℝ) ^ n := by
        simp only [sum_const, nsmul_eq_mul, card_univ, V,
          Conjectures.BenGreen.U4Transfer.QuadLift.VSpace,
          Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, mul_comm]
      _ ≤ ∑ h ∈ s, 2 * ((univ.filter (R h)).card : ℝ) :=
        sum_le_sum fun h hh => W.many h (hs hh) x
      _ = _ := by
        simp only [natCast_card_filter, ← mul_sum]
        rw [sum_comm]
  obtain ⟨m, _, hm⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨m, by exact_mod_cast hm⟩

private def bump (z : Tag p n) : Tag p n := (z.1 + 1, z.2)

-- The fresh menu and all older labels share the factor p⁻¹.
private lemma bump_bound (hp : 5 ≤ p) (M : Finset (Aff p n)) (T : Finset (Tag p n))
    (hM : (M.card : ℝ) ≤ (p : ℝ) ^ (4 * a))
    (hT : ∑ z ∈ T, wt z ≤ (p : ℝ) ^ (4 * a)) :
    ∑ z ∈ ((M.image fun A => (0, A)) ∪ T).image bump, wt z ≤
      (p : ℝ) ^ (4 * a) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  let S : Finset (Tag p n) := M.image fun A => (0, A)
  have hS : ∑ z ∈ S, wt z ≤ (p : ℝ) ^ (4 * a) := by
    refine (sum_image_le_of_nonneg (fun z _ => wt_nonneg z)).trans ?_
    simpa [wt] using hM
  have hu : ∑ z ∈ S ∪ T, wt z ≤ (∑ z ∈ S, wt z) + ∑ z ∈ T, wt z := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun z _ => wt_nonneg z)
  have he (z : Tag p n) : wt (bump z) = (p : ℝ)⁻¹ * wt z := by
    simp only [wt, bump, Nat.cast_add, Nat.cast_one, neg_add_rev,
      Real.rpow_add hp0, Real.rpow_neg_one]
  refine (sum_image_le_of_nonneg (fun z _ => wt_nonneg z)).trans ?_
  simp_rw [he, ← mul_sum]
  rw [inv_mul_le_iff₀ hp0]
  refine (hu.trans (add_le_add hS hT)).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ p by omega))
    (by positivity)

-- Lemma 8. The induction invariant uses the unnormalized depth sum.
set_option maxHeartbeats 800000 in
private lemma sample_rows (hp : 5 ≤ p) (W : Rows P q) (x : V p n)
    (s : Finset (V p n)) (hs : s ⊆ W.U) :
    ∃ g : V p n → Tag p n,
      (∀ h ∈ s, W.ok h x (valAt (g h).2 h)) ∧
      (∀ h ∈ s, 1 ≤ (g h).1) ∧
      (∑ h ∈ s, ((g h).1 : ℝ)) ≤ 2 * s.card ∧
      (∑ z ∈ s.image g, wt z) ≤ (p : ℝ) ^ (4 * a) := by
  generalize hk : s.card = k
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => (0, 0), ?_⟩
      simp [Real.rpow_nonneg (Nat.cast_nonneg p)]
    obtain ⟨m, hm⟩ := half_menu W x s hs
    let R := fun h => ∃ A ∈ W.menu x m, W.ok h x (valAt A h)
    let r := s.filter fun h => ¬ R h
    have hr : 2 * r.card ≤ s.card := by
      change s.card ≤ 2 * (s.filter R).card at hm
      have he : (s.filter R).card + r.card = s.card :=
        card_filter_add_card_filter_not R
      omega
    have hlt : r.card < k := by have := hne.card_pos; omega
    obtain ⟨g, hg, _, hd, hw⟩ :=
      ih r.card hlt r (Subset.trans (filter_subset _ _) hs) rfl
    let b : V p n → Tag p n := fun h => if e : R h then (0, e.choose) else g h
    refine ⟨fun h => bump (b h), ?_, fun h _ => Nat.succ_pos _, ?_, ?_⟩
    · intro h hh
      change W.ok h x (valAt (b h).2 h)
      by_cases e : R h
      · simp only [b, dite_eq_left e]
        exact e.choose_spec.2
      · simp only [b, dite_eq_right e]
        exact hg h (mem_filter.mpr ⟨hh, e⟩)
    · have he (h : V p n) : ((bump (b h)).1 : ℝ) =
          (if ¬ R h then ((g h).1 : ℝ) else 0) + 1 := by
        by_cases e : R h <;> simp [bump, b, e]
      simp_rw [he]
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hr' : 2 * (r.card : ℝ) ≤ s.card := by exact_mod_cast hr
      rw [← hk, two_mul]
      exact add_le_add (hd.trans hr') le_rfl
    · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
        (fun z _ _ => wt_nonneg z)) (bump_bound hp _ _ (W.size x m) hw)
      intro z hz
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hz
      apply mem_image_of_mem
      by_cases e : R h
      · apply mem_union_left
        simp only [b, dite_eq_left e]
        exact mem_image_of_mem _ e.choose_spec.1
      · apply mem_union_right
        simp only [b, dite_eq_right e]
        exact mem_image_of_mem g (mem_filter.mpr ⟨hh, e⟩)

-- Lemma 9. In each nonempty fiber the denominator cancels its cardinality.
private def fiber (s : Finset (V p n)) (g : V p n → Tag p n) (z : Tag p n) :=
  s.filter fun h => g h = z

private lemma loss_sum (hp : 1 < (p : ℝ)) (s : Finset (V p n))
    (g : V p n → Tag p n) :
    (∑ h ∈ s, (p : ℝ) ^ (loss p n (fiber s g (g h)) - ((g h).1 : ℝ))) =
      (p : ℝ) ^ n * ∑ z ∈ s.image g, wt z := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp
  let F := fun z : Tag p n => (p : ℝ) ^ (loss p n (fiber s g z) - (z.1 : ℝ))
  rw [← sum_fiberwise_of_maps_to' (fun _ => mem_image_of_mem g (s := s)) F, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have hc : 0 < ((fiber s g z).card : ℝ) := by
    obtain ⟨h, hh, he⟩ := mem_image.mp hz
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨h, mem_filter.mpr ⟨hh, he⟩⟩)
  change (∑ _ ∈ fiber s g z, F z) = _
  rw [sum_const, nsmul_eq_mul]
  unfold F loss wt
  rw [sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_logb hp0 hp.ne' (by positivity),
    ← mul_assoc, mul_div_cancel₀ _ hc.ne']

private lemma retain_bound (hp : 1 < (p : ℝ)) (ha : 1 ≤ a)
    (W : Rows P q) (g : V p n → Tag p n)
    (hd : avg W.U (fun h => ((g h).1 : ℝ)) ≤ 2)
    (hw : ∑ z ∈ W.U.image g, wt z ≤ (p : ℝ) ^ (4 * a)) :
    avg W.U (fun h => loss p n (fiber W.U g (g h))) ≤ 7 * a := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp
  have hc : (0 : ℝ) < W.U.card := lt_of_lt_of_le (by positivity) W.mass
  have hn : W.U.Nonempty := card_pos.mp (Nat.cast_pos.mp hc)
  have hj : avg W.U (fun h => loss p n (fiber W.U g (g h)) - ((g h).1 : ℝ)) ≤
      5 * a := by
    apply (Real.rpow_le_rpow_left_iff hp).mp
    refine (mean_pow hn _ hp0).trans ?_
    rw [avg, loss_sum hp, div_le_iff₀ hc]
    calc
      _ ≤ (p : ℝ) ^ n * (p : ℝ) ^ (4 * a) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = (p : ℝ) ^ (5 * a) * ((p : ℝ) ^ (-a) * (p : ℝ) ^ n) := by
        rw [← mul_assoc, ← Real.rpow_add hp0, show 5 * a + -a = 4 * a by ring, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left W.mass (by positivity)
  rw [avg, sum_sub_distrib, sub_div] at hj
  unfold avg at hd ⊢
  linarith

-- Lemma 10. For fixed affine maps, charge their rank only on the
-- coincidence set. The linear fiber bound pays the entire rank factor.
private lemma affine_bound (s : Finset (V p n)) (A B : Aff p n) (j k : ℝ) :
    (∑ h ∈ s, if valAt A h = valAt B h
      then (p : ℝ) ^ (rk (A.1 - B.1) - j - k) else 0) ≤
      (p : ℝ) ^ n * ((p : ℝ) ^ (-j) * (p : ℝ) ^ (-k)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let D := A.1 - B.1
  let v := B.2 - A.2
  have hsub : (s.filter fun h => valAt A h = valAt B h) ⊆
      univ.filter fun h => D h = v := by
    intro h hh
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change A.1 h - B.1 h = B.2 - A.2
    have he : A.1 h + A.2 = B.1 h + B.2 := (mem_filter.mp hh).2
    rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
  have hcard : ((s.filter fun h => valAt A h = valAt B h).card : ℝ) ≤
      (p : ℝ) ^ n * (p : ℝ) ^ (-rk D) :=
    le_trans (Nat.cast_le.mpr (card_le_card hsub)) (card_linear_fiber_le D v)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity :
    0 ≤ (p : ℝ) ^ (rk D - j - k))).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hp, ← Real.rpow_add hp,
    show -rk D + (rk D - j - k) = -j + -k by ring]

private abbrev Triple (p n : ℕ) [Fact p.Prime] := Tag p n × Tag p n × Tag p n

private def tripleAt (tag : V p n → V p n → Tag p n) (t : Pair p n)
    (h : V p n) : Triple p n :=
  (tag t.1 h, tag t.2 h, tag (t.1 + t.2) h)

private def triples (s : Finset (V p n)) (tag : V p n → V p n → Tag p n)
    (t : Pair p n) : Finset (Triple p n) :=
  s.image (tag t.1) ×ˢ (s.image (tag t.2) ×ˢ s.image (tag (t.1 + t.2)))

private lemma triple_mem (s : Finset (V p n)) (tag : V p n → V p n → Tag p n)
    (t : Pair p n) (h : V p n) (hh : h ∈ s) :
    tripleAt tag t h ∈ triples s tag t :=
  mem_product.mpr ⟨mem_image_of_mem _ hh, mem_product.mpr
    ⟨mem_image_of_mem _ hh, mem_image_of_mem _ hh⟩⟩

private def delta (z : Triple p n) : Aff p n := z.1.2 + z.2.1.2 - z.2.2.2

private def price (z : Triple p n) : ℝ :=
  (z.1.1 : ℝ) + (z.2.1.1 : ℝ) + (z.2.2.1 : ℝ)

private def tripleWt (z : Triple p n) := (p : ℝ) ^ (-price z)

private lemma triple_sum (s : Finset (V p n)) (tag : V p n → V p n → Tag p n)
    (hw : ∀ x, ∑ z ∈ s.image (tag x), wt z ≤ (p : ℝ) ^ (4 * a))
    (t : Pair p n) :
    ∑ z ∈ triples s tag t, tripleWt z ≤ (p : ℝ) ^ (12 * a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have he (x y z : Tag p n) : tripleWt (x, y, z) = wt x * (wt y * wt z) := by
    unfold tripleWt price wt
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
    congr 1
    dsimp
    ring
  rw [triples, sum_product]
  simp_rw [sum_product, he, ← mul_sum, ← sum_mul]
  have hn (x : V p n) : 0 ≤ ∑ z ∈ s.image (tag x), wt z :=
    sum_nonneg fun z _ => wt_nonneg z
  refine (mul_le_mul (hw t.1)
    (mul_le_mul (hw t.2) (hw (t.1 + t.2)) (hn _) (by positivity))
    (mul_nonneg (hn _) (hn _)) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp, ← Real.rpow_add hp,
    show 4 * a + (4 * a + 4 * a) = 12 * a by ring]

private def score (h : V p n) (z : Triple p n × Triple p n) : ℝ :=
  if valAt (delta z.1) h = valAt (delta z.2) h
  then (p : ℝ) ^ (rk ((delta z.1).1 - (delta z.2).1) - price z.1 - price z.2)
  else 0

-- The full Cartesian product also works when some positions coincide.
private lemma six_bound (s : Finset (V p n)) (tag : V p n → V p n → Tag p n)
    (hw : ∀ x, ∑ z ∈ s.image (tag x), wt z ≤ (p : ℝ) ^ (4 * a))
    (t u : Pair p n) :
    (∑ h ∈ s, score h (tripleAt tag t h, tripleAt tag u h)) ≤
      (p : ℝ) ^ n * (p : ℝ) ^ (24 * a) := by
  let G := fun h => (tripleAt tag t h, tripleAt tag u h)
  let T := triples s tag t ×ˢ triples s tag u
  have hG : ∀ h ∈ s, G h ∈ T := fun h hh =>
    mem_product.mpr ⟨triple_mem s tag t h hh, triple_mem s tag u h hh⟩
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [← sum_fiberwise_of_maps_to hG (fun h => score h (G h))]
  calc
    _ ≤ ∑ z ∈ T, (p : ℝ) ^ n * (tripleWt z.1 * tripleWt z.2) := by
      refine sum_le_sum fun z _ => ?_
      calc
        _ = ∑ h ∈ s with G h = z, score h z := by
          refine sum_congr rfl fun h hh => ?_
          rw [(mem_filter.mp hh).2]
        _ ≤ _ := affine_bound _ (delta z.1) (delta z.2) (price z.1) (price z.2)
    _ = (p : ℝ) ^ n * ((∑ z ∈ triples s tag t, tripleWt z) *
        ∑ z ∈ triples s tag u, tripleWt z) := by
      rw [← mul_sum, sum_product]
      simp_rw [← mul_sum, ← sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hn : 0 ≤ ∑ z ∈ triples s tag u, tripleWt z :=
        sum_nonneg fun _ _ => Real.rpow_nonneg hp.le _
      refine (mul_le_mul (triple_sum s tag hw t) (triple_sum s tag hw u)
        hn (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hp, show 12 * a + 12 * a = 24 * a by ring]

theorem code : Code := by
  intro p _ hp n f d a q P ha W
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hc : (0 : ℝ) < W.U.card := lt_of_lt_of_le (by positivity) W.mass
  choose tag hv _ hd hw using fun x => sample_rows hp W x W.U (Subset.refl _)
  have cheap (x : V p n) : avg W.U (fun h => ((tag x h).1 : ℝ)) ≤ 2 :=
    (div_le_iff₀ hc).mpr (hd x)
  refine ⟨{
    A := fun h x => (tag x h).2
    k := fun h x => ((tag x h).1 : ℝ)
    valid := fun h hh x => hv x h hh
    cheap := cheap
    keep := fun h x => fiber W.U (tag x) (tag x h)
    inside := fun _ _ _ => filter_subset _ _
    selfMem := fun _ hh _ => mem_filter.mpr ⟨hh, rfl⟩
    same := ?_
    retain := fun x => retain_bound hp1 ha W (tag x) (cheap x) (hw x)
    probe := fun t u => six_bound W.U tag hw t u
  }⟩
  intro h _ x v hv'
  exact congrArg Prod.snd (show tag x v = tag x h from (mem_filter.mp hv').2)

end

end Conjectures.BenGreen.U4Indexed
