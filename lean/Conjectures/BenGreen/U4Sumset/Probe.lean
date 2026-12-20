import Mathlib
import Conjectures.BenGreen.U4Sumset.Defs

namespace Conjectures.BenGreen.U4Sumset

open scoped Classical
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Indexed
open Conjectures.BenGreen.U4Transfer.QuadLift (VSpace)
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge (card_linear_fiber_le)

noncomputable section

namespace Probe

section Averages

variable {α β : Type} {s : Finset α} {f g : α → ℝ}

private lemma avg_mono (h : ∀ x ∈ s, f x ≤ g x) : avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

private lemma avg_nonneg (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ avg s f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

private lemma avg_const (hs : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [avg, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc.ne']

private lemma avg_le (hs : s.Nonempty) {c : ℝ} (h : ∀ x ∈ s, f x ≤ c) :
    avg s f ≤ c :=
  (avg_mono (g := fun _ => c) h).trans_eq (avg_const hs c)

private lemma avg_add (s : Finset α) (f g : α → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by
  simp only [avg, sum_add_distrib, add_div]

private lemma avg_swap (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    avg s (fun x => avg t (f x)) = avg t (fun y => avg s (fun x => f x y)) := by
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]

private lemma exists_le_avg (hs : s.Nonempty) (f : α → ℝ) :
    ∃ x ∈ s, f x ≤ avg s f := by
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image f hs
  exact ⟨x, hx, (avg_const hs (f x)).symm.le.trans (avg_mono hmin)⟩

-- Remove one conditional denominator, passing the remaining factor d inward.
private lemma avg_scale {c d : ℝ} (hc : 0 < c) (hs : c ≤ s.card)
    (hg : ∀ x ∈ s, 0 ≤ g x) (h : ∀ x ∈ s, d * f x ≤ g x) :
    c * d * avg s f ≤ ∑ x ∈ s, g x := by
  have hs' := hc.trans_le hs
  calc
    _ = c * avg s (fun x => d * f x) := by rw [avg, avg, ← mul_sum, mul_div_assoc, mul_assoc]
    _ ≤ c * avg s g := mul_le_mul_of_nonneg_left (avg_mono h) hc.le
    _ ≤ (s.card : ℝ) * avg s g := mul_le_mul_of_nonneg_right hs (avg_nonneg hg)
    _ = _ := by rw [avg, mul_div_cancel₀ _ hs'.ne']

private lemma sum_bound {c C : ℝ} (hs : (s.card : ℝ) ≤ c) (hC : 0 ≤ C)
    (h : ∀ x ∈ s, f x ≤ C) : ∑ x ∈ s, f x ≤ c * C := by
  calc
    _ ≤ ∑ _x ∈ s, C := sum_le_sum h
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hs hC

end Averages

variable {p n : ℕ} [Fact p.Prime] {f : V p n → ℂ} {d a b : ℝ}
  {P : Packet f d a} (B : Book P b)

private lemma card_V : ((univ : Finset (V p n)).card : ℝ) = (p : ℝ) ^ n := by
  simp only [card_univ, V, VSpace, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow]

private lemma avg_submodule {U : Submodule (ZMod p) (V p n)} {c t : ℝ}
    {F : U → ℝ} {G : V p n → ℝ} (hc : 0 < c) (hU : c ≤ Fintype.card U)
    (hG : ∀ x, 0 ≤ G x) (h : ∀ x : U, t * F x ≤ G x) :
    c * t * avg univ F ≤ ∑ x, G x := by
  refine (avg_scale (g := fun x : U => G x) hc (by rwa [card_univ])
    (fun x _ => hG x) (fun x _ => h x)).trans ?_
  exact sum_le_sum_of_injOn (fun x : U => x.val) Subtype.val_injective.injOn
    (subset_univ _) (fun _ _ => le_rfl) (fun x _ _ => hG x)

private lemma representatives_nonempty {h x : V p n} (hh : h ∈ P.H) (hx : x ∈ B.U h) :
    (B.r h x).Nonempty := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (Real.rpow_pos_of_pos hp _) B.pos).trans_le (B.many h hh x hx)))

-- Interchange rows and representatives. Each new row set remembers membership
-- of the representative, so the same step can be repeated for a triple.
private lemma menu_sum {S : Finset (V p n)} (hS : S ⊆ P.H) (x : V p n)
    (g : V p n → B.I → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ B.menu x, ∑ u ∈ S.filter (fun u => i ∈ B.r u x), g u i ≤ C) :
    ∑ u ∈ S, ∑ i ∈ B.r u x, g u i ≤ ((p : ℝ) ^ b * B.s) * C := by
  refine le_trans ?_ (sum_bound (B.cap x) hC h)
  simp only [sum_filter]
  rw [sum_comm (s := B.menu x)]
  refine sum_le_sum fun u hu => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (B.sub u (hS hu) x)]

private def F (h : V p n) :=
  avg univ fun x : B.U h =>
    avg (B.r h x) fun i => (p : ℝ) ^ loss p n (support B x i)

private def G (h : V p n) :=
  avg univ fun x : B.U h =>
    avg univ fun y : B.U h =>
      avg (B.r h x) fun i =>
        avg (B.r h y) fun j =>
          avg (B.r h (x.val + y.val)) fun k =>
            (p : ℝ) ^ rk (B.A i + B.A j - B.A k)

-- Sections 19–20
private lemma support_nonempty {h x : V p n} {i : B.I}
    (hh : h ∈ P.H) (hi : i ∈ B.r h x) : (support B x i).Nonempty :=
  ⟨h, mem_filter.mpr ⟨hh, hi⟩⟩

private lemma support_power (hp : 1 < (p : ℝ)) (x : V p n) (i : B.I)
    (hs : (support B x i).Nonempty) :
    (p : ℝ) ^ loss p n (support B x i) = (p : ℝ) ^ n / (support B x i).card := by
  have hp0 := zero_lt_one.trans hp
  have hc : (0 : ℝ) < (support B x i).card := Nat.cast_pos.mpr hs.card_pos
  exact Real.rpow_logb hp0 hp.ne' (by positivity)

private lemma support_sum (hp : 1 < (p : ℝ)) :
    ∑ h ∈ P.H, ∑ x : V p n, ∑ i ∈ B.r h x, (p : ℝ) ^ loss p n (support B x i) ≤
      (p : ℝ) ^ n * (((p : ℝ) ^ b * B.s) * (p : ℝ) ^ n) := by
  have hs := B.pos
  rw [sum_comm]
  refine sum_bound card_V.le (by positivity) fun x _ => ?_
  refine menu_sum B (Subset.refl _) x (fun _ i => (p : ℝ) ^ loss p n (support B x i))
    (by positivity) fun i _ => ?_
  change ∑ _h ∈ support B x i, (p : ℝ) ^ loss p n (support B x i) ≤ _
  by_cases he : support B x i = ∅
  · rw [he, sum_empty]
    positivity
  obtain ⟨h, hh⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hh, hi⟩ := mem_filter.mp hh
  have hn := support_nonempty B hh hi
  have hc : (0 : ℝ) < (support B x i).card := Nat.cast_pos.mpr hn.card_pos
  rw [sum_const, nsmul_eq_mul, support_power B hp x i hn, mul_div_cancel₀ _ hc.ne']

private lemma support_moment (hp : 1 < (p : ℝ)) :
    avg P.H (F B) ≤ (p : ℝ) ^ (4 * b) := by
  have hp0 := zero_lt_one.trans hp
  have hs := B.pos
  let u := (p : ℝ) ^ (-b) * (p : ℝ) ^ n
  let t := (p : ℝ) ^ (-b) * B.s
  have hu : 0 < u := by unfold u; positivity
  have ht : 0 < t := by unfold t; positivity
  apply le_of_mul_le_mul_left _ (show 0 < u * (u * (t * 1)) by positivity)
  refine le_trans ?_ ((support_sum B hp).trans_eq ?_)
  · refine avg_scale hu B.mass (fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) fun h hh => ?_
    unfold F
    refine avg_submodule hu (B.large h hh)
      (fun _ => sum_nonneg fun _ _ => by positivity) fun x => ?_
    exact avg_scale ht (B.many h hh x x.property)
      (fun _ _ => by positivity) (fun _ _ => (one_mul _).le)
  · have he : (p : ℝ) ^ (4 * b) = ((p : ℝ) ^ b) ^ 4 := by
      rw [mul_comm (4 : ℝ) b]
      simpa using Real.rpow_mul_natCast hp0.le b 4
    unfold u t
    rw [Real.rpow_neg hp0.le, he]
    field_simp

-- Section 21
private lemma affine_probe {h x y : V p n} {i j k : B.I} (hh : h ∈ P.H)
    (hi : i ∈ B.r h x) (hj : j ∈ B.r h y) (hk : k ∈ B.r h (x + y)) :
    (B.A i + B.A j - B.A k) h = -(B.c i + B.c j - B.c k) := by
  apply eq_neg_of_add_eq_zero_left
  rw [LinearMap.sub_apply, LinearMap.add_apply]
  calc
    _ = (B.A i h + B.c i) + (B.A j h + B.c j) -
        (B.A k h + B.c k) := by abel
    _ = 0 := by
      rw [B.eqn h hh x i hi, B.eqn h hh y j hj, B.eqn h hh (x + y) k hk,
        map_add, sub_self]

private lemma fiber_sum (hp : 0 < (p : ℝ)) (D : Mat p n) (v : V p n)
    (S : Finset (V p n)) (hS : ∀ h ∈ S, D h = v) :
    ∑ _h ∈ S, (p : ℝ) ^ rk D ≤ (p : ℝ) ^ n := by
  have hc : (S.card : ℝ) ≤ (p : ℝ) ^ n * (p : ℝ) ^ (-rk D) := by
    refine le_trans ?_ (card_linear_fiber_le D v)
    exact Nat.cast_le.mpr (card_le_card fun h hh => mem_filter.mpr ⟨mem_univ _, hS h hh⟩)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma rank_sum (hp : 0 < (p : ℝ)) :
    ∑ h ∈ P.H, ∑ x : V p n, ∑ y : V p n,
      ∑ i ∈ B.r h x, ∑ j ∈ B.r h y, ∑ k ∈ B.r h (x + y),
        (p : ℝ) ^ rk (B.A i + B.A j - B.A k) ≤
    let N := (p : ℝ) ^ n
    let M := (p : ℝ) ^ b * B.s
    N * (N * (M * (M * (M * N)))) := by
  have hs := B.pos
  dsimp only
  rw [sum_comm]
  refine sum_bound card_V.le (by positivity) fun x _ => ?_
  rw [sum_comm]
  refine sum_bound card_V.le (by positivity) fun y _ => ?_
  refine menu_sum B (Subset.refl _) x (fun h i =>
    ∑ j ∈ B.r h y, ∑ k ∈ B.r h (x + y), (p : ℝ) ^ rk (B.A i + B.A j - B.A k))
    (by positivity) fun i _ => ?_
  refine menu_sum B (filter_subset _ _) y (fun h j =>
    ∑ k ∈ B.r h (x + y), (p : ℝ) ^ rk (B.A i + B.A j - B.A k))
    (by positivity) fun j _ => ?_
  refine menu_sum B ((filter_subset _ _).trans (filter_subset _ _)) (x + y)
    (fun _ k => (p : ℝ) ^ rk (B.A i + B.A j - B.A k))
    (by positivity) fun k _ => ?_
  refine fiber_sum hp _ (-(B.c i + B.c j - B.c k)) _ fun h hh => ?_
  simp only [mem_filter] at hh
  exact affine_probe B hh.1.1.1 hh.1.1.2 hh.1.2 hh.2

set_option maxHeartbeats 600000 in
private lemma rank_moment (hp : 0 < (p : ℝ)) :
    avg P.H (G B) ≤ (p : ℝ) ^ (9 * b) := by
  have hs := B.pos
  let u := (p : ℝ) ^ (-b) * (p : ℝ) ^ n
  let t := (p : ℝ) ^ (-b) * B.s
  have hu : 0 < u := by unfold u; positivity
  have ht : 0 < t := by unfold t; positivity
  apply le_of_mul_le_mul_left _ (show 0 < u * (u * (u * (t * (t * (t * 1))))) by positivity)
  refine le_trans ?_ ((rank_sum B hp).trans_eq ?_)
  · refine avg_scale hu B.mass (fun _ _ => ?_) fun h hh => ?_
    · repeat' refine sum_nonneg fun _ _ => ?_
      positivity
    unfold G
    refine avg_submodule hu (B.large h hh) (fun _ => ?_) fun x => ?_
    · repeat' refine sum_nonneg fun _ _ => ?_
      positivity
    refine avg_submodule hu (B.large h hh) (fun _ => ?_) fun y => ?_
    · repeat' refine sum_nonneg fun _ _ => ?_
      positivity
    refine avg_scale ht (B.many h hh x x.property)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) fun i _ => ?_
    refine avg_scale ht (B.many h hh y y.property)
      (fun _ _ => sum_nonneg fun _ _ => by positivity) fun j _ => ?_
    exact avg_scale ht (B.many h hh _ ((B.U h).add_mem x.property y.property))
      (fun _ _ => by positivity) (fun _ _ => (one_mul _).le)
  · have he : (p : ℝ) ^ (9 * b) = ((p : ℝ) ^ b) ^ 9 := by
      rw [mul_comm (9 : ℝ) b]
      simpa using Real.rpow_mul_natCast hp.le b 9
    unfold u t
    rw [Real.rpow_neg hp.le, he]
    field_simp

-- Section 22
private lemma choose_row (hp : 5 ≤ p) (hb : 1 ≤ b) :
    ∃ h ∈ P.H, F B h ≤ (p : ℝ) ^ (10 * b) ∧ G B h ≤ (p : ℝ) ^ (10 * b) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hp1 : (1 : ℝ) < p := by linarith
  have hp0 := zero_lt_one.trans hp1
  have hH : P.H.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) B.mass))
  obtain ⟨h, hh, hmin⟩ := exists_le_avg hH (fun h => F B h + G B h)
  have hsum : F B h + G B h ≤ (p : ℝ) ^ (10 * b) := by
    refine hmin.trans ?_
    rw [avg_add]
    calc
      _ ≤ (p : ℝ) ^ (4 * b) + (p : ℝ) ^ (9 * b) := by
        exact add_le_add (support_moment B hp1) (rank_moment B hp0)
      _ ≤ 2 * (p : ℝ) ^ (9 * b) := by
        rw [two_mul]
        exact add_le_add_left (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)) _
      _ ≤ (p : ℝ) ^ b * (p : ℝ) ^ (9 * b) := by
        refine mul_le_mul_of_nonneg_right (hp2.trans ?_) (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le hp1.le hb
      _ = _ := by rw [← Real.rpow_add hp0, show b + 9 * b = 10 * b by ring]
  have hF : 0 ≤ F B h :=
    avg_nonneg fun _ _ => avg_nonneg fun _ _ => by positivity
  have hG : 0 ≤ G B h :=
    avg_nonneg fun _ _ => avg_nonneg fun _ _ => avg_nonneg fun _ _ =>
      avg_nonneg fun _ _ => avg_nonneg fun _ _ => by positivity
  exact ⟨h, hh, (le_add_of_nonneg_right hG).trans hsum, (le_add_of_nonneg_left hF).trans hsum⟩

end Probe

open Probe in
theorem probe : Probe := by
  intro p n _ hp f d a b P hb B
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 := zero_lt_one.trans hp1
  obtain ⟨h, hh, hF, hG⟩ := choose_row B hp hb
  refine ⟨h, hh, ?_, ?_⟩
  · apply (Real.rpow_le_rpow_left_iff hp1).mp
    refine (mean_pow univ_nonempty _ hp0).trans (le_trans ?_ hF)
    exact avg_mono fun x _ => mean_pow (representatives_nonempty B hh x.property) _ hp0
  · apply (Real.rpow_le_rpow_left_iff hp1).mp
    refine (mean_pow univ_nonempty _ hp0).trans (le_trans ?_ hG)
    refine avg_mono fun x _ => (mean_pow univ_nonempty _ hp0).trans ?_
    refine avg_mono fun y _ =>
      (mean_pow (representatives_nonempty B hh x.property) _ hp0).trans ?_
    refine avg_mono fun i _ =>
      (mean_pow (representatives_nonempty B hh y.property) _ hp0).trans ?_
    exact avg_mono fun j _ => mean_pow
      (representatives_nonempty B hh ((B.U h).add_mem x.property y.property)) _ hp0

end

end Conjectures.BenGreen.U4Sumset
