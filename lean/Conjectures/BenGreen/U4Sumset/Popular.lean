import Mathlib
import Conjectures.BenGreen.U4Sumset.Defs

namespace Conjectures.BenGreen.U4Sumset

open scoped Classical Pointwise
open Finset

noncomputable section

section Cycle

variable {m : ℕ} {G : Type} [AddCommGroup G]

def Shift (x y t s : Fin m → G) (w : Word m G) : Prop :=
  ∀ i, tri (w i).1 = x i + t i - s i ∧
    tri (w i).2 = y i + t (finRotate m i) - s i

theorem shift_total
    {x y t s : Fin m → G} {w : Word m G}
    (h : Shift x y t s w) :
    total w = ∑ i, (x i - y i) := by
  have e (i : Fin m) :
      tri (w i).1 - tri (w i).2 =
        (x i - y i) + (t i - t (finRotate m i)) := by
    rw [(h i).1, (h i).2]
    abel
  simp only [total, e, sum_add_distrib,
    sum_sub_distrib,
    Equiv.sum_comp (finRotate m) t,
    sub_self, add_zero]

theorem shift_unique
    (hm : 1 ≤ m)
    {x y t s u v : Fin m → G} {w : Word m G}
    (h : Shift x y t s w)
    (g : Shift x y u v w)
    (h0 : t ⟨0,hm⟩ = u ⟨0,hm⟩) :
    t = u ∧ s = v := by
  have step (i : Fin m) (hi : t i = u i) :
      s i = v i ∧
      t (finRotate m i) = u (finRotate m i) := by
    have e := (h i).1.symm.trans (g i).1
    rw [hi] at e
    have es := sub_right_injective e
    have e' := (h i).2.symm.trans (g i).2
    rw [es] at e'
    exact ⟨es, add_left_cancel (sub_left_inj.mp e')⟩
  have all_eq (k : ℕ) :
      t ((finRotate m)^[k] ⟨0,hm⟩) =
      u ((finRotate m)^[k] ⟨0,hm⟩) := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (step _ ih).2
  have he (i : Fin m) : t i = u i := by
    have : NeZero m := ⟨by omega⟩
    have hi := all_eq i.val
    rw [← finCycle_eq_finRotate_iterate (k := i)] at hi
    change t ((0 : Fin m) + i) =
      u ((0 : Fin m) + i) at hi
    simpa using hi
  exact ⟨funext he,
    funext fun i => (step i (he i)).1⟩

end Cycle

section Triples

variable {G : Type} [AddCommGroup G] [DecidableEq G] (T : Finset G)

private def triples (z : G) : Finset (Tri G) :=
  (T ×ˢ (T ×ˢ T)).filter fun w => tri w = z

private lemma mem_triples {z : G} {w : Tri G} :
    w ∈ triples T z ↔ within T w ∧ tri w = z := by
  simp only [triples, mem_filter, mem_product, within]

private def rich (L : ℝ) (z : G) : Prop :=
  L ≤ ((triples T z).card : ℝ)

private def badCount (L : ℝ) (z u : G) : ℝ :=
  (T.filter fun s => ¬ rich T L (z + u - s)).card

private def errors (L : ℝ) (z : G) : ℝ :=
  ∑ u ∈ T, badCount T L z u

-- Count triples satisfying an arbitrary condition on their sum in two ways.
private lemma triple_fiber_sum (P : G → Prop) [DecidablePred P] :
    (∑ z ∈ ((2 : ℕ) • T - T).filter P, ((triples T z).card : ℝ)) =
      ∑ x ∈ T, ∑ u ∈ T, ((T.filter fun s => P (x + u - s)).card : ℝ) := by
  let S := T ×ˢ (T ×ˢ T)
  have eq : (S.filter fun w => tri w ∈ ((2 : ℕ) • T - T).filter P) =
      S.filter fun w => P (tri w) := by
    ext w
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
    obtain ⟨ha, hb, hc⟩ := (show within T w by
      simpa only [S, mem_product, within] using h.1)
    rw [two_smul]
    exact sub_mem_sub (add_mem_add ha hb) hc
  unfold triples
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter S _ tri, eq]
  unfold S
  rw [card_filter, sum_product]
  simp only [card_filter, sum_product, Nat.cast_sum, tri]
  rfl

private lemma triple_image_bound {B N : ℝ} (hB : 0 < B)
    (ht : 0 < (T.card : ℝ)) (hN : N ≤ B * T.card)
    (hs : ((T + T).card : ℝ) ≤ B * N) :
    (((2 : ℕ) • T - T).card : ℝ) ≤ B ^ 6 * T.card := by
  have he : T.Nonempty := card_pos.mp (Nat.cast_pos.mp ht)
  have h := (NNRat.cast_le (K := ℝ)).mpr
    (Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add he T 2 1)
  push_cast at h
  rw [one_smul] at h
  have hr : ((T + T).card : ℝ) / T.card ≤ B ^ 2 := by
    rw [div_le_iff₀ ht, sq, mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left hN hB.le)
  refine h.trans ?_
  rw [show B ^ 6 = (B ^ 2) ^ (2 + 1 : ℕ) by rw [← pow_mul]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) ht.le

private lemma unpopular_total {B L : ℝ} (hB : 2 ≤ B)
    (hL : L = (B ^ 11)⁻¹ * (T.card : ℝ) ^ 2)
    (hs : (((2 : ℕ) • T - T).card : ℝ) ≤ B ^ 6 * T.card) :
    ∑ z ∈ T, errors T L z ≤ (T.card : ℝ) ^ 3 / 32 := by
  have hb : 0 < B := by linarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  let U := ((2 : ℕ) • T - T).filter fun z => ¬ rich T L z
  have hu : (U.card : ℝ) ≤ B ^ 6 * T.card :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hs
  calc
    _ = ∑ z ∈ U, ((triples T z).card : ℝ) :=
      (triple_fiber_sum T (fun z => ¬ rich T L z)).symm
    _ ≤ ∑ _z ∈ U, L := sum_le_sum fun z hz =>
      (lt_of_not_ge (mem_filter.mp hz).2).le
    _ = U.card * L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ B ^ 6 * T.card * L := mul_le_mul_of_nonneg_right hu hL0
    _ = (T.card : ℝ) ^ 3 / B ^ 5 := by
      rw [hL]
      field_simp
    _ ≤ _ := by
      have h5 : (32 : ℝ) ≤ B ^ 5 := by
        convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 5 using 1
        norm_num
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h5

end Triples

section Retention

variable {G : Type} (T : Finset G)

-- The discarded points each contribute at least c to the sum.
private lemma cutoff_bound (f : G → ℝ) (hf : ∀ x, 0 ≤ f x)
    {a c : ℝ} (hc : 0 < c) (hs : ∑ x ∈ T, f x ≤ a * c) :
    (T.card : ℝ) ≤ ((T.filter fun x => f x ≤ c).card : ℝ) + a := by
  let R := T.filter fun x => ¬ f x ≤ c
  have hr : (R.card : ℝ) ≤ a := by
    apply le_of_mul_le_mul_right _ hc
    calc
      _ = ∑ _x ∈ R, c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ R, f x := sum_le_sum fun x hx =>
        (lt_of_not_ge (mem_filter.mp hx).2).le
      _ ≤ ∑ x ∈ T, f x := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun x _ _ => hf x)
      _ ≤ _ := hs
  have he : ((T.filter fun x => f x ≤ c).card : ℝ) + R.card = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) (fun x => f x ≤ c)
  exact he.ge.trans (by gcongr)

variable [AddCommGroup G] [DecidableEq G] (L : ℝ)

private def retained : Finset G :=
  T.filter fun z => errors T L z ≤ (T.card : ℝ) ^ 2 / 16

private def goodLeft (z : G) : Finset G :=
  T.filter fun u => badCount T L z u ≤ (T.card : ℝ) / 4

private def goodRight (z u : G) : Finset G :=
  T.filter fun s => rich T L (z + u - s)

private lemma retain_half (ht : 0 < (T.card : ℝ))
    (he : ∑ z ∈ T, errors T L z ≤ (T.card : ℝ) ^ 3 / 32) :
    (T.card : ℝ) ≤ 2 * (retained T L).card := by
  have h := cutoff_bound T (errors T L)
    (fun z => sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (a := (T.card : ℝ) / 2) (c := (T.card : ℝ) ^ 2 / 16)
    (by positivity) (he.trans_eq (by ring))
  unfold retained
  linarith

private lemma good_left_mass (ht : 0 < (T.card : ℝ))
    {z : G} (hz : z ∈ retained T L) :
    3 * (T.card : ℝ) / 4 ≤ (goodLeft T L z).card := by
  have h := cutoff_bound T (badCount T L z) (fun _ => Nat.cast_nonneg _)
    (a := (T.card : ℝ) / 4) (c := (T.card : ℝ) / 4)
    (by positivity) ((mem_filter.mp hz).2.trans_eq (by ring))
  unfold goodLeft
  linarith

private lemma good_right_mass {z u : G} (hu : u ∈ goodLeft T L z) :
    3 * (T.card : ℝ) / 4 ≤ (goodRight T L z u).card := by
  have h : ((goodRight T L z u).card : ℝ) + badCount T L z u = T.card := by
    unfold goodRight badCount
    exact_mod_cast card_filter_add_card_filter_not (s := T)
      (fun s => rich T L (z + u - s))
  linarith only [h, (mem_filter.mp hu).2]

omit [AddCommGroup G] in
private lemma intersection_half {A C : Finset G} (ha : A ⊆ T) (hc : C ⊆ T)
    (hA : 3 * (T.card : ℝ) / 4 ≤ A.card)
    (hC : 3 * (T.card : ℝ) / 4 ≤ C.card) :
    (T.card : ℝ) / 2 ≤ (A ∩ C).card := by
  have hu : ((A ∪ C).card : ℝ) ≤ T.card :=
    Nat.cast_le.mpr (card_le_card (union_subset ha hc))
  have he : ((A ∪ C).card : ℝ) + (A ∩ C).card = (A.card : ℝ) + C.card := by
    exact_mod_cast card_union_add_card_inter A C
  linarith

end Retention


section Choices

variable {m : ℕ} {G : Type}

private lemma pi_card_lower {A : Type} (F : Fin m → Finset A)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, a ≤ (F i).card) :
    a ^ m ≤ ((Fintype.piFinset F).card : ℝ) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ = ∏ _i : Fin m, a := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => ha) (fun i _ => h i)

private lemma sigma_card_lower {A C : Type} {S : Finset A} {F : A → Finset C}
    {a b : ℝ} (hb : 0 ≤ b) (hS : a ≤ S.card) (hF : ∀ i ∈ S, b ≤ (F i).card) :
    a * b ≤ ((S.sigma (α := fun _ => C) F).card : ℝ) := by
  rw [card_sigma, Nat.cast_sum]
  calc
    _ ≤ S.card * b := mul_le_mul_of_nonneg_right hS hb
    _ = ∑ _i ∈ S, b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hF

variable [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (L : ℝ) (x y : Fin m → G)

-- The predecessor constraint on t i supplies the rotated shift for y.
private def firstShifts : Finset (Fin m → G) :=
  Fintype.piFinset fun i =>
    goodLeft T L (x i) ∩ goodLeft T L (y ((finRotate m).symm i))

private def secondShifts (t : Fin m → G) : Finset (Fin m → G) :=
  Fintype.piFinset fun i =>
    goodRight T L (x i) (t i) ∩ goodRight T L (y i) (t (finRotate m i))

private def wordFiber (t s : Fin m → G) : Finset (Word m G) :=
  Fintype.piFinset fun i =>
    triples T (x i + t i - s i) ×ˢ triples T (y i + t (finRotate m i) - s i)

private lemma shift_choices (ht : 0 < (T.card : ℝ))
    (hx : ∀ i, x i ∈ retained T L) (hy : ∀ i, y i ∈ retained T L) :
    ((T.card : ℝ) / 2) ^ m ≤ (firstShifts T L x y).card := by
  apply pi_card_lower _ (by positivity)
  intro i
  exact intersection_half T (filter_subset _ _) (filter_subset _ _)
    (good_left_mass T L ht (hx i)) (good_left_mass T L ht (hy _))

private lemma second_shift_choices {t : Fin m → G} (ht : t ∈ firstShifts T L x y) :
    ((T.card : ℝ) / 2) ^ m ≤ (secondShifts T L x y t).card := by
  apply pi_card_lower _ (by positivity)
  intro i
  have h := Fintype.mem_piFinset.mp ht
  have hx : t i ∈ goodLeft T L (x i) := (mem_inter.mp (h i)).1
  have hy : t (finRotate m i) ∈ goodLeft T L (y i) := by
    simpa only [Equiv.symm_apply_apply] using (mem_inter.mp (h (finRotate m i))).2
  exact intersection_half T (filter_subset _ _) (filter_subset _ _)
    (good_right_mass T L hx) (good_right_mass T L hy)

private lemma word_choices (hL : 0 ≤ L) {t s : Fin m → G}
    (hs : s ∈ secondShifts T L x y t) :
    (L ^ 2) ^ m ≤ (wordFiber T x y t s).card := by
  apply pi_card_lower _ (by positivity)
  intro i
  obtain ⟨hx, hy⟩ := mem_inter.mp (Fintype.mem_piFinset.mp hs i)
  rw [card_product, Nat.cast_mul, sq]
  exact mul_le_mul (mem_filter.mp hx).2 (mem_filter.mp hy).2 hL (Nat.cast_nonneg _)

private lemma wordFiber_spec {t s : Fin m → G} {w : Word m G}
    (hw : w ∈ wordFiber T x y t s) :
    Shift x y t s w ∧ ∀ i, within T (w i).1 ∧ within T (w i).2 := by
  have h := Fintype.mem_piFinset.mp hw
  simp only [mem_product, mem_triples] at h
  exact ⟨fun i => ⟨(h i).1.2, (h i).2.2⟩, fun i => ⟨(h i).1.1, (h i).2.1⟩⟩

private def witnesses : Finset (Σ _t : Fin m → G, Σ _s : Fin m → G, Word m G) :=
  (firstShifts T L x y).sigma fun t =>
    (secondShifts T L x y t).sigma fun s => wordFiber T x y t s

private lemma witnesses_lower (ht : 0 < (T.card : ℝ)) (hL : 0 ≤ L)
    (hx : ∀ i, x i ∈ retained T L) (hy : ∀ i, y i ∈ retained T L) :
    ((T.card : ℝ) / 2) ^ m * (((T.card : ℝ) / 2) ^ m * (L ^ 2) ^ m) ≤
      (witnesses T L x y).card := by
  unfold witnesses
  refine sigma_card_lower (by positivity) (shift_choices T L x y ht hx hy) ?_
  intro t ht'
  exact sigma_card_lower (by positivity) (second_shift_choices T L x y ht')
    (fun _ hs => word_choices T L x y hL hs)

end Choices


section Multiplicity

private lemma word_mem {m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    {T : Finset G} {w : Word m G} {z : G} (hz : total w = z)
    (hw : ∀ i, within T (w i).1 ∧ within T (w i).2) :
    w ∈ words m T z :=
  mem_filter.mpr ⟨mem_univ w, hz, hw⟩

variable {m : ℕ} {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (T : Finset G) (L : ℝ)

-- The word and the initial value of t recover the entire witness.
private lemma witnesses_upper (hm : 1 ≤ m) (x y : Fin m → G) :
    (witnesses T L x y).card ≤
      (words m T (∑ i, (x i - y i))).card * T.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun d => (d.2.2, d.1 ⟨0, hm⟩))
  · rintro ⟨t, s, w⟩ h
    obtain ⟨ht, _, hw⟩ := (show t ∈ firstShifts T L x y ∧
        s ∈ secondShifts T L x y t ∧ w ∈ wordFiber T x y t s by
      simpa only [Finset.mem_coe, witnesses, mem_sigma] using h)
    obtain ⟨hshift, hwithin⟩ := wordFiber_spec T x y hw
    have h0 := (mem_inter.mp (Fintype.mem_piFinset.mp ht ⟨0, hm⟩)).1
    exact mem_product.mpr
      ⟨word_mem (shift_total hshift) hwithin, (mem_filter.mp h0).1⟩
  · rintro ⟨t, s, w⟩ h ⟨u, v, w'⟩ g e
    change (w, t ⟨0, hm⟩) = (w', u ⟨0, hm⟩) at e
    obtain ⟨rfl, h0⟩ := Prod.mk.inj e
    have hw : w ∈ wordFiber T x y t s := (mem_sigma.mp (mem_sigma.mp h).2).2
    have gw : w ∈ wordFiber T x y u v := (mem_sigma.mp (mem_sigma.mp g).2).2
    obtain ⟨rfl, rfl⟩ := shift_unique hm
      (wordFiber_spec T x y hw).1 (wordFiber_spec T x y gw).1 h0
    rfl

omit [Fintype G] in
private lemma nsmul_rep {D : Finset G} {v : G} (h : v ∈ m • D) :
    ∃ x : Fin m → G, (∀ i, x i ∈ D) ∧ ∑ i, x i = v := by
  change v ∈ (↑(m • D) : Set G) at h
  rw [Finset.coe_nsmul, Set.mem_nsmul_iff_sum] at h
  exact h

private lemma word_lower (hm : 1 ≤ m) (ht : 0 < (T.card : ℝ)) (hL : 0 ≤ L)
    {z : G} (hz : z ∈ m • retained T L - m • retained T L) :
    ((T.card : ℝ) / 2 * L) ^ (2 * m) ≤ (words m T z).card * (T.card : ℝ) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hz
  obtain ⟨x, hx, rfl⟩ := nsmul_rep ha
  obtain ⟨y, hy, rfl⟩ := nsmul_rep hb
  rw [← sum_sub_distrib]
  calc
    _ = ((T.card : ℝ) / 2) ^ m * (((T.card : ℝ) / 2) ^ m * (L ^ 2) ^ m) := by
      rw [pow_mul, mul_pow, sq ((T.card : ℝ) / 2), mul_pow, mul_pow, mul_assoc]
    _ ≤ (witnesses T L x y).card := witnesses_lower T L x y ht hL hx hy
    _ ≤ _ := by exact_mod_cast witnesses_upper T L hm x y

end Multiplicity

-- Absorb the multiplicity using t ≤ N. Each of the 2m triple slots
-- contributes at least N³ / B¹⁵ after counting its share of the shifts.
private lemma normalize_count {B N t L W : ℝ} {m : ℕ}
    (hB : 2 ≤ B) (hN : 0 < N) (ht : 0 < t)
    (hlo : N ≤ B * t) (hhi : t ≤ N) (hL : L = (B ^ 11)⁻¹ * t ^ 2)
    (hW : 0 ≤ W) (hw : (t / 2 * L) ^ (2 * m) ≤ W * t) :
    (B ^ (30 * m))⁻¹ * (N ^ (6 * m) / N) ≤ W := by
  have hb : 0 < B := by linarith
  have hslot : N ^ 3 / B ^ 15 ≤ t / 2 * L := by
    calc
      _ ≤ (B * t) ^ 3 / B ^ 15 := by gcongr
      _ = t / B * L := by rw [hL]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left ht.le (by norm_num) hB) (by rw [hL]; positivity)
  apply le_of_mul_le_mul_right _ hN
  rw [← mul_div_assoc, div_mul_cancel₀ _ hN.ne']
  calc
    _ = (N ^ 3 / B ^ 15) ^ (2 * m) := by
      rw [div_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc, ← Nat.mul_assoc,
        div_eq_mul_inv, mul_comm]
    _ ≤ (t / 2 * L) ^ (2 * m) := pow_le_pow_left₀ (by positivity) hslot _
    _ ≤ W * t := hw
    _ ≤ W * N := mul_le_mul_of_nonneg_left hhi hW

private lemma negative_power {p : ℝ} (hp : 0 < p) (q : ℝ) (k : ℕ) :
    p ^ (-((k : ℝ) * q)) = ((p ^ q) ^ k)⁻¹ := by
  rw [Real.rpow_neg hp.le, mul_comm, Real.rpow_mul_natCast hp.le]

theorem popular : Popular := by
  intro m p n _ hm _ T q hsmall
  obtain ⟨_, hB, hlo, hhi, hs⟩ := hsmall
  let B := (p : ℝ) ^ q
  let N := (p : ℝ) ^ n
  let L := (p : ℝ) ^ (-(11 * q)) * (T.card : ℝ) ^ 2
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hb : 0 < B := by unfold B; positivity
  have hn : 0 < N := by unfold N; positivity
  have ht : 0 < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hlo
  have hl : N ≤ B * T.card := by
    rw [Real.rpow_neg hp.le] at hlo
    exact (inv_mul_le_iff₀ hb).mp hlo
  have hL : L = (B ^ 11)⁻¹ * (T.card : ℝ) ^ 2 := by
    have e : (p : ℝ) ^ (-(11 * q)) = (B ^ 11)⁻¹ := by
      simpa only [Nat.cast_ofNat] using negative_power hp q 11
    exact congrArg (· * (T.card : ℝ) ^ 2) e
  have him := triple_image_bound T hb ht hl hs
  have he := unpopular_total T hB hL him
  refine ⟨retained T L, filter_subset _ _, retain_half T L ht he, ?_⟩
  intro z hz
  have hw := word_lower T L hm ht (by rw [hL]; positivity) hz
  have e : (p : ℝ) ^ (-(30 * (m : ℝ) * q)) = (B ^ (30 * m))⁻¹ := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using negative_power hp q (30 * m)
  rw [e]
  exact normalize_count hB hn ht hl hhi hL (Nat.cast_nonneg _) hw

end

end Conjectures.BenGreen.U4Sumset
