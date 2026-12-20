import Mathlib
import Conjectures.BenGreen.U4Cubic.MiddleDefs
import Conjectures.BenGreen.U4Pruning

namespace Conjectures.BenGreen.U4Cubic.MiddlePruning

open scoped BigOperators Classical
open Finset
open Conjectures.BenGreen.U4Cubic.Middle

noncomputable section

variable {p n r : ℕ} [Fact p.Prime]

private abbrev Rep (p n r : ℕ) := (Fin r → V p n) × (Fin r → V p n)
private abbrev Triple (p n r : ℕ) := Rep p n r × Rep p n r × Rep p n r
private abbrev Mixed (p n r : ℕ) := V p n × V p n × Rep p n r × Rep p n r

private def inside (S : Finset (V p n)) (Y : Rep p n r) : Prop :=
  ∀ i, Y.1 i ∈ S ∧ Y.2 i ∈ S

private def vec (c : Fin r → ZMod p) (Y : Rep p n r) :=
  ∑ i, c i • (Y.1 i - Y.2 i)

private def matSum (M : V p n → Mat p n) (c : Fin r → ZMod p) (Y : Rep p n r) :=
  ∑ i, c i • (M (Y.1 i) - M (Y.2 i))

private def reps (S : Finset (V p n)) (c : Fin r → ZMod p) (v : V p n) :=
  univ.filter fun Y : Rep p n r =>
    (∀ i, Y.1 i ∈ S ∧ Y.2 i ∈ S) ∧ (∑ i, c i • (Y.1 i - Y.2 i)) = v

set_option synthInstance.maxSize 512 in
private def rel₁ (c : Fin r → ZMod p) : Finset (Triple p n r) :=
  univ.filter fun t => vec c t.1 + vec c t.2.1 - vec c t.2.2 = 0

private def rel₂ (c : Fin r → ZMod p) : Finset (Mixed p n r) :=
  univ.filter fun t => t.1 - t.2.1 + vec c t.2.2.1 - vec c t.2.2.2 = 0

private def wt₁ (M : V p n → Mat p n) (c : Fin r → ZMod p)
    (D : Finset (V p n)) (t : Triple p n r) : ℝ :=
  if inside D t.1 ∧ inside D t.2.1 ∧ inside D t.2.2 then
    (p : ℝ) ^ rk (matSum M c t.1 + matSum M c t.2.1 - matSum M c t.2.2)
  else 0

private def wt₂ (M : V p n → Mat p n) (c : Fin r → ZMod p)
    (D : Finset (V p n)) (t : Mixed p n r) : ℝ :=
  if t.1 ∈ D ∧ t.2.1 ∈ D ∧ inside D t.2.2.1 ∧ inside D t.2.2.2 then
    (p : ℝ) ^ rk (M t.1 - M t.2.1 + matSum M c t.2.2.1 - matSum M c t.2.2.2)
  else 0

private def E₁ (M : V p n → Mat p n) (D : Finset (V p n)) (c : Fin r → ZMod p) :=
  ∑ t ∈ rel₁ (n := n) c, wt₁ M c D t

private def E₂ (M : V p n → Mat p n) (D : Finset (V p n)) (c : Fin r → ZMod p) :=
  ∑ t ∈ rel₂ (n := n) c, wt₂ M c D t

private lemma wt₁_nn (M : V p n → Mat p n) (c : Fin r → ZMod p)
    (D : Finset (V p n)) (t : Triple p n r) : 0 ≤ wt₁ M c D t := by
  unfold wt₁
  split <;> positivity

private lemma wt₂_nn (M : V p n → Mat p n) (c : Fin r → ZMod p)
    (D : Finset (V p n)) (t : Mixed p n r) : 0 ≤ wt₂ M c D t := by
  unfold wt₂
  split <;> positivity

/- Each representation contributes two blocks with opposite coefficients. -/
private abbrev Block (r : ℕ) := Fin r × Bool

private def rows (Y : Rep p n r) (i : Block r) := if i.2 then Y.1 i.1 else Y.2 i.1

private def coeff (c : Fin r → ZMod p) (i : Block r) := if i.2 then c i.1 else -c i.1

omit [Fact p.Prime] in
private lemma rows_mem (Y : Rep p n r) (D : Finset (V p n)) :
    (∀ i, rows Y i ∈ D) ↔ inside D Y := by
  simp [rows, inside, Prod.forall, Bool.forall_bool, and_comm]

private lemma neg_mat (s : ZMod p) (B : Mat p n) : (-s) • B = -(s • B) :=
  neg_smul s B

private lemma coeff_sum (c : Fin r → ZMod p) : ∑ i, coeff c i = 0 := by
  simp [coeff, Fintype.sum_prod_type]

private lemma vec_sum (c : Fin r → ZMod p) (Y : Rep p n r) :
    ∑ i, coeff c i • rows Y i = vec c Y := by
  simp [coeff, rows, Fintype.sum_prod_type, vec, sum_add_distrib, sub_eq_add_neg]

private lemma mat_sum (M : V p n → Mat p n) (c : Fin r → ZMod p) (Y : Rep p n r) :
    ∑ i, coeff c i • M (rows Y i) = matSum M c Y := by
  simp [coeff, rows, Fintype.sum_prod_type, matSum, neg_mat, sum_add_distrib, sub_eq_add_neg]

variable {f : V p n → ℂ} {d a : ℝ}

private lemma incidence (P : Packet f d a) {α ι : Type} [Fintype ι]
    (T : Finset α) (y : α → ι → V p n) (s : ι → ZMod p)
    (hs : ∑ i, s i = 0) (hy : ∀ t ∈ T, ∑ i, s i • y t i = 0) :
    (∑ m, ∑ t ∈ T, if ∀ i, y t i ∈ P.D m then
      (p : ℝ) ^ rk (∑ i, s i • P.M (y t i)) else 0) ≤ (p : ℝ) ^ n * T.card :=
  weighted_incidence_bound P.D P.M (fun m => P.Q m (P.j m))
    P.b (fun m => P.q m (P.j m)) P.agree T y (fun _ => s) (fun _ _ => hs) hy

set_option maxHeartbeats 800000 in
private lemma incidence₁ (P : Packet f d a) (c : Fin r → ZMod p) :
    (∑ m, E₁ P.M (P.D m) c) ≤ (p : ℝ) ^ n * (rel₁ (n := n) c).card := by
  let y (t : Triple p n r) := Sum.elim (rows t.1) (Sum.elim (rows t.2.1) (rows t.2.2))
  let s := Sum.elim (coeff c) (Sum.elim (coeff c) (fun i => -coeff c i))
  have hs : ∑ i, s i = 0 := by
    simp only [s, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib, coeff_sum]
    simp
  have hy : ∀ t ∈ rel₁ (n := n) c, ∑ i, s i • y t i = 0 := by
    intro t ht
    simpa only [y, s, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_smul,
      sum_neg_distrib, vec_sum, sub_eq_add_neg, add_assoc] using (mem_filter.mp ht).2
  simpa only [E₁, wt₁, y, s, Sum.forall, Sum.elim_inl, Sum.elim_inr, rows_mem,
    Fintype.sum_sum_type, sum_neg_distrib, mat_sum, neg_mat, sub_eq_add_neg, add_assoc]
    using incidence P (rel₁ c) y s hs hy

set_option maxHeartbeats 800000 in
private lemma incidence₂ (P : Packet f d a) (c : Fin r → ZMod p) :
    (∑ m, E₂ P.M (P.D m) c) ≤ (p : ℝ) ^ n * (rel₂ (n := n) c).card := by
  let y (t : Mixed p n r) := Sum.elim (fun _ : Unit => t.1)
    (Sum.elim (fun _ : Unit => t.2.1) (Sum.elim (rows t.2.2.1) (rows t.2.2.2)))
  let s := Sum.elim (fun _ : Unit => (1 : ZMod p))
    (Sum.elim (fun _ : Unit => (-1 : ZMod p)) (Sum.elim (coeff c) (fun i => -coeff c i)))
  have hs : ∑ i, s i = 0 := by
    simp only [s, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib, coeff_sum]
    simp
  have hy : ∀ t ∈ rel₂ (n := n) c, ∑ i, s i • y t i = 0 := by
    intro t ht
    simpa only [y, s, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_smul,
      sum_neg_distrib, vec_sum, sub_eq_add_neg, add_assoc, Fintype.sum_unique, one_smul]
      using (mem_filter.mp ht).2
  simpa only [E₂, wt₂, y, s, rows_mem, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_sum_type, sum_neg_distrib, mat_sum, neg_mat, sub_eq_add_neg, add_assoc,
    Fintype.sum_unique, one_smul, forall_const]
    using incidence P (rel₂ c) y s hs hy

/- Translating the zero fiber by a section of the relation gives an injection.
   Keeping the extra factor of the ambient size avoids truncated exponents. -/
private lemma count_relation {α : Type} [Fintype α] [AddGroup α]
    (F : α → V p n) (hadd : ∀ x y, F (x + y) = F x + F y)
    (hsur : Function.Surjective F) :
    (p : ℝ) ^ n * ((univ.filter fun x => F x = 0).card : ℝ) ≤ Fintype.card α := by
  choose g hg using hsur
  let T := univ.filter fun x => F x = 0
  have h : (univ ×ˢ T : Finset (V p n × α)).card ≤ (univ : Finset α).card := by
    apply card_le_card_of_injOn (fun t => g t.1 + t.2) (fun _ _ => mem_univ _)
    rintro ⟨v,x⟩ hx ⟨w,y⟩ hy he
    have hx' : F x = 0 := (mem_filter.mp (mem_product.mp hx).2).2
    have hy' : F y = 0 := (mem_filter.mp (mem_product.mp hy).2).2
    change g v + x = g w + y at he
    have hv := congrArg F he
    rw [hadd, hadd, hg, hg, hx', hy', add_zero, add_zero] at hv
    subst w
    exact Prod.ext rfl (add_left_cancel he)
  simp only [card_product, card_univ, V, U4Transfer.QuadLift.VSpace,
    Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
  exact_mod_cast h

private lemma vec_add (c : Fin r → ZMod p) (Y Z : Rep p n r) :
    vec c (Y + Z) = vec c Y + vec c Z := by
  unfold vec
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← smul_add]
  congr 1
  abel

private lemma vec_surj (c : Fin r → ZMod p) (hr : 0 < r) (hc : ∀ i, c i ≠ 0) :
    Function.Surjective (vec (n := n) c) := by
  intro v
  let j : Fin r := ⟨0, hr⟩
  refine ⟨(Pi.single j ((c j)⁻¹ • v), 0), ?_⟩
  simp [vec, Pi.single_apply, smul_ite, smul_smul, hc]

private def volume (N : ℝ) (r : ℕ) := N ^ (2 * r)

private lemma volume_pos {N : ℝ} (hN : 0 < N) (r : ℕ) : 0 < volume N r :=
  pow_pos hN _

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
private lemma total₁ (P : Packet f d a) (c : Fin r → ZMod p)
    (hr : 0 < r) (hc : ∀ i, c i ≠ 0) :
    (∑ m, E₁ P.M (P.D m) c) ≤ volume ((p : ℝ)^n) r ^ 3 := by
  refine (incidence₁ P c).trans ?_
  let F (t : Triple p n r) := vec c t.1 + vec c t.2.1 - vec c t.2.2
  have hadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    simp only [F, Prod.fst_add, Prod.snd_add, vec_add]
    abel
  have hs : Function.Surjective F := by
    intro v
    obtain ⟨Y,hY⟩ := vec_surj c hr hc v
    exact ⟨(Y, Y, Y), by simp [F, hY]⟩
  refine (count_relation F hadd hs).trans_eq ?_
  simp only [Triple, Rep, V, U4Transfer.QuadLift.VSpace, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_mul, Nat.cast_pow,
    volume, pow_mul', sq]
  ring

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
private lemma total₂ (P : Packet f d a) (c : Fin r → ZMod p) :
    (∑ m, E₂ P.M (P.D m) c) ≤ ((p : ℝ)^n)^2 * volume ((p : ℝ)^n) r ^ 2 := by
  refine (incidence₂ P c).trans ?_
  let F (t : Mixed p n r) := t.1 - t.2.1 + vec c t.2.2.1 - vec c t.2.2.2
  have hadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    simp only [F, Prod.fst_add, Prod.snd_add, vec_add]
    abel
  have hs : Function.Surjective F := by
    intro v
    exact ⟨(v, 0, 0, 0), by simp [F]⟩
  refine (count_relation F hadd hs).trans_eq ?_
  simp only [Mixed, Rep, V, U4Transfer.QuadLift.VSpace, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_mul, Nat.cast_pow,
    volume, pow_mul', sq]
  ring

/- Simultaneous selection. The normalized sum of both costs has total at most
   twice the number of possible coefficient lists. -/
private lemma pick_column {α : Type} [Fintype α] (deg e : α → ℝ)
    {N b C : ℝ} (hN : 0 < N) (hb : 0 < b) (hC : 0 < C)
    (hcard : (Fintype.card α : ℝ) = N)
    (hd : ∀ m, deg m ≤ N) (he : ∀ m, 0 ≤ e m)
    (edges : 2 * b * N ^ 2 ≤ ∑ m, deg m)
    (costs : ∑ m, e m ≤ 2 * (b * C)) :
    ∃ m, N * b ≤ deg m ∧ N * e m ≤ 4 * C := by
  by_contra! h
  have hpoint (m : α) : 4 * C * deg m ≤ 4 * C * (N * b) + N ^ 2 * e m := by
    by_cases hm : N * b ≤ deg m
    · have hh := mul_le_mul_of_nonneg_left (h m hm).le hN.le
      have hh' := mul_le_mul_of_nonneg_left (hd m) (show 0 ≤ 4 * C by positivity)
      linarith only [hh, hh', show 0 < 4 * C * (N * b) by positivity]
    · exact (mul_le_mul_of_nonneg_left (le_of_not_ge hm) (by positivity)).trans
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (he m)))
  have hs := sum_le_sum (s := univ) fun m _ => hpoint m
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, hcard,
    ← mul_sum, ← mul_sum] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left edges (show 0 ≤ 4 * C by positivity),
    mul_le_mul_of_nonneg_left costs (sq_nonneg N), show 0 < C * b * N^2 by positivity]

private lemma cardV : (Fintype.card (V p n) : ℝ) = (p : ℝ)^n := by
  simp [V, U4Transfer.QuadLift.VSpace, ZMod.card]

private def loss (p r : ℕ) (a : ℝ) := 4 * (p : ℝ) ^ (a + r)

set_option maxHeartbeats 1000000 in
private lemma select (P : Packet f d a) (hr : 0 < r) :
    let N := (p : ℝ)^n
    let B := volume N r
    ∃ m, N * (p : ℝ)^(-a) ≤ (P.D m).card ∧
      ∀ c : Fin r → ZMod p, (∀ i, c i ≠ 0) →
        N * E₁ P.M (P.D m) c ≤ loss p r a * B ^ 3 ∧
        N * E₂ P.M (P.D m) c ≤ loss p r a * (N ^ 2 * B ^ 2) := by
  intro N B
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hN : 0 < N := pow_pos hp _
  have hB : 0 < B := volume_pos hN r
  let C := univ.filter fun c : Fin r → ZMod p => ∀ i, c i ≠ 0
  let F (m : V p n) (c : Fin r → ZMod p) := E₁ P.M (P.D m) c / B^3
  let G (m : V p n) (c : Fin r → ZMod p) := E₂ P.M (P.D m) c / (N^2 * B^2)
  let e (m : V p n) := ∑ c ∈ C, (F m c + G m c)
  have hF (m c) : 0 ≤ F m c :=
    div_nonneg (sum_nonneg fun t _ => wt₁_nn _ _ _ t) (by positivity)
  have hG (m c) : 0 ≤ G m c :=
    div_nonneg (sum_nonneg fun t _ => wt₂_nn _ _ _ t) (by positivity)
  have he (m) : 0 ≤ e m := sum_nonneg fun c _ => add_nonneg (hF m c) (hG m c)
  have hs : ∑ m, e m ≤ 2 * ((p : ℝ)^(-a) * (p : ℝ)^(a + r)) := by
    unfold e
    rw [sum_comm, ← Real.rpow_add hp, neg_add_cancel_left, Real.rpow_natCast]
    refine le_trans (b := ∑ _c ∈ C, (1 + 1 : ℝ)) (sum_le_sum ?_) ?_
    · intro c hc
      unfold F G
      rw [sum_add_distrib, ← sum_div, ← sum_div]
      exact add_le_add ((div_le_one (by positivity)).mpr
        (total₁ P c hr (mem_filter.mp hc).2)) ((div_le_one (by positivity)).mpr (total₂ P c))
    · have hC : (C.card : ℝ) ≤ (p : ℝ)^r := by
        have h := card_le_univ C
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
        exact_mod_cast h
      rw [sum_const, nsmul_eq_mul]
      linarith only [hC]
  have hd (m) : ((P.D m).card : ℝ) ≤ N :=
    (Nat.cast_le.mpr (card_le_univ _)).trans_eq cardV
  obtain ⟨m,hm,hm'⟩ := pick_column (fun m => ((P.D m).card : ℝ)) e hN
    (Real.rpow_pos_of_pos hp (-a)) (Real.rpow_pos_of_pos hp (a + r)) cardV hd he P.edges hs
  refine ⟨m,hm,fun c hc => ?_⟩
  have hfg : F m c + G m c ≤ e m :=
    single_le_sum (f := fun c => F m c + G m c)
      (fun z _ => add_nonneg (hF m z) (hG m z)) (mem_filter.mpr ⟨mem_univ _,hc⟩)
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < B^3)).mp
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (hG m c)).trans hfg) hN.le).trans hm'
  · apply (div_le_iff₀ (by positivity : 0 < N^2 * B^2)).mp
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (hF m c)).trans hfg) hN.le).trans hm'

/- The represented vectors are determined by the tuple. Grouping by these
   vectors counts each tuple once, even if two of the vectors agree. -/
private lemma fibers {α β : Type} [DecidableEq β] (T : Finset α) (K : Finset β)
    (key : α → β) (w : α → ℝ) (g : β → ℝ) (hw : ∀ t, 0 ≤ w t)
    (h : ∀ k ∈ K, g k ≤ ∑ t ∈ T with key t = k, w t) :
    ∑ k ∈ K, g k ≤ ∑ t ∈ T, w t := by
  refine (sum_le_sum h).trans ?_
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => hw t)

private lemma rep_spec {S D : Finset (V p n)} {c : Fin r → ZMod p}
    {Y : Rep p n r} {v : V p n} (hSD : S ⊆ D) (hY : Y ∈ reps S c v) :
    inside D Y ∧ vec c Y = v := by
  obtain ⟨_,h,e⟩ := mem_filter.mp hY
  exact ⟨fun i => ⟨hSD (h i).1, hSD (h i).2⟩, e⟩

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
private lemma sum₁ (M : V p n → Mat p n) (c : Fin r → ZMod p)
    (W S D : Finset (V p n)) (hSD : S ⊆ D) :
    (∑ v ∈ W, ∑ w ∈ W, ∑ X ∈ reps S c v, ∑ Y ∈ reps S c w,
      ∑ Z ∈ reps S c (v + w),
        (p : ℝ) ^ rk (matSum M c X + matSum M c Y - matSum M c Z)) ≤ E₁ M D c := by
  let key (t : Triple p n r) := (vec c t.1, vec c t.2.1)
  rw [← sum_product']
  refine fibers (rel₁ c) (W ×ˢ W) key (wt₁ M c D) _ (wt₁_nn _ _ _) ?_
  rintro ⟨v,w⟩ _
  let T := reps S c v ×ˢ (reps S c w ×ˢ reps S c (v+w))
  have ht (t : Triple p n r) (h : t ∈ T) :
      t ∈ rel₁ c ∧ key t = (v,w) ∧
        inside D t.1 ∧ inside D t.2.1 ∧ inside D t.2.2 := by
    obtain ⟨hX,hYZ⟩ := mem_product.mp h
    obtain ⟨hY,hZ⟩ := mem_product.mp hYZ
    obtain ⟨sx,ex⟩ := rep_spec hSD hX
    obtain ⟨sy,ey⟩ := rep_spec hSD hY
    obtain ⟨sz,ez⟩ := rep_spec hSD hZ
    exact ⟨mem_filter.mpr ⟨mem_univ _, by rw [ex,ey,ez,sub_self]⟩,
      Prod.ext ex ey,sx,sy,sz⟩
  refine le_trans (b := ∑ t ∈ T, wt₁ M c D t) ?_
    (sum_le_sum_of_subset_of_nonneg
      (fun t h => mem_filter.mpr ⟨(ht t h).1, (ht t h).2.1⟩)
      (fun t _ _ => wt₁_nn _ _ _ t))
  have he (t : Triple p n r) (h : t ∈ T) :
      wt₁ M c D t = (p : ℝ) ^ rk
        (matSum M c t.1 + matSum M c t.2.1 - matSum M c t.2.2) :=
    ite_eq_left (ht t h).2.2
  rw [sum_congr rfl he]
  simp only [T, sum_product, le_refl]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
private lemma sum₂ (M : V p n → Mat p n) (c : Fin r → ZMod p)
    (W S D : Finset (V p n)) (hSD : S ⊆ D) :
    (∑ h ∈ S, ∑ k ∈ S, ∑ w ∈ W, ∑ X ∈ reps S c w,
      ∑ Y ∈ reps S c (w + (h - k)),
        (p : ℝ) ^ rk (M h - M k + matSum M c X - matSum M c Y)) ≤ E₂ M D c := by
  let key (t : Mixed p n r) := (t.1, t.2.1, vec c t.2.2.1)
  let g (u : V p n × V p n × V p n) :=
    ∑ X ∈ reps S c u.2.2, ∑ Y ∈ reps S c (u.2.2 + (u.1 - u.2.1)),
      (p : ℝ) ^ rk (M u.1 - M u.2.1 + matSum M c X - matSum M c Y)
  refine le_trans (b := ∑ u ∈ S ×ˢ (S ×ˢ W), g u) (by simp only [g, sum_product, le_refl]) ?_
  refine fibers (rel₂ c) (S ×ˢ (S ×ˢ W)) key (wt₂ M c D) g (wt₂_nn _ _ _) ?_
  rintro ⟨h,k,w⟩ hu
  obtain ⟨hh,hkw⟩ := mem_product.mp hu
  have hk := (mem_product.mp hkw).1
  let T := ({h} : Finset _) ×ˢ (({k} : Finset _) ×ˢ
    (reps S c w ×ˢ reps S c (w + (h-k))))
  have ht (t : Mixed p n r) (ht : t ∈ T) :
      t ∈ rel₂ c ∧ key t = (h,k,w) ∧ t.1 ∈ D ∧ t.2.1 ∈ D ∧
        inside D t.2.2.1 ∧ inside D t.2.2.2 := by
    simp only [T, mem_product, mem_singleton] at ht
    obtain ⟨eh,ek,hX,hY⟩ := ht
    obtain ⟨sx,ex⟩ := rep_spec hSD hX
    obtain ⟨sy,ey⟩ := rep_spec hSD hY
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext eh (Prod.ext ek ex),
      eh.symm ▸ hSD hh, ek.symm ▸ hSD hk, sx, sy⟩
    rw [eh,ek,ex,ey,add_comm,sub_self]
  refine le_trans (b := ∑ t ∈ T, wt₂ M c D t) ?_
    (sum_le_sum_of_subset_of_nonneg
      (fun t h => mem_filter.mpr ⟨(ht t h).1, (ht t h).2.1⟩)
      (fun t _ _ => wt₂_nn _ _ _ t))
  have he (t : Mixed p n r) (h : t ∈ T) :
      wt₂ M c D t = (p : ℝ) ^ rk
        (M t.1 - M t.2.1 + matSum M c t.2.2.1 - matSum M c t.2.2.2) :=
    ite_eq_left (ht t h).2.2
  rw [sum_congr rfl he]
  simp only [g, T, sum_product, sum_singleton, le_refl]

/- One application of Jensen, with a uniform lower bound on the number of
   choices at this stage and a factor for all the remaining choices. -/
private lemma step {α : Type} {s : Finset α} {x u b : ℝ} {F G : α → ℝ}
    (hx : 0 < x) (hu : 0 < u) (hs : u ≤ s.card) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, x ^ F i * b ≤ G i) :
    x ^ avg s F * (u * b) ≤ ∑ i ∈ s, G i := by
  have hcard := hu.trans_le hs
  have hj : x ^ avg s F ≤ (∑ i ∈ s, x ^ F i) / s.card := by
    simpa only [avg, centerMass, sum_const, nsmul_eq_mul, mul_one, smul_eq_mul,
      one_mul, inv_mul_eq_div, Function.comp_apply] using
      (convexOn_rpow_left hx).map_centerMass_le (t := s) (p := F) (w := fun _ => 1)
        (fun _ _ => zero_le_one) (by simpa using hcard) (fun _ _ => Set.mem_univ _)
  rw [← mul_assoc]
  refine le_trans (b := (∑ i ∈ s, x ^ F i) * b) ?_ (by rw [sum_mul]; exact sum_le_sum h)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ((le_div_iff₀ hcard).mp hj)) hb

private lemma rank_le {x N ρ L D C E z R : ℝ} (hx : 1 < x)
    (hN : 0 < N) (hL : 0 < L) (hρ : 0 < ρ)
    (hcost : C ≤ x ^ R * ρ ^ 5) (hE : N * E ≤ C * L)
    (hD : N * D = ρ ^ 5 * L) (h : x ^ z * D ≤ E) : z ≤ R := by
  apply (Real.strictMono_rpow_of_base_gt_one hx).le_iff_le.mp
  apply le_of_mul_le_mul_right _ (show 0 < ρ ^ 5 * L by positivity)
  calc
    _ = N * (x ^ z * D) := by rw [← hD]; ring
    _ ≤ N * E := mul_le_mul_of_nonneg_left h hN.le
    _ ≤ C * L := hE
    _ ≤ x ^ R * ρ ^ 5 * L := mul_le_mul_of_nonneg_right hcost hL.le
    _ = _ := mul_assoc _ _ _

/- Mean additive defect. -/
set_option maxHeartbeats 800000 in
private lemma triple_bound (M : V p n → Mat p n) (c : Fin r → ZMod p)
    (U : Submodule (ZMod p) (V p n)) (W S D : Finset (V p n))
    {N B ρ : ℝ} (hp : 1 < (p : ℝ)) (hN : 0 < N) (hB : 0 < B) (hρ : 0 < ρ)
    (hcost : loss p r a ≤ (p : ℝ) ^ (1000 * a^2) * ρ^5)
    (hE : N * E₁ M D c ≤ loss p r a * B ^ 3)
    (hSD : S ⊆ D) (hWU : ∀ v ∈ W, v ∈ U) (hW : ρ * N ≤ W.card)
    (hR : ∀ v ∈ U, ρ * B / N ≤ (reps S c v).card) :
    avg W (fun v => avg W (fun w =>
      avg (reps S c v) (fun i => avg (reps S c w) (fun j =>
        avg (reps S c (v + w)) (fun k =>
          rk (matSum M c i + matSum M c j - matSum M c k)))))) ≤ 1000 * a^2 := by
  let u := ρ * N
  let b := ρ * B / N
  have hu : 0 < u := by unfold u; positivity
  have hb : 0 < b := by unfold b; positivity
  have hx : 0 < (p : ℝ) := zero_lt_one.trans hp
  refine rank_le (D := u * (u * (b * (b * (b * 1))))) hp hN (by positivity)
    hρ hcost hE (by unfold u b; field_simp) ?_
  refine le_trans ?_ (sum₁ M c W S D hSD)
  refine step hx hu hW (by positivity) fun v hv =>
    step hx hu hW (by positivity) fun w hw =>
    step hx hb (hR _ (hWU v hv)) (by positivity) fun i _ =>
    step hx hb (hR _ (hWU w hw)) (by positivity) fun j _ =>
    step hx hb (hR _ (U.add_mem (hWU v hv) (hWU w hw))) (by positivity) fun k _ => ?_
  rw [mul_one]

/- Mean comparison with two original rows. -/
set_option maxHeartbeats 800000 in
private lemma mixed_bound (M : V p n → Mat p n) (c : Fin r → ZMod p)
    (U : Submodule (ZMod p) (V p n)) (W S D : Finset (V p n))
    {N B ρ : ℝ} (hp : 1 < (p : ℝ)) (hN : 0 < N) (hB : 0 < B) (hρ : 0 < ρ)
    (hcost : loss p r a ≤ (p : ℝ) ^ (1000 * a^2) * ρ^5)
    (hE : N * E₂ M D c ≤ loss p r a * (N ^ 2 * B ^ 2))
    (hSD : S ⊆ D) (hWU : ∀ v ∈ W, v ∈ U) (hW : ρ * N ≤ W.card)
    (hS : ρ * N ≤ S.card) (hdiff : ∀ h ∈ S, ∀ k ∈ S, h - k ∈ U)
    (hR : ∀ v ∈ U, ρ * B / N ≤ (reps S c v).card) :
    avg S (fun h => avg S (fun k => avg W (fun w =>
      avg (reps S c w) (fun i => avg (reps S c (w + (h-k))) (fun j =>
        rk (M h - M k + matSum M c i - matSum M c j)))))) ≤ 1000 * a^2 := by
  let u := ρ * N
  let b := ρ * B / N
  have hu : 0 < u := by unfold u; positivity
  have hb : 0 < b := by unfold b; positivity
  have hx : 0 < (p : ℝ) := zero_lt_one.trans hp
  refine rank_le (D := u * (u * (u * (b * (b * 1))))) hp hN (by positivity)
    hρ hcost hE (by unfold u b; field_simp) ?_
  refine le_trans ?_ (sum₂ M c W S D hSD)
  refine step hx hu hS (by positivity) fun h hh =>
    step hx hu hS (by positivity) fun k hk =>
    step hx hu hW (by positivity) fun w hw =>
    step hx hb (hR _ (hWU w hw)) (by positivity) fun i _ =>
    step hx hb (hR _ (U.add_mem (hWU w hw) (hdiff h hh k hk))) (by positivity) fun j _ => ?_
  rw [mul_one]

/- For each of the five choices we allow a density loss of p^(-50a²).
   The representation count only needs the size of S and the bound M ≤ N. -/
private def density (p : ℕ) (a : ℝ) := (p : ℝ) ^ (-(50 * a ^ 2))

omit [Fact p.Prime] in
private lemma density_bounds (hp : (5 : ℝ) ≤ p) (ha : 1 ≤ a) (hr : (r : ℝ) ≤ 6*a) :
    density p a ≤ (p : ℝ)^(-(3*a)) ∧
    2 * density p a ≤ ((p : ℝ)^(-(3*a)))^(2*r) ∧
    loss p r a ≤ (p : ℝ)^(1000*a^2) * density p a ^ 5 := by
  have hp1 : 1 ≤ (p : ℝ) := by linarith
  have hp0 : 0 < (p : ℝ) := by linarith
  have ha2 : a ≤ a^2 := by nlinarith
  have har := mul_le_mul_of_nonneg_left hr (show 0 ≤ a by linarith)
  unfold density loss
  refine ⟨Real.rpow_le_rpow_of_exponent_le hp1 (by linarith), ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ≤ (p : ℝ)^(1 : ℝ) by rw [Real.rpow_one]; linarith)
      (by positivity)) ?_
    rw [← Real.rpow_add hp0, ← Real.rpow_mul_natCast hp0.le]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    push_cast
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right
      (show (4 : ℝ) ≤ (p : ℝ)^(1 : ℝ) by rw [Real.rpow_one]; linarith)
      (by positivity)) ?_
    rw [← Real.rpow_add hp0, ← Real.rpow_mul_natCast hp0.le, ← Real.rpow_add hp0]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    push_cast
    linarith

private lemma count_lower {N M L R t b : ℝ} (hr : 0 < r)
    (hM : 0 < M) (hMN : M ≤ N) (hb : 0 ≤ b)
    (hL : b * N ≤ L) (ht : 2 * t ≤ b ^ (2*r))
    (hR : (L / M) ^ (2*r) * M ^ (2*r-1) / 2 ≤ R) :
    t * volume N r / N ≤ R := by
  have hN := hM.trans_le hMN
  have hpow : M ^ (2*r) = M * M ^ (2*r-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hR' : L ^ (2*r) ≤ 2 * R * M := by
    rw [div_pow, hpow] at hR
    field_simp at hR
    linarith only [hR]
  have hL0 : 0 ≤ L := (mul_nonneg hb hN.le).trans hL
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  rw [div_le_iff₀ hN]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  calc
    _ = 2 * t * N^(2*r) := by unfold volume; ring
    _ ≤ b^(2*r) * N^(2*r) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = (b * N)^(2*r) := (mul_pow _ _ _).symm
    _ ≤ L^(2*r) := pow_le_pow_left₀ (by positivity) hL _
    _ ≤ 2 * R * M := hR'
    _ ≤ 2 * R * N := mul_le_mul_of_nonneg_left hMN (by positivity)
    _ = _ := mul_assoc _ _ _

private lemma subspace_lower (U : Submodule (ZMod p) (V p n))
    (hdim : ((n - Module.finrank (ZMod p) U : ℕ) : ℝ) ≤ 2*a) :
    (p : ℝ)^(-(2*a)) * (p : ℝ)^n ≤ PrunedCoset.size U := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : (n : ℝ) ≤ ((n - Module.finrank (ZMod p) U : ℕ) : ℝ) +
      (Module.finrank (ZMod p) U : ℝ) := by
    exact_mod_cast (show n ≤ n - Module.finrank (ZMod p) U +
      Module.finrank (ZMod p) U by omega)
  rw [PrunedCoset.sz_eq, ← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans_le hp),
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)

private lemma avg_map {α β : Type} (s : Finset α) (e : α ≃ β) (g : β → ℝ) :
    avg (s.map e.toEmbedding) g = avg s (fun i => g (e i)) := by
  simp [avg]

/- Reindex the whole tuple space, so the matrix attached to an index is
   independent of the vector whose representation is being sampled. -/
set_option maxHeartbeats 800000 in
private lemma reindex {α : Type} [Fintype α]
    (H : Finset (V p n)) (M : V p n → Mat p n)
    (U : Submodule (ZMod p) (V p n)) (S : Finset (V p n))
    (R : V p n → Finset α) (A : α → Mat p n)
    (hsub : S ⊆ H) (hdiff : ∀ h ∈ S, ∀ k ∈ S, h - k ∈ U)
    (hmass : (p : ℝ)^(-(3*a)) * (p : ℝ)^n ≤ S.card)
    (hfull : ∀ v ∈ U, (R v).Nonempty)
    (ht : avg (univ.filter (· ∈ U)) (fun v => avg (univ.filter (· ∈ U)) (fun w =>
      avg (R v) (fun i => avg (R w) (fun j => avg (R (v+w)) (fun k =>
        rk (A i + A j - A k)))))) ≤ 1000*a^2)
    (hm : avg S (fun h => avg S (fun k => avg (univ.filter (· ∈ U)) (fun w =>
      avg (R w) (fun i => avg (R (w+(h-k))) (fun j =>
        rk (M h - M k + A i - A j)))))) ≤ 1000*a^2) :
    Nonempty (Sample H M a) := by
  let e := Fintype.equivFin α
  refine ⟨{
    U := U
    S := S
    sub := hsub
    diff := hdiff
    mass := hmass
    I := Fintype.card α
    reps := fun v => (R v).map e.toEmbedding
    full := fun v hv => (hfull v hv).map
    A := fun i => A (e.symm i)
    triple := ?_
    mixed := ?_
  }⟩
  · simpa only [avg_map, Equiv.symm_apply_apply] using ht
  · simpa only [avg_map, Equiv.symm_apply_apply] using hm

set_option maxHeartbeats 1200000 in
theorem prune : Prune := by
  intro p _ hp n f d a P ha
  let r := ⌈2*a⌉₊ + 3
  let N := (p : ℝ)^n
  let B := volume N r
  let ρ := density p a
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : 1 < (p : ℝ) := by linarith
  have hp0 : 0 < (p : ℝ) := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hN : 0 < N := pow_pos hp0 _
  have hB : 0 < B := volume_pos hN r
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hp0 _
  have hr : 0 < r := by unfold r; omega
  have hr' : (r : ℝ) ≤ 6*a := by
    unfold r
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*a by positivity)]
  obtain ⟨hsmall,hcount,hcost⟩ := density_bounds hp5 ha hr'
  obtain ⟨m₀,hd,good⟩ := select P hr
  let D := P.D m₀
  obtain ⟨U,x,c,hdim,hc,hden,hmany⟩ :=
    Conjectures.BenGreen.U4Pruning p hp n D a ha0 hd
  let S := D.filter fun y => y - x ∈ U
  let W := univ.filter (· ∈ U)
  let L := PrunedCoset.size U
  have hL : 0 < L := PrunedCoset.sz_pos U
  have hLN : L ≤ N := PrunedCoset.sz_le U
  have hSD : S ⊆ D := filter_subset _ _
  have hWU : ∀ v ∈ W, v ∈ U := fun _ hv => (mem_filter.mp hv).2
  have hdiff : ∀ h ∈ S, ∀ k ∈ S, h - k ∈ U := by
    intro h hh k hk
    simpa only [sub_sub_sub_cancel_right] using
      U.sub_mem (mem_filter.mp hh).2 (mem_filter.mp hk).2
  have hmass : (p : ℝ)^(-(3*a)) * N ≤ S.card := by
    calc
      _ = (p : ℝ)^(-a) * ((p : ℝ)^(-(2*a)) * N) := by
        rw [← mul_assoc, ← Real.rpow_add hp0, show -a + -(2*a) = -(3*a) by ring]
      _ ≤ (p : ℝ)^(-a) * L :=
        mul_le_mul_of_nonneg_left (subspace_lower U hdim) (by positivity)
      _ ≤ S.card := (le_div_iff₀ hL).mp hden
  have hS : ρ * N ≤ S.card := (mul_le_mul_of_nonneg_right hsmall hN.le).trans hmass
  have hW : ρ * N ≤ W.card := by
    have hw : (W.card : ℝ) = L := by
      unfold W L PrunedCoset.size
      rw [← Fintype.card_subtype]
    exact hS.trans ((PrunedCoset.slice_le D U x).trans_eq hw.symm)
  have hR : ∀ v ∈ U, ρ * B / N ≤ (reps S c v).card := by
    intro v hv
    exact count_lower hr hL hLN (by positivity) hmass hcount (hmany v hv)
  have hfull : ∀ v ∈ U, (reps S c v).Nonempty := by
    intro v hv
    exact card_pos.mp (Nat.cast_pos.mp
      (lt_of_lt_of_le (by positivity : 0 < ρ * B / N) (hR v hv)))
  obtain ⟨hE₁,hE₂⟩ := good c hc
  exact reindex P.H P.M U S (reps S c) (matSum P.M c)
    (hSD.trans (P.valid m₀)) hdiff hmass hfull
    (triple_bound P.M c U W S D hp1 hN hB hρ hcost hE₁ hSD hWU hW hR)
    (mixed_bound P.M c U W S D hp1 hN hB hρ hcost hE₂ hSD hWU hW hS hdiff hR)

end

end Conjectures.BenGreen.U4Cubic.MiddlePruning
