import Mathlib
import Conjectures.BenGreen.U4Indexed.Defs

namespace Conjectures.BenGreen.U4Indexed

open scoped Classical Pointwise
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

noncomputable section

variable {p n : ℕ} [Fact p.Prime] {f : V p n → ℂ} {d a : ℝ}

private lemma dim_pos (p n : ℕ) [Fact p.Prime] : 0 < (p : ℝ) ^ n :=
  pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

private lemma dim_card (p n : ℕ) [Fact p.Prime] :
    ((univ : Finset (V p n)).card : ℝ) = (p : ℝ) ^ n := by
  simp [V, VSpace, ZMod.card]

-- Sum the squared peaks over a rectangle with just the occupied first coordinates.
private lemma projection_mass (hp : 5 ≤ p) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hd : 0 < d) (P : Packet f d a) {h : V p n} (hh : h ∈ P.H) :
    d ^ 154 * (p : ℝ) ^ n ≤ ((P.T h).image Prod.fst).card := by
  let X := (P.T h).image Prod.fst
  let w := wigner (centeredDeriv f h)
  have sub : P.T h ⊆ X ×ˢ univ := fun z hz =>
    mem_product.mpr ⟨mem_image_of_mem Prod.fst hz, mem_univ _⟩
  calc
    _ = d ^ 134 * (p : ℝ) ^ n * (d ^ 10) ^ 2 := by
      rw [← pow_mul, mul_right_comm, ← pow_add]
    _ ≤ ((P.T h).card : ℝ) * (d ^ 10) ^ 2 :=
      mul_le_mul_of_nonneg_right (P.size h hh).1 (sq_nonneg _)
    _ ≤ ∑ z ∈ P.T h, ‖w z.1 z.2‖ ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun z hz => pow_le_pow_left₀ (by positivity) (P.peak h hh z hz).2 _
    _ ≤ ∑ z ∈ X ×ˢ (univ : Finset (V p n)), ‖w z.1 z.2‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ _m ∈ X, (1 : ℝ) := by
      rw [sum_product]
      exact sum_le_sum fun m _ => wigner_parseval_le_one hp (centeredDeriv_norm_le hf h) m
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

private lemma row_mass (P : Packet f d a) :
    2 * (p : ℝ) ^ (-a) * (p : ℝ) ^ n ≤ P.H.card := by
  apply le_of_mul_le_mul_right _ (dim_pos p n)
  rw [mul_assoc, ← sq]
  refine P.edges.trans ((sum_le_sum fun m _ =>
    (Nat.cast_le (α := ℝ)).mpr (card_le_card (P.valid m))).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, dim_card, mul_comm]

-- Count the possible added translates separately for every uncovered point.
private def missing (X I : Finset (V p n)) := univ \ (X + I)

private lemma complement_card (S : Finset (V p n)) :
    ((univ \ S).card : ℝ) + S.card = (p : ℝ) ^ n := by
  rw [← Nat.cast_add, card_sdiff_add_card_eq_card (subset_univ _), dim_card]

private lemma cover_step (X I : Finset (V p n)) :
    (∑ s : V p n, ((missing X (insert s I)).card : ℝ)) ≤
      ((missing X I).card : ℝ) * ((p : ℝ) ^ n - X.card) := by
  have eq (s : V p n) :
      missing X (insert s I) = (missing X I).filter (fun v => v - s ∉ X) := by
    ext v
    simp only [missing, mem_sdiff, mem_univ, true_and, mem_filter]
    constructor
    · intro hv
      refine ⟨fun hm => hv (Finset.add_subset_add_left (subset_insert s I) hm), fun hx => ?_⟩
      exact hv (mem_add.mpr ⟨v - s, hx, s, mem_insert_self _ _, sub_add_cancel _ _⟩)
    · rintro ⟨hv, hx⟩ hm
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hm
      rcases mem_insert.mp hz with rfl | hz
      · exact hx (by simpa using hy)
      · exact hv (add_mem_add hy hz)
  simp_rw [eq, natCast_card_filter]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun v _ => ?_
  rw [sum_boole]
  let S := X.image (fun y => v - y)
  have sub : (univ.filter fun s => v - s ∉ X) ⊆ univ \ S := by
    intro s hs
    refine mem_sdiff.mpr ⟨mem_univ _, fun hS => (mem_filter.mp hs).2 ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hS
    simpa using hy
  have hc : S.card = X.card :=
    card_image_of_injective X (f := fun y => v - y) (by intro x y he; simpa using he)
  refine (Nat.cast_le.mpr (card_le_card sub)).trans_eq ?_
  rw [← hc, eq_sub_iff_add_eq]
  exact complement_card S

private def uncovered (H : Finset (V p n)) (X : V p n → Finset (V p n))
    (I : Finset (V p n)) : ℝ :=
  ∑ h ∈ H, ((missing (X h) I).card : ℝ)

private lemma cover_average (H : Finset (V p n)) (X : V p n → Finset (V p n))
    {α : ℝ} (hx : ∀ h ∈ H, α * (p : ℝ) ^ n ≤ (X h).card)
    (I : Finset (V p n)) :
    (∑ s, uncovered H X (insert s I)) ≤
      uncovered H X I * ((p : ℝ) ^ n - α * (p : ℝ) ^ n) := by
  unfold uncovered
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun h hh => (cover_step (X h) I).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hx h hh) _) (Nat.cast_nonneg _)

-- Minimize uncovered mass plus a fixed charge for each translate. A single
-- insertion can save at most the charge, even when the translate is repeated.
private lemma choose_translates (H : Finset (V p n)) (X : V p n → Finset (V p n))
    (hH : 0 < (H.card : ℝ)) {α : ℝ} (ha : 0 < α)
    (hx : ∀ h ∈ H, α * (p : ℝ) ^ n ≤ (X h).card) :
    ∃ I : Finset (V p n), 0 ∈ I ∧
      (I.card : ℝ) ≤ 1 + 8 / α ∧ uncovered H X I ≤ H.card * (p : ℝ) ^ n / 8 := by
  let N := (p : ℝ) ^ n
  have hN : 0 < N := dim_pos p n
  let c := α * (H.card * N / 8)
  have hc : 0 < c := by unfold c; positivity
  let score := fun I => uncovered H X I + c * I.card
  let S := univ.filter fun I : Finset (V p n) => 0 ∈ I
  have hs : {0} ∈ S := mem_filter.mpr ⟨mem_univ _, mem_singleton_self _⟩
  obtain ⟨I, hI, hmin⟩ := exists_min_image S score ⟨_, hs⟩
  refine ⟨I, (mem_filter.mp hI).2, ?_, ?_⟩
  · have hi : 0 ≤ uncovered H X I := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h0 : uncovered H X {0} ≤ H.card * N := by
      refine (sum_le_sum (s := H) (f := fun h => ((missing (X h) {0}).card : ℝ))
        (g := fun _ => N) fun h _ => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
      exact (Nat.cast_le.mpr (card_le_card (subset_univ _))).trans_eq (dim_card p n)
    have hm := hmin _ hs
    simp only [score, card_singleton, Nat.cast_one, mul_one] at hm
    apply le_of_mul_le_mul_left _ hc
    calc
      _ ≤ H.card * N + c := by linarith only [hm, hi, h0]
      _ = c * (1 + 8 / α) := by unfold c; field_simp; ring
  · have step (s : V p n) : uncovered H X I - c ≤ uncovered H X (insert s I) := by
      have hm := hmin (insert s I) (mem_filter.mpr ⟨mem_univ _,
        mem_insert_of_mem (mem_filter.mp hI).2⟩)
      have hi : ((insert s I).card : ℝ) ≤ I.card + 1 := by exact_mod_cast card_insert_le s I
      unfold score at hm
      linarith only [hm, mul_le_mul_of_nonneg_left hi hc.le]
    have hav := (sum_le_sum (s := univ) fun s _ => step s).trans (cover_average H X hx I)
    rw [sum_const, nsmul_eq_mul, dim_card] at hav
    apply le_of_mul_le_mul_left _ (mul_pos ha hN)
    unfold c N at *
    linarith only [hav]

private lemma translates_size (hd : 0 < d) (hd' : d ≤ 1 / 2) :
    1 + 8 / d ^ 154 ≤ d⁻¹ ^ 160 := by
  have ht : 1 ≤ d⁻¹ ^ 154 :=
    one_le_pow₀ ((one_le_inv₀ hd).mpr (by linarith))
  have hs : (9 : ℝ) ≤ d⁻¹ ^ 6 := by
    refine le_trans (b := (2 : ℝ) ^ 6) (by norm_num) (pow_le_pow_left₀ (by norm_num) ?_ _)
    rw [le_inv_comm₀ (by norm_num) hd]
    linarith
  rw [div_eq_mul_inv, ← inv_pow, show 160 = 6 + 154 from rfl, pow_add]
  linarith only [ht, mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ d⁻¹ ^ 154)]

private lemma common_cover (hp : 5 ≤ p) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (P : Packet f d a) :
    ∃ I U : Finset (V p n), 0 ∈ I ∧ (I.card : ℝ) ≤ d⁻¹ ^ 160 ∧
      U ⊆ P.H ∧ (p : ℝ) ^ (-a) * (p : ℝ) ^ n ≤ U.card ∧
      ∀ h ∈ U, 3 / 4 * (p : ℝ) ^ n ≤ (((P.T h).image Prod.fst + I).card : ℝ) := by
  let X := fun h => (P.T h).image Prod.fst
  have hN := dim_pos p n
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hH : 0 < (P.H.card : ℝ) := lt_of_lt_of_le (by positivity) (row_mass P)
  obtain ⟨I, hi, hc, hu⟩ := choose_translates (α := d ^ 154) P.H X hH
    (by positivity) (fun _ hh => projection_mass hp hf hd P hh)
  let U := P.H.filter fun h => 3 / 4 * (p : ℝ) ^ n ≤ ((X h + I).card : ℝ)
  have sub : U ⊆ P.H := filter_subset _ _
  refine ⟨I, U, hi, hc.trans (translates_size hd hd'), sub, ?_,
    fun _ hh => (mem_filter.mp hh).2⟩
  have hb : ((P.H \ U).card : ℝ) * ((p : ℝ) ^ n / 4) ≤ uncovered P.H X I := by
    rw [← nsmul_eq_mul, ← sum_const]
    unfold uncovered
    refine le_trans (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _))
    intro h hh
    obtain ⟨hh, hn⟩ := mem_sdiff.mp hh
    have lt : ((X h + I).card : ℝ) < 3 / 4 * (p : ℝ) ^ n :=
      lt_of_not_ge (fun he => hn (mem_filter.mpr ⟨hh, he⟩))
    unfold missing
    linarith only [lt, complement_card (X h + I)]
  have ht : ((P.H \ U).card : ℝ) + U.card = P.H.card := by
    rw [← Nat.cast_add, card_sdiff_add_card_eq_card sub]
  have hhalf : ((P.H \ U).card : ℝ) ≤ P.H.card / 2 := by
    apply le_of_mul_le_mul_right _ hN
    linarith only [hb, hu]
  linarith only [hhalf, ht, row_mass P]

private def shifted (T : Finset (Pair p n)) (I : Finset (V p n)) :=
  T + I.image (fun s => (s, (0 : V p n)))

private lemma shifted_projection (T : Finset (Pair p n)) (I : Finset (V p n)) :
    (shifted T I).image Prod.fst = T.image Prod.fst + I := by
  let π := AddMonoidHom.fst (V p n) (V p n)
  change (shifted T I).image π = T.image π + I
  unfold shifted
  rw [Finset.image_add π, image_image]
  change T.image π + I.image id = _
  rw [image_id]

private lemma shifted_bounds (hd : 0 < d) (P : Packet f d a)
    {h : V p n} (hh : h ∈ P.H) {I : Finset (V p n)}
    (hI : (I.card : ℝ) ≤ d⁻¹ ^ 160)
    (hx : 3 / 4 * (p : ℝ) ^ n ≤ (((P.T h).image Prod.fst + I).card : ℝ)) :
    let E := shifted (P.T h) I
    3 / 4 * (p : ℝ) ^ n ≤ ((E.image Prod.fst).card : ℝ) ∧
    (p : ℝ) ^ n / 2 ≤ (E.card : ℝ) ∧
    (E.card : ℝ) ≤ d⁻¹ ^ 160 * (p : ℝ) ^ n ∧
    ((E + E).card : ℝ) ≤ d⁻¹ ^ 2620 * (p : ℝ) ^ n := by
  intro E
  have hπ : 3 / 4 * (p : ℝ) ^ n ≤ ((E.image Prod.fst).card : ℝ) := by
    rw [show E = shifted (P.T h) I from rfl, shifted_projection]
    exact hx
  let J := I.image (fun s => (s, (0 : V p n)))
  have hJ : (J.card : ℝ) ≤ d⁻¹ ^ 160 := (Nat.cast_le.mpr card_image_le).trans hI
  have hadd (A B : Finset (Pair p n)) :
      ((A + B).card : ℝ) ≤ (A.card : ℝ) * B.card := by
    exact_mod_cast (Finset.card_add_le (s := A) (t := B))
  refine ⟨hπ, ?_, ?_, ?_⟩
  · refine le_trans ?_ (hπ.trans (Nat.cast_le.mpr card_image_le))
    linarith only [dim_pos p n]
  · rw [mul_comm]
    exact (hadd (P.T h) J).trans
      (mul_le_mul (P.size h hh).2 hJ (Nat.cast_nonneg _) (by positivity))
  · have hs := P.small h hh
    rw [← inv_pow] at hs
    change (((P.T h + J) + (P.T h + J)).card : ℝ) ≤ _
    rw [add_add_add_comm]
    refine (hadd _ _).trans ((mul_le_mul hs ((hadd J J).trans
      (mul_le_mul hJ hJ (Nat.cast_nonneg _) (by positivity)))
      (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
    rw [mul_right_comm, ← pow_add, ← pow_add]

private lemma joint_witnesses (Y : Finset (V p n))
    (hy : 3 / 4 * (p : ℝ) ^ n ≤ (Y.card : ℝ)) (x : V p n) :
    (p : ℝ) ^ n ≤ 2 * ((Y ∩ Y.image (fun v => v - x)).card : ℝ) := by
  let Z := Y.image (fun v => v - x)
  have hz : Z.card = Y.card :=
    card_image_of_injective Y (f := fun v => v - x) (by intro u v h; simpa using h)
  have he : ((Y ∩ Z).card : ℝ) + (Y ∪ Z).card = (Y.card : ℝ) + Z.card := by
    exact_mod_cast card_inter_add_card_union Y Z
  have hu : ((Y ∪ Z).card : ℝ) ≤ (p : ℝ) ^ n :=
    (Nat.cast_le.mpr (card_le_card (subset_univ _))).trans_eq (dim_card p n)
  rw [hz] at he
  change _ ≤ 2 * ((Y ∩ Z).card : ℝ)
  linarith only [hy, he, hu]

-- All sections have their additive defects in the same vertical fiber.
private def vertical (E : Finset (Pair p n)) :=
  univ.filter fun ξ : V p n => ((0 : V p n), ξ) ∈ (3 : ℕ) • E - (3 : ℕ) • E

private lemma defect_subset (E : Finset (Pair p n)) (F : V p n → V p n)
    (hf : ∀ x, (x, F x) ∈ E - E) :
    univ.image (defect F) ⊆ vertical E := by
  intro ξ hξ
  obtain ⟨⟨x, y⟩, _, rfl⟩ := mem_image.mp hξ
  obtain ⟨a, ha, b, hb, hx⟩ := mem_sub.mp (hf x)
  obtain ⟨c, hc, d, hd, hy⟩ := mem_sub.mp (hf y)
  obtain ⟨e, he, f, hf', hz⟩ := mem_sub.mp (hf (x + y))
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have eq : (0, defect F (x, y)) = (a + c + f) - (b + d + e) := by
    calc
      _ = (x, F x) + (y, F y) - (x + y, F (x + y)) := by
        rw [Prod.mk_add_mk, Prod.mk_sub_mk, sub_self]
        rfl
      _ = _ := by rw [← hx, ← hy, ← hz]; abel
  rw [eq, show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
  exact sub_mem_sub (add_mem_add (add_mem_add ha hc) hf')
    (add_mem_add (add_mem_add hb hd) he)

-- Choose one point per first coordinate so that the translated fibers are disjoint.
private lemma vertical_card_mul (E : Finset (Pair p n)) :
    (vertical E).card * (E.image Prod.fst).card ≤
      ((4 : ℕ) • E - (3 : ℕ) • E).card := by
  have hx : ∀ m ∈ E.image Prod.fst, ∃ z ∈ E, z.1 = m := fun _ hm => mem_image.mp hm
  choose! r hr hr₁ using hx
  rw [← card_product]
  refine card_le_card_of_injOn (fun w : Pair p n => (0, w.1) + r w.2) ?_ ?_
  · rintro ⟨ξ, m⟩ hw
    obtain ⟨hξ, hm⟩ := mem_product.mp hw
    obtain ⟨u, hu, v, hv, he⟩ := mem_sub.mp (mem_filter.mp hξ).2
    change (0, ξ) + r m ∈ _
    rw [← he, sub_add_eq_add_sub, show (4 : ℕ) = 3 + 1 from rfl, succ_nsmul]
    exact sub_mem_sub (add_mem_add hu (hr m hm)) hv
  · rintro ⟨ξ, m⟩ hw ⟨η, l⟩ hz he
    change (0, ξ) + r m = (0, η) + r l at he
    have eq := congrArg Prod.fst he
    simp only [Prod.fst_add, zero_add, hr₁ m (mem_product.mp hw).2,
      hr₁ l (mem_product.mp hz).2] at eq
    subst l
    exact Prod.ext (congrArg Prod.snd (add_right_cancel he)) rfl

private lemma fiber_estimate {D N e y s v : ℝ}
    (hD : 2 ≤ D) (hN : 0 < N) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hy : 3 / 4 * N ≤ y) (he : N / 2 ≤ e) (he' : e ≤ D ^ 160 * N)
    (hs' : s ≤ D ^ 2620 * N) (hi : v * y ≤ (s / e) ^ 7 * e) :
    v ≤ D ^ 20000 := by
  have hD' : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have he0 : 0 < e := by linarith
  have hr : s / e ≤ D ^ 2621 := by
    rw [div_le_iff₀ he0, show 2621 = 2620 + 1 from rfl, pow_succ, mul_assoc]
    refine hs'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_trans (by linarith : N ≤ 2 * e) (mul_le_mul_of_nonneg_right hD he0.le)
  have hk : D ^ 18507 * 2 ≤ D ^ 20000 := by
    refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ hD' (by decide)
  apply le_of_mul_le_mul_right _ (half_pos hN)
  calc
    _ ≤ v * y := mul_le_mul_of_nonneg_left (by linarith) hv
    _ ≤ (s / e) ^ 7 * e := hi
    _ ≤ (D ^ 2621) ^ 7 * (D ^ 160 * N) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hr _) he' he0.le (by positivity)
    _ = D ^ 18507 * N := by rw [← mul_assoc, ← pow_mul, ← pow_add]
    _ = D ^ 18507 * 2 * (N / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)

private lemma vertical_bound (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (E : Finset (Pair p n))
    (hy : 3 / 4 * (p : ℝ) ^ n ≤ ((E.image Prod.fst).card : ℝ))
    (he : (p : ℝ) ^ n / 2 ≤ (E.card : ℝ))
    (he' : (E.card : ℝ) ≤ d⁻¹ ^ 160 * (p : ℝ) ^ n)
    (hs : ((E + E).card : ℝ) ≤ d⁻¹ ^ 2620 * (p : ℝ) ^ n) :
    ((vertical E).card : ℝ) ≤ d⁻¹ ^ 20000 := by
  have hn := dim_pos p n
  have hE : E.Nonempty := card_pos.mp (Nat.cast_pos.mp ((half_pos hn).trans_le he))
  have hr := (NNRat.cast_le (K := ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hE E 4 3)
  push_cast at hr
  have hD : 2 ≤ d⁻¹ := (le_inv_comm₀ (by norm_num) hd).mpr (by linarith)
  refine fiber_estimate hD hn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hy he he' hs ?_
  exact le_trans (by exact_mod_cast vertical_card_mul E) hr

-- Convert the two scales separately. The short defect bound uses the exact
-- logarithmic base change, whereas the offset bound uses half the packet cost.
private lemma scale_bounds (hp : 5 ≤ p) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ((δ / 2)⁻¹) ^ 20000 = (p : ℝ) ^ bits p δ ∧
    ((δ / 2)⁻¹) ^ 2620 ≤ (p : ℝ) ^ (cost Q₀ δ / 2) ∧
    ((δ / 2)⁻¹) ^ 160 ≤ (p : ℝ) ^ cost Q₀ δ := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hl : 1 ≤ Real.log p := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (show (2 : ℝ) ^ 2 ≤ p by exact_mod_cast (show 2 ^ 2 ≤ p by omega))
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have he : Real.log ((δ / 2)⁻¹) = ell δ := by
    unfold ell
    rw [Real.log_inv, Real.log_div hδ.ne' (by norm_num), one_div, Real.log_inv]
    ring
  have he0 : 0 ≤ ell δ := by
    rw [← he]
    exact Real.log_nonneg ((one_le_inv₀ (by positivity)).mpr (by linarith))
  have hc : 0 ≤ cost Q₀ δ := by unfold cost Q₀; positivity
  refine ⟨?_, ?_, ?_⟩
  · apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, he, Real.log_rpow hp0, bits, div_mul_cancel₀ _ (by linarith)]
    push_cast
    rfl
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow, he, Real.log_rpow hp0]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hl)
    unfold cost Q₀
    push_cast
    linarith only [he0]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow, he, Real.log_rpow hp0]
    refine le_trans ?_ (le_mul_of_one_le_right hc hl)
    unfold cost Q₀
    push_cast
    linarith only [he0]

private lemma offset_bound (P : Packet f d a) {h : V p n} (hh : h ∈ P.H)
    {I : Finset (V p n)} (hi : 0 ∈ I)
    (hs : let E := shifted (P.T h) I
          ((E + E).card : ℝ) ≤ d⁻¹ ^ 2620 * (p : ℝ) ^ n)
    (hk : d⁻¹ ^ 2620 ≤ (p : ℝ) ^ (a / 2))
    (F : V p n → V p n)
    (hf : ∀ x, (x, F x) ∈ shifted (P.T h) I - shifted (P.T h) I) :
    ((univ.image fun x => F x - P.M h x).card : ℝ) ≤ (p : ℝ) ^ (2 * a) := by
  let E := shifted (P.T h) I
  let D := (P.T h).filter fun z => z.2 = P.M h z.1 + P.b h
  let π : Pair p n →+ V p n :=
    AddMonoidHom.snd _ _ - (P.M h).toAddMonoidHom.comp (AddMonoidHom.fst _ _)
  have hD : D ⊆ E := by
    intro z hz
    refine mem_add.mpr ⟨z, (mem_filter.mp hz).1, (0, 0),
      mem_image_of_mem (fun s => (s, (0 : V p n))) hi, ?_⟩
    exact add_zero z
  have hπ : D.image π ⊆ {P.b h} := by
    intro ξ hξ
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hξ
    apply mem_singleton.mpr
    change z.2 - P.M h z.1 = P.b h
    rw [(mem_filter.mp hz).2, add_sub_cancel_left]
  have hproj : ((E.image π).card : ℝ) * D.card ≤ ((E + E).card : ℝ) := by
    have hr := Conjectures.BenGreen.U4Cubic.MiddleFive.projection_bound π hD
    have hm := hr.trans (Nat.mul_le_mul_left _ (card_le_card hπ))
    rw [card_singleton, mul_one] at hm
    exact_mod_cast hm
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hc : ((E.image π).card : ℝ) ≤ (p : ℝ) ^ a := by
    apply le_of_mul_le_mul_right _ (show 0 < (p : ℝ) ^ (-a / 2) * (p : ℝ) ^ n by positivity)
    refine (mul_le_mul_of_nonneg_left (P.hit h hh) (Nat.cast_nonneg _)).trans
      (hproj.trans (hs.trans ((mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq ?_)))
    rw [← mul_assoc, ← Real.rpow_add hp0, show a + -a / 2 = a / 2 by ring]
  have sub : (univ.image fun x => F x - P.M h x) ⊆ E.image π - E.image π := by
    intro ξ hξ
    obtain ⟨x, _, rfl⟩ := mem_image.mp hξ
    obtain ⟨u, hu, v, hv, he⟩ := mem_sub.mp (hf x)
    refine mem_sub.mpr ⟨π u, mem_image_of_mem π hu, π v, mem_image_of_mem π hv, ?_⟩
    rw [← map_sub, he]
    rfl
  have hb := (card_le_card sub).trans Finset.card_sub_le
  rw [two_mul, Real.rpow_add hp0]
  refine le_trans ?_ (mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity))
  exact_mod_cast hb

-- Each menu depends only on the two positions and the common translate set.
private def menu (P : Packet f d a) (I : Finset (V p n)) (x m : V p n) :
    Finset (Aff p n) :=
  ((I ×ˢ I) ×ˢ ((univ : Finset (Fin P.J)) ×ˢ (univ : Finset (Fin P.J)))).image
    fun z =>
      let s₀ := z.1.1
      let s₁ := z.1.2
      let i₀ := z.2.1
      let i₁ := z.2.2
      (P.Q (m + x - s₁) i₁ - P.Q (m - s₀) i₀,
       P.q (m + x - s₁) i₁ - P.q (m - s₀) i₀)

private lemma menu_bound (P : Packet f d a) (I : Finset (V p n))
    (hi : (I.card : ℝ) ≤ (p : ℝ) ^ a) (x m : V p n) :
    ((menu P I x m).card : ℝ) ≤ (p : ℝ) ^ (4 * a) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold menu
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  simp only [card_product, card_univ, Fintype.card_fin, Nat.cast_mul]
  rw [show 4 * a = (a + a) + (a + a) by ring, Real.rpow_add hp0, Real.rpow_add hp0]
  exact mul_le_mul (mul_le_mul hi hi (by positivity) (by positivity))
    (mul_le_mul P.count P.count (by positivity) (by positivity)) (by positivity) (by positivity)

private lemma label_at (hd : 0 < d) (hd' : d ≤ 1 / 2) (P : Packet f d a)
    {h : V p n} (hh : h ∈ P.H) {I : Finset (V p n)} {m : V p n}
    (hm : m ∈ (shifted (P.T h) I).image Prod.fst) :
    ∃ s ∈ I, ∃ i : Fin P.J,
      (m, P.Q (m - s) i h + P.q (m - s) i) ∈ shifted (P.T h) I := by
  rw [shifted_projection] at hm
  obtain ⟨y, hy, s, hs, rfl⟩ := mem_add.mp hm
  obtain ⟨⟨v, ξ⟩, hz, rfl⟩ := mem_image.mp hy
  obtain ⟨hb, hw⟩ := P.peak h hh (v, ξ) hz
  change d ^ 10 ≤ ‖wigner (centeredDeriv f h) v ξ‖ at hw
  rw [wigner_centeredDeriv_eq_wigner_midProd] at hw
  have hpower : d ^ 1800 ≤ d ^ 10 :=
    pow_le_pow_of_le_one hd.le (by linarith) (by decide)
  obtain ⟨i, he⟩ := P.cover h hh v hb ξ (hpower.trans hw)
  refine ⟨s, hs, i, ?_⟩
  change (v + s, P.Q (v + s - s) i h + P.q (v + s - s) i) ∈ _
  rw [add_sub_cancel_right, ← he]
  refine mem_add.mpr ⟨(v, ξ), hz, (s, 0),
    mem_image_of_mem (fun t => (t, (0 : V p n))) hs, ?_⟩
  rw [Prod.mk_add_mk, add_zero]

private lemma menu_hits (hd : 0 < d) (hd' : d ≤ 1 / 2) (P : Packet f d a)
    {h : V p n} (hh : h ∈ P.H) {I : Finset (V p n)}
    (hy : 3 / 4 * (p : ℝ) ^ n ≤ (((shifted (P.T h) I).image Prod.fst).card : ℝ))
    (x : V p n) (ok : V p n → Prop)
    (accept : ∀ ξ, (x, ξ) ∈ shifted (P.T h) I - shifted (P.T h) I → ok ξ) :
    (p : ℝ) ^ n ≤ 2 * ((univ.filter fun m =>
      ∃ A ∈ menu P I x m, ok (valAt A h)).card : ℝ) := by
  let Y := (shifted (P.T h) I).image Prod.fst
  refine (joint_witnesses Y hy x).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by norm_num))
  intro m hm
  obtain ⟨hm, hm'⟩ := mem_inter.mp hm
  have hmx : m + x ∈ Y := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hm'
    rwa [sub_add_cancel]
  obtain ⟨s₀, hs₀, i₀, h₀⟩ := label_at hd hd' P hh hm
  obtain ⟨s₁, hs₁, i₁, h₁⟩ := label_at hd hd' P hh hmx
  have hz : ((s₀, s₁), (i₀, i₁)) ∈ (I ×ˢ I) ×ˢ
      ((univ : Finset (Fin P.J)) ×ˢ (univ : Finset (Fin P.J))) :=
    mem_product.mpr ⟨mem_product.mpr ⟨hs₀, hs₁⟩,
      mem_product.mpr ⟨mem_univ i₀, mem_univ i₁⟩⟩
  unfold menu
  refine mem_filter.mpr ⟨mem_univ _, _, mem_image_of_mem _ hz, accept _ ?_⟩
  have hs := sub_mem_sub h₁ h₀
  rw [Prod.mk_sub_mk, add_sub_cancel_left] at hs
  simp only [valAt, LinearMap.sub_apply]
  rwa [sub_add_sub_comm]

/-- Common affine menus on a large set of rows, with uniform defect and offset
bounds for every section of the enlarged difference graphs. -/
theorem graphs : Graphs := by
  intro p _ hp n f hf δ hδ hδ' P
  have hd : 0 < δ / 2 := by positivity
  have hd' : δ / 2 ≤ 1 / 2 := by linarith
  obtain ⟨I, U, hi, hc, sub, hm, hx⟩ := common_cover hp hf hd hd' P
  obtain ⟨hq, hk, hj⟩ := scale_bounds hp hδ hδ'
  let E := fun h => shifted (P.T h) I
  refine ⟨{
    U := U
    sub := sub
    mass := hm
    ok := fun h x ξ => (x, ξ) ∈ E h - E h
    menu := menu P I
    size := menu_bound P I (hc.trans hj)
    many := ?_
    small := ?_ }⟩
  · intro h hh x
    have hy := (shifted_bounds hd P (sub hh) hc (hx h hh)).1
    exact menu_hits (I := I) hd hd' P (sub hh) hy x
      (fun ξ => (x, ξ) ∈ E h - E h) (fun _ hξ => hξ)
  · intro h hh F hF
    obtain ⟨hy, he, he', hs⟩ := shifted_bounds hd P (sub hh) hc (hx h hh)
    refine ⟨?_, offset_bound P (sub hh) hi hs hk F hF⟩
    exact (Nat.cast_le.mpr (card_le_card (defect_subset (E h) F hF))).trans
      ((vertical_bound hd hd' (E h) hy he he' hs).trans_eq hq)

end

end Conjectures.BenGreen.U4Indexed
