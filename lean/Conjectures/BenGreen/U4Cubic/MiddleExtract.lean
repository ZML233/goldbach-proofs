import Mathlib
import Conjectures.BenGreen.U4Cubic.MiddleDefs
import Conjectures.BenGreen.U4Quadratic.Inverse

namespace Conjectures.BenGreen.U4Cubic.MiddleExtract

open scoped BigOperators Classical Pointwise
open Finset
open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect
open Conjectures.BenGreen.U4Cubic.Middle
open PFRLogM.Inverse (rep sum_rep bsg)

noncomputable section

variable {p n : ℕ} [Fact p.Prime]

-- Section 3. Extract dense Wigner graphs with small sumsets.

private lemma dim_pos (p n : ℕ) [Fact p.Prime] : 0 < (p : ℝ) ^ n :=
  pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

private lemma dim_card (p n : ℕ) [Fact p.Prime] :
    ((univ : Finset (V p n)).card : ℝ) = (p : ℝ) ^ n := by
  simp [V, VSpace, ZMod.card]

omit [Fact p.Prime] in
private lemma graph_card (D : Finset (V p n)) (φ : V p n → V p n) :
    (D.image fun x => (x, φ x)).card = D.card :=
  card_image_of_injOn fun _ _ _ _ h => congrArg Prod.fst h

-- The first three vertices determine the fourth via the difference of the first two.
private lemma graph_energy_lower (D : Finset (V p n)) (φ : V p n → V p n) :
    let S := D.image fun x => (x, φ x)
    (exactQuadCount D φ : ℝ) ≤ ∑ t, rep S t ^ 2 := by
  intro S
  let s := fun x => (x, φ x)
  have hs : ∀ x ∈ D, s x ∈ S := fun x hx => mem_image_of_mem _ hx
  let R := (S ×ˢ S ×ˢ S).filter fun z => z.2.2 - (z.1 - z.2.1) ∈ S
  have he : (R.card : ℝ) = ∑ t, rep S t ^ 2 := by
    simp_rw [sq]
    conv_rhs =>
      enter [2, t, 1]
      unfold rep
    rw [sum_rep]
    simp only [rep, R, card_filter, sum_product, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  rw [← he, Nat.cast_le, exactQuadCount_eq]
  apply card_le_card_of_injOn
    (fun t => (s t.1, s (t.1 + t.2.1), s (t.1 + t.2.2)))
  · rintro ⟨x, a, b⟩ ht
    obtain ⟨_, hx, ha, hb, hc, heq⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hs x hx, mem_product.mpr
      ⟨hs _ ha, hs _ hb⟩⟩, ?_⟩
    have e : s (x + b) - (s x - s (x + a)) = s (x + a + b) := by
      apply Prod.ext
      · simp only [s, Prod.fst_sub]; abel
      · change φ (x + b) - (φ x - φ (x + a)) = φ (x + a + b)
        change φ x + φ (x + a + b) = φ (x + a) + φ (x + b) at heq
        rw [sub_sub_eq_add_sub, add_comm, ← heq, add_sub_cancel_left]
    exact e.symm ▸ hs _ hc
  · rintro ⟨x, a, b⟩ _ ⟨y, c, d⟩ _ h
    simp only [s, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, ⟨ha, _⟩, hb, _⟩ := h
    rw [add_left_cancel ha, add_left_cancel hb]

variable {d : ℝ}

private lemma two_steps (hd : 0 < d) (hd' : d ≤ 1 / 2) (k : ℕ) :
    d ^ (k + 1) + d ^ (k + 1) ≤ d ^ k := by
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hd' (pow_pos hd k).le]

private lemma smaller (hd : 0 < d) (hd' : d ≤ 1 / 2) {k l : ℕ} (h : k ≤ l) :
    d ^ l ≤ d ^ k :=
  pow_le_pow_of_le_one hd.le (by linarith) h

private lemma many (hd : 0 < d) (hd' : d ≤ 1 / 2) (k : ℕ)
    (F : V p n → ℝ) (h1 : ∀ x, F x ≤ 1)
    (P : V p n → Prop) [DecidablePred P]
    (h0 : ∀ x, ¬P x → F x ≤ d ^ (k + 1))
    (hm : d ^ k ≤ (∑ x, F x) / (p : ℝ) ^ n) :
    d ^ (k + 1) * (p : ℝ) ^ n ≤ ((univ.filter P).card : ℝ) := by
  have hsum : ∑ x, F x ≤ ∑ x, ((if P x then (1 : ℝ) else 0) + d ^ (k + 1)) := by
    refine sum_le_sum fun x _ => ?_
    split
    · exact (h1 x).trans (le_add_of_nonneg_right (by positivity))
    · rename_i hx
      simpa only [zero_add] using h0 x hx
  rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, dim_card] at hsum
  have hN := dim_pos p n
  linarith only [hsum, (le_div_iff₀ hN).mp hm,
    mul_le_mul_of_nonneg_right (two_steps hd hd' k) hN.le]

private lemma good_rows (hp : 5 ≤ p) {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (hu : d ^ 16 ≤ u4 f) :
    d ^ 17 * (p : ℝ) ^ n ≤
      ((univ.filter fun h => d ^ 17 ≤ u3Avg (centeredDeriv f h)).card : ℝ) := by
  refine many hd hd' 16 (fun h => u3Avg (centeredDeriv f h))
    (fun h => u3Avg_le_one (centeredDeriv_norm_le hf h)) _
    (fun _ h => le_of_not_ge h) ?_
  rw [← inv_mul_eq_div, avg_u3Avg_centeredDeriv_eq_u4 hp]
  exact hu

private lemma fourth_le (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (m : V p n) {u : ℝ} (h : ∀ ξ, ‖wigner g m ξ‖ ≤ u) :
    ∑ ξ, ‖wigner g m ξ‖ ^ 4 ≤ u ^ 2 := by
  calc
    _ ≤ ∑ ξ, u ^ 2 * ‖wigner g m ξ‖ ^ 2 := by
      refine sum_le_sum fun ξ _ => ?_
      rw [show 4 = 2 + 2 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h ξ) _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (wigner_parseval_le_one hp hg m)

private lemma peaks (fourth : Fourth) (hp : 5 ≤ p)
    {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (hu : d ^ 17 ≤ u3Avg g) :
    ∃ (D : Finset (V p n)) (φ : V p n → V p n),
      d ^ 18 * (p : ℝ) ^ n ≤ D.card ∧
      ∀ m ∈ D, d ^ 10 ≤ ‖wigner g m (φ m)‖ := by
  let P := fun m => ∃ ξ, d ^ 10 ≤ ‖wigner g m ξ‖
  let D := univ.filter P
  have hD : d ^ 18 * (p : ℝ) ^ n ≤ D.card := by
    rw [fourth p hp n g] at hu
    refine many hd hd' 17 (fun m => ∑ ξ, ‖wigner g m ξ‖ ^ 4)
      (fun m => (fourth_le hp hg m (wigner_norm_le_one hg m)).trans (by norm_num)) P ?_ hu
    intro m hm
    refine (fourth_le hp hg m (u := d ^ 10) fun ξ =>
      le_of_not_ge (fun h => hm ⟨ξ, h⟩)).trans ?_
    rw [← pow_mul]
    exact smaller hd hd' (by decide)
  have hex : ∀ m ∈ D, ∃ ξ, d ^ 10 ≤ ‖wigner g m ξ‖ :=
    fun _ hm => (mem_filter.mp hm).2
  choose! φ hφ using hex
  exact ⟨D, φ, hD, hφ⟩

private lemma density (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hd : 0 < d) {i j : ℕ} {D : Finset (V p n)} {φ : V p n → V p n}
    (hsize : d ^ j * (p : ℝ) ^ n ≤ D.card)
    (hD : ∀ x ∈ D, d ^ i ≤ ‖wigner g x (φ x)‖) :
    d ^ ((i + j) * 4) ≤ exactQuadDensity D φ := by
  rw [pow_mul, pow_add]
  exact le_trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ (dim_pos p n)).mpr hsize)
      (pow_pos hd i).le) 4)
    (reflection_quad_density_of_graph hp hg D φ (by positivity) hD)

private lemma sumset_bound {G : Type} [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (ht : (0 : ℝ) < T.card)
    (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (h : ((T - T).card : ℝ) ≤ 16384 / (d ^ 113) ^ 10 * T.card) :
    ((T + T).card : ℝ) ≤ (d ^ 2300)⁻¹ * T.card := by
  have hr : ((T + T).card : ℝ) * T.card ≤ ((T - T).card : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast ruzsa_triangle_inequality_add_sub_sub T T T
  have hk : 16384 / (d ^ 113) ^ 10 ≤ (d ^ 1144)⁻¹ := by
    rw [← pow_mul, show 1144 = 14 + 113 * 10 from rfl, pow_add, mul_inv,
      div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd' 14)
      (by norm_num : (0 : ℝ) ≤ 16384)).trans (by norm_num)
  apply le_of_mul_le_mul_right _ ht
  calc
    _ ≤ ((d ^ 1144)⁻¹ * T.card : ℝ) ^ 2 :=
      hr.trans (pow_le_pow_left₀ (by positivity)
        (h.trans (mul_le_mul_of_nonneg_right hk ht.le)) 2)
    _ = (d ^ (1144 * 2))⁻¹ * T.card * T.card := by
      rw [mul_pow, inv_pow, ← pow_mul, sq, mul_assoc]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (smaller hd hd' (by decide))) ht.le) ht.le

-- Lemma 2
private lemma row_graph (fourth : Fourth) (hp : 5 ≤ p)
    {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (hu : d ^ 17 ≤ u3Avg g) :
    ∃ T : Finset (V p n × V p n),
      Set.InjOn Prod.fst (T : Set (V p n × V p n)) ∧ d ^ 133 * (p : ℝ) ^ n ≤ T.card ∧
      (T.card : ℝ) ≤ (p : ℝ) ^ n ∧
      ((T + T).card : ℝ) ≤ (d ^ 2300)⁻¹ * (p : ℝ) ^ n ∧
      ∀ z ∈ T, d ^ 10 ≤ ‖wigner g z.1 z.2‖ := by
  obtain ⟨D, φ, hD, hw⟩ := peaks fourth hp hg hd hd' hu
  let S := D.image fun x => (x, φ x)
  have hS : S.card = D.card := graph_card D φ
  have hlo : d ^ 18 * (p : ℝ) ^ n ≤ S.card := hS.symm ▸ hD
  have hhi : (S.card : ℝ) ≤ (p : ℝ) ^ n := by
    rw [hS, ← dim_card]
    exact Nat.cast_le.mpr (card_le_card (subset_univ _))
  have hN := dim_pos p n
  have hs : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hlo
  have he : 2 * d ^ 113 * (S.card : ℝ) ^ 3 ≤ ∑ t, rep S t ^ 2 := by
    have hh : d ^ 112 ≤ exactQuadDensity D φ :=
      density (i := 10) (j := 18) (φ := φ) hp hg hd hD hw
    have hh' := (le_div_iff₀ (pow_pos hN 3)).mp hh
    refine le_trans ?_ (hh'.trans (graph_energy_lower D φ))
    have h2 := two_steps hd hd' 112
    exact mul_le_mul (by rw [two_mul]; exact h2)
      (pow_le_pow_left₀ hs.le hhi 3) (by positivity) (by positivity)
  obtain ⟨T, hT, hl, hu'⟩ :=
    bsg (S := S) (r := d ^ 113) (card_pos.mp (Nat.cast_pos.mp hs)) (by positivity) he
  have ht : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) hl
  have htN := (Nat.cast_le.mpr (card_le_card hT)).trans hhi
  refine ⟨T, ?_, ?_, htN, (sumset_bound T ht hd hd' hu').trans
    (mul_le_mul_of_nonneg_left htN (by positivity)), ?_⟩
  · intro x hx y hy e
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hT hx)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (hT hy)
    exact congrArg (fun k => (k, φ k)) e
  · refine le_trans ?_ hl
    have h2 : d ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hd.le hd' 2).trans (by norm_num)
    calc
      _ = d ^ 2 * (d ^ 113 * (d ^ 18 * (p : ℝ) ^ n)) := by
        rw [show 133 = 2 + (113 + 18) from rfl, pow_add, pow_add, mul_assoc, mul_assoc]
      _ ≤ 1 / 4 * (d ^ 113 * S.card) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_left hlo (by positivity))
          (by positivity) (by norm_num)
      _ = _ := by ring
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hT hz)
    exact hw x hx

-- Section 4. With A = Q log p and w = d ^ A, an affine fit at density
-- d ^ k costs at most k + 4 powers of w. The column cover uses k = 12200.

omit [Fact p.Prime] in
private lemma log_bound (hp : 5 ≤ p) (Q : ℝ) (hQ : 10 ≤ Q) :
    10 ≤ Q * Real.log p := by
  have h : 1 ≤ Real.log p := by
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (show (2 : ℝ) ^ 2 ≤ p by exact_mod_cast (show 2 ^ 2 ≤ p by omega))
    rw [Real.log_pow] at hm
    push_cast at hm
    linarith [Real.log_two_gt_d9]
  exact le_trans hQ (le_mul_of_one_le_right (by linarith) h)

private lemma cost_eq (p : ℕ) [Fact p.Prime] {δ Q : ℝ} (hδ : 0 < δ) :
    let w := (δ / 2) ^ (Q * Real.log p)
    (p : ℝ) ^ (-cost Q δ) = w ^ 30000 ∧
    (p : ℝ) ^ (-cost Q δ / 2) = w ^ 15000 := by
  intro w
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have he : Real.log (δ / 2) = -ell δ := by
    unfold ell
    rw [Real.log_div hδ.ne' (by norm_num), one_div, Real.log_inv]
    ring
  unfold w cost
  constructor <;>
    rw [← Real.rpow_mul_natCast (by positivity), Real.rpow_def_of_pos hp,
      Real.rpow_def_of_pos (by positivity), he] <;>
    congr 1 <;> push_cast <;> ring

private lemma base_le {A : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2) (hA : 10 ≤ A) :
    d ^ A ≤ d ^ 10 := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hd (by linarith) (by simpa using hA)

private lemma price {A : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2) (hA : 1 ≤ A) (k : ℕ) :
    (d ^ A) ^ (4 + k) ≤ ((2 : ℝ) ^ (-A)) ^ 2 * 64 ^ (-(A / 4)) * (d ^ k) ^ A := by
  rw [pow_add, ← Real.rpow_mul_natCast hd.le A k, mul_comm A (k : ℝ),
    Real.rpow_natCast_mul hd.le]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h : d ^ A ≤ (2 : ℝ) ^ (-A) := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    exact Real.rpow_le_rpow hd.le (by simpa only [one_div] using hd') (by linarith)
  refine le_trans (pow_le_pow_left₀ (by positivity) h 4) ?_
  rw [show 4 = 2 + 2 from rfl, pow_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

variable {A w : ℝ}

-- Select one peak per occupied coordinate. Agreement is recorded inside R itself.
private lemma affine (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (hA : 10 ≤ A)
    (hq : HQuadHyp p A ((2 : ℝ) ^ (-A))) {i j : ℕ}
    (R : Finset (V p n × V p n))
    (hR : ∀ z ∈ R, d ^ i ≤ ‖wigner g z.1 z.2‖)
    (hsize : d ^ j * (p : ℝ) ^ n ≤ (R.image Prod.fst).card) :
    ∃ (L : Mat p n) (b : V p n) (E : Finset (V p n)),
      (d ^ A) ^ (4 + (i + j) * 4) * (p : ℝ) ^ n ≤ E.card ∧
      ∀ x ∈ E, (x, L x + b) ∈ R := by
  let D := R.image Prod.fst
  have ex : ∀ x ∈ D, ∃ ξ, (x, ξ) ∈ R := by
    intro x hx
    obtain ⟨⟨y, ξ⟩, hy, rfl⟩ := mem_image.mp hx
    exact ⟨ξ, hy⟩
  choose! φ hφ using ex
  have h : d ^ ((i + j) * 4) ≤ exactQuadDensity D φ :=
    density (i := i) (j := j) (φ := φ) (D := D) hp hg hd hsize
      (fun x hx => hR (x, φ x) (hφ x hx))
  have hc : (2 : ℝ) ^ (-A) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hA])
  have h1 : 1 ≤ A := by linarith only [hA]
  obtain ⟨L, b, hl⟩ := quad_lift_linearize (ζ := d ^ ((i + j) * 4)) h1 (by positivity) hc hq D φ
    (by positivity) (pow_le_one₀ hd.le (by linarith only [hd'])) h
  refine ⟨L, b, D.filter (fun x => φ x = b + L x),
    (mul_le_mul_of_nonneg_right (price hd hd' h1 ((i + j) * 4)) (dim_pos p n).le).trans hl, ?_⟩
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  rw [add_comm, ← he]
  exact hφ x hx

private lemma base_half (hd : 0 < d) (hd' : d ≤ 1 / 2) (hw : w ≤ d ^ 10) :
    w ≤ 1 / 2 :=
  hw.trans ((smaller hd hd' (by decide : 1 ≤ 10)).trans (by simpa using hd'))

private lemma trade (hd : 0 < d) (hd' : d ≤ 1 / 2) (hw : 0 < w) (hw' : w ≤ d ^ 10)
    {i j : ℕ} (h : i ≤ 10 * j) : w ^ j ≤ d ^ i := by
  refine (pow_le_pow_left₀ hw.le hw' j).trans ?_
  rw [← pow_mul]
  exact smaller hd hd' h

private lemma ceil_budget {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    ∃ J : ℕ, 0 < J ∧ 1 ≤ (J : ℝ) * x ∧ (J : ℝ) * (x * (1 / 2)) ≤ 1 := by
  let J := ⌈x⁻¹⌉₊
  have hl : x⁻¹ ≤ (J : ℝ) := Nat.le_ceil _
  have hu : (J : ℝ) ≤ 2 * x⁻¹ := by
    have h1 : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr hx'
    exact (Nat.ceil_lt_add_one (inv_pos.mpr hx).le).le.trans (by linarith)
  refine ⟨J, Nat.cast_pos.mp (lt_of_lt_of_le (inv_pos.mpr hx) hl), ?_, ?_⟩
  · exact (inv_mul_cancel₀ hx.ne').symm.le.trans (mul_le_mul_of_nonneg_right hl hx.le)
  · refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x * (1 / 2))).trans_eq ?_
    rw [mul_assoc, inv_mul_cancel_left₀ hx.ne']
    norm_num

private lemma budget (hd : 0 < d) (hd' : d ≤ 1 / 2) (hw : 0 < w) (hw' : w ≤ d ^ 10) :
    ∃ J : ℕ, 0 < J ∧
      1 ≤ (J : ℝ) * (w ^ 12204 * (d ^ 1800) ^ 2) ∧
      (J : ℝ) * w ^ 14000 ≤ 1 := by
  have hhalf := base_half hd hd' hw'
  obtain ⟨J, hj, hl, hu⟩ :=
    ceil_budget (x := w ^ 13000) (by positivity) (pow_le_one₀ hw.le (by linarith))
  refine ⟨J, hj, hl.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg J)),
    le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg J)) hu⟩
  · rw [show 13000 = 12204 + 796 from rfl, pow_add, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (trade hd hd' hw hw' (by decide)) (by positivity)
  · rw [show 14000 = 13000 + 1000 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left
      ((smaller hw hhalf (by decide : 1 ≤ 1000)).trans (by simpa using hhalf)) (by positivity)

private lemma peak_card (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {u : ℝ} (hu : 0 < u) :
    ((univ.filter (fun z : V p n × V p n => u ≤ ‖wigner g z.1 z.2‖)).card : ℝ)
      * u ^ 2 ≤ (p : ℝ) ^ n := by
  let R := univ.filter (fun z : V p n × V p n => u ≤ ‖wigner g z.1 z.2‖)
  change (R.card : ℝ) * u ^ 2 ≤ _
  rw [← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ ∑ z ∈ R, ‖wigner g z.1 z.2‖ ^ 2 :=
      sum_le_sum fun _ hz => pow_le_pow_left₀ hu.le (mem_filter.mp hz).2 _
    _ ≤ ∑ z : V p n × V p n, ‖wigner g z.1 z.2‖ ^ 2 :=
      sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      exact (sum_le_sum fun x _ => wigner_parseval_le_one hp hg x).trans_eq
        (by rw [sum_const, nsmul_eq_mul, mul_one, dim_card])

-- Induct on the number of maps still available. Only the projection of the
-- remainder determines whether another affine fit is needed.
private lemma greedy (P : V p n × V p n → Prop) {α γ : ℝ} (hγ : 0 ≤ γ)
    (step : ∀ R : Finset (V p n × V p n), (∀ z ∈ R, P z) →
      γ ≤ (R.image Prod.fst).card →
      ∃ (L : Mat p n) (b : V p n) (E : Finset (V p n)),
        α ≤ E.card ∧ ∀ x ∈ E, (x, L x + b) ∈ R)
    (k : ℕ) (R : Finset (V p n × V p n)) (hR : ∀ z ∈ R, P z)
    (hk : (R.card : ℝ) ≤ k * α) :
    ∃ (Q : Fin k → Mat p n) (q : Fin k → V p n) (B : Finset (V p n)),
      (B.card : ℝ) ≤ γ ∧ ∀ z ∈ R, z.1 ∉ B → ∃ i, z.2 = Q i z.1 + q i := by
  induction k generalizing R with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Nat.cast_nonpos,
      card_eq_zero] at hk
    subst R
    exact ⟨Fin.elim0, Fin.elim0, ∅, by simpa using hγ, by simp⟩
  | succ k ih =>
    by_cases h : ((R.image Prod.fst).card : ℝ) ≤ γ
    · exact ⟨0, 0, _, h, fun _ hz hn => (hn (mem_image_of_mem _ hz)).elim⟩
    obtain ⟨L, b, E, he, hE⟩ := step R hR (le_of_not_ge h)
    let S := E.image fun x => (x, L x + b)
    have hS : S ⊆ R := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact hE x hx
    have hcount : ((R \ S).card : ℝ) + E.card = R.card := by
      have e : S.card = E.card := graph_card E _
      rw [← e]
      exact_mod_cast card_sdiff_add_card_eq_card hS
    have hsmall : ((R \ S).card : ℝ) ≤ k * α := by
      rw [Nat.cast_succ, add_mul, one_mul] at hk
      linarith only [he, hcount, hk]
    obtain ⟨Q, q, B, hB, hcov⟩ :=
      ih (R \ S) (fun z hz => hR z (mem_sdiff.mp hz).1) hsmall
    refine ⟨Fin.cons L Q, Fin.cons b q, B, hB, ?_⟩
    intro z hz hn
    by_cases hz' : z ∈ S
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hz'
      exact ⟨0, by simp⟩
    · obtain ⟨i, hi⟩ := hcov z (mem_sdiff.mpr ⟨hz, hz'⟩) hn
      exact ⟨i.succ, by simpa using hi⟩

-- Lemma 3, one column at a time.
private lemma column (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (hA : 10 ≤ A)
    (hq : HQuadHyp p A ((2 : ℝ) ^ (-A))) {J : ℕ} (i j : ℕ)
    (hj : 1 ≤ (J : ℝ) * ((d ^ A) ^ (4 + (i + j) * 4) * (d ^ i) ^ 2)) :
    ∃ (Q : Fin J → Mat p n) (q : Fin J → V p n) (B : Finset (V p n)),
      (B.card : ℝ) ≤ d ^ j * (p : ℝ) ^ n ∧
      ∀ h ∉ B, ∀ ξ, d ^ i ≤ ‖wigner g h ξ‖ → ∃ l, ξ = Q l h + q l := by
  let P := fun z : V p n × V p n => d ^ i ≤ ‖wigner g z.1 z.2‖
  let R := univ.filter P
  have hk : (R.card : ℝ) ≤ J * ((d ^ A) ^ (4 + (i + j) * 4) * (p : ℝ) ^ n) := by
    have hu : 0 < (d ^ i) ^ 2 := by positivity
    refine le_of_mul_le_mul_right (a := (d ^ i) ^ 2) ?_ hu
    refine (peak_card hp hg (u := d ^ i) (by positivity)).trans ?_
    rw [mul_assoc, mul_right_comm ((d ^ A) ^ (4 + (i + j) * 4)), ← mul_assoc]
    exact le_mul_of_one_le_left (dim_pos p n).le hj
  obtain ⟨Q, q, B, hB, hcov⟩ := greedy P (γ := d ^ j * (p : ℝ) ^ n)
    (α := (d ^ A) ^ (4 + (i + j) * 4) * (p : ℝ) ^ n) (by positivity)
    (fun S hs hsize => affine (i := i) (j := j) hp hg hd hd' hA hq S hs hsize)
    J R (fun _ hz => (mem_filter.mp hz).2) hk
  exact ⟨Q, q, B, hB, fun h hn ξ hξ => hcov (h, ξ) (mem_filter.mpr ⟨mem_univ _, hξ⟩) hn⟩

private lemma transpose_count {X Y : Type} [Fintype Y] [DecidableEq Y]
    (s : Finset X) (C : X → Finset Y) :
    (∑ y, ((s.filter fun x => y ∈ C x).card : ℝ)) = ∑ x ∈ s, ((C x).card : ℝ) := by
  simp_rw [← sum_boole]
  rw [sum_comm]
  simp

-- Section 5. Remove rows with too many exceptions, then fit symmetric slopes.

private lemma discard (k : ℕ) (hd : 0 < d) (hd' : d ≤ 1 / 2)
    {H₀ : Finset (V p n)} (h0 : d ^ 17 * (p : ℝ) ^ n ≤ H₀.card)
    (C : V p n → Finset (V p n))
    (hc : ∀ m, ((C m).card : ℝ) ≤ d ^ (50 + k) * (p : ℝ) ^ n) :
    let B := fun h => univ.filter (fun m => h ∈ C m)
    ∃ H ⊆ H₀, d ^ 18 * (p : ℝ) ^ n ≤ H.card ∧
      ∀ h ∈ H, ((B h).card : ℝ) ≤ d ^ k * (p : ℝ) ^ n := by
  intro B
  set t := d ^ k * (p : ℝ) ^ n with ht
  let P := fun h => t < ((B h).card : ℝ)
  let R := H₀.filter P
  have hN := dim_pos p n
  have hr : (R.card : ℝ) ≤ d ^ 50 * (p : ℝ) ^ n := by
    have htpos : 0 < t := by rw [ht]; positivity
    refine le_of_mul_le_mul_right (a := t) ?_ htpos
    rw [ht]
    calc
      _ = ∑ _h ∈ R, d ^ k * (p : ℝ) ^ n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ R, ((B h).card : ℝ) :=
        sum_le_sum fun _ hh => le_of_lt (mem_filter.mp hh).2
      _ ≤ ∑ h, ((B h).card : ℝ) :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ = ∑ m, ((C m).card : ℝ) := transpose_count univ C
      _ ≤ ∑ _m : V p n, d ^ (50 + k) * (p : ℝ) ^ n := sum_le_sum fun m _ => hc m
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, dim_card, pow_add]
        ac_rfl
  refine ⟨H₀ \ R, sdiff_subset, ?_, ?_⟩
  · have he : ((H₀ \ R).card : ℝ) + R.card = H₀.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show R ⊆ H₀ from filter_subset _ _)
    have h1 : d ^ 18 + d ^ 50 ≤ d ^ 17 :=
      (add_le_add_right (smaller hd hd' (by decide : 18 ≤ 50)) _).trans (two_steps hd hd' 17)
    linarith only [h0, he, hr, mul_le_mul_of_nonneg_right h1 hN.le]
  · intro h hh
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hh
    have hn : ¬ P h := fun hh' => hout ((mem_filter (p := P)).mpr ⟨hin, hh'⟩)
    exact le_of_not_gt hn

-- A graph loses at most one point per forbidden coordinate.
private lemma trim {k : ℕ} (hk : 134 ≤ k) (hd : 0 < d) (hd' : d ≤ 1 / 2)
    {S : Finset (V p n × V p n)} (hinj : Set.InjOn Prod.fst (S : Set (V p n × V p n)))
    (hs : d ^ 133 * (p : ℝ) ^ n ≤ S.card)
    (B : Finset (V p n)) (hb : (B.card : ℝ) ≤ d ^ k * (p : ℝ) ^ n) :
    ∃ T ⊆ S, (∀ z ∈ T, z.1 ∉ B) ∧ d ^ 134 * (p : ℝ) ^ n ≤ T.card := by
  let R := S.filter fun z => z.1 ∈ B
  have hR : R ⊆ S := filter_subset _ _
  have hr : R.card ≤ B.card :=
    card_le_card_of_injOn Prod.fst (fun _ hz => (mem_filter.mp hz).2) (hinj.mono hR)
  refine ⟨S \ R, sdiff_subset, ?_, ?_⟩
  · intro z hz hm
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hm⟩)
  · have he : ((S \ R).card : ℝ) + R.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hR
    have h1 : d ^ 134 + d ^ k ≤ d ^ 133 :=
      (add_le_add_right (smaller hd hd' hk) _).trans (two_steps hd hd' 133)
    linarith only [hs, he, (Nat.cast_le.mpr hr).trans hb,
      mul_le_mul_of_nonneg_right h1 (dim_pos p n).le]

private lemma symmetric_price (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (hw : 0 < w) (hw' : w ≤ d ^ 10) :
    w ^ 15000 ≤ (d ^ 10) ^ 8 * (w ^ 580) ^ 9 := by
  rw [show 15000 = 9780 + 580 * 9 from rfl, pow_add, ← pow_mul, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (trade hd hd' hw hw' (by decide)) (by positivity)

private def matchesOn (T : Finset (V p n × V p n)) (M : Mat p n) (b : V p n) :=
  T.filter (fun z => z.2 = M z.1 + b)

private lemma symmetric_fit (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (hA : 10 ≤ A)
    (hq : HQuadHyp p A ((2 : ℝ) ^ (-A)))
    (T : Finset (V p n × V p n)) (hinj : Set.InjOn Prod.fst (T : Set (V p n × V p n)))
    (ht : d ^ 134 * (p : ℝ) ^ n ≤ T.card)
    (hw : ∀ z ∈ T, d ^ 10 ≤ ‖wigner g z.1 z.2‖) :
    ∃ (M : Mat p n) (b : V p n), symm M ∧
      (d ^ A) ^ 15000 * (p : ℝ) ^ n ≤ (matchesOn T M b).card := by
  have ht' : d ^ 134 * (p : ℝ) ^ n ≤ (T.image Prod.fst).card := by
    rw [card_image_of_injOn hinj]
    exact ht
  obtain ⟨L, a, E, he, hE⟩ := affine (i := 10) (j := 134) hp hg hd hd' hA hq T hw ht'
  obtain ⟨M, b, D, hs, hD, heq, hc⟩ := symmetrize_affine_graph hp hg E L a
    (u := d ^ 10) (α := (d ^ A) ^ 580) (by positivity) (by positivity) he
    (fun x hx => hw (x, L x + a) (hE x hx))
  have hpw := symmetric_price (w := d ^ A) hd hd' (by positivity) (base_le hd hd' hA)
  refine ⟨M, b, hs, ((mul_le_mul_of_nonneg_right hpw (dim_pos p n).le).trans hc).trans
    (Nat.cast_le.mpr ?_)⟩
  refine card_le_card_of_injOn (fun x => (x, L x + a)) ?_
    (fun _ _ _ _ h => congrArg Prod.fst h)
  exact fun x hx => mem_filter.mpr ⟨hE x (hD hx), heq x hx⟩

private lemma row (fourth : Fourth) (hp : 5 ≤ p)
    {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (hA : 10 ≤ A)
    (hq : HQuadHyp p A ((2 : ℝ) ^ (-A))) (hu : d ^ 17 ≤ u3Avg g)
    (B : Finset (V p n)) (hb : (B.card : ℝ) ≤ d ^ 1200 * (p : ℝ) ^ n) :
    ∃ (T : Finset (V p n × V p n)) (M : Mat p n) (b : V p n),
      symm M ∧ (d ^ 134 * (p : ℝ) ^ n ≤ T.card ∧ (T.card : ℝ) ≤ (p : ℝ) ^ n) ∧
      ((T + T).card : ℝ) ≤ (d ^ 2300)⁻¹ * (p : ℝ) ^ n ∧
      (∀ z ∈ T, z.1 ∉ B ∧ d ^ 10 ≤ ‖wigner g z.1 z.2‖) ∧
      (d ^ A) ^ 15000 * (p : ℝ) ^ n ≤ (matchesOn T M b).card := by
  obtain ⟨S, hi, hs, hs', hsum, hw⟩ := row_graph fourth hp hg hd hd' hu
  obtain ⟨T, ht, hB, hlo⟩ := trim (k := 1200) (by decide) hd hd' hi hs B hb
  obtain ⟨M, b, hm, hh⟩ := symmetric_fit hp hg hd hd' hA hq T (hi.mono ht) hlo
    (fun z hz => hw z (ht hz))
  exact ⟨T, M, b, hm, ⟨hlo, (Nat.cast_le.mpr (card_le_card ht)).trans hs'⟩,
    (Nat.cast_le.mpr (card_le_card (add_subset_add ht ht))).trans hsum,
    fun z hz => ⟨hB z hz, hw z (ht hz)⟩, hh⟩

-- Per-column pigeonhole. A row may be covered by several indices.
private lemma popular {X : Type} [DecidableEq X] {J : ℕ} (hj : 0 < J)
    (H S : Finset X) (hs : S ⊆ H) (P : Fin J → X → Prop)
    (hc : ∀ x ∈ S, ∃ i, P i x) :
    ∃ (j : Fin J) (D : Finset X), D ⊆ H ∧ (∀ x ∈ D, P j x) ∧
      (S.card : ℝ) ≤ J * (D.card : ℝ) := by
  let F := fun i => S.filter (P i)
  have hu : S ⊆ univ.biUnion F := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hx, hi⟩⟩
  obtain ⟨j, _, hmax⟩ := exists_max_image univ (fun i => (F i).card)
    ⟨⟨0, hj⟩, mem_univ _⟩
  refine ⟨j, F j, (filter_subset _ _).trans hs, fun _ hx => (mem_filter.mp hx).2, ?_⟩
  have h : S.card ≤ J * (F j).card := calc
    _ ≤ ∑ i, (F i).card := (card_le_card hu).trans card_biUnion_le
    _ ≤ ∑ _i : Fin J, (F j).card := sum_le_sum hmax
    _ = _ := by simp
  exact_mod_cast h

private lemma select {J : ℕ} (hj : 0 < J)
    (H : Finset (V p n)) (C : V p n → Finset (V p n)) (r : ℝ)
    (hm : ∀ h ∈ H, r ≤ (C h).card)
    (P : V p n → Fin J → V p n → Prop)
    (hc : ∀ h ∈ H, ∀ m ∈ C h, ∃ i, P m i h) :
    ∃ (j : V p n → Fin J) (D : V p n → Finset (V p n)),
      (∀ m, D m ⊆ H) ∧ (∀ m h, h ∈ D m → P m (j m) h) ∧
      (H.card : ℝ) * r ≤ J * ∑ m, ((D m).card : ℝ) := by
  let S := fun m => H.filter fun h => m ∈ C h
  have cover : ∀ m, ∀ h ∈ S m, ∃ i, P m i h :=
    fun m h hh => hc h (mem_filter.mp hh).1 m (mem_filter.mp hh).2
  choose j D hv ha hd using fun m => popular hj H (S m) (filter_subset _ _) (P m) (cover m)
  refine ⟨j, D, hv, ha, ?_⟩
  calc
    _ = ∑ _h ∈ H, r := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ H, ((C h).card : ℝ) := sum_le_sum hm
    _ = ∑ m, ((S m).card : ℝ) := (transpose_count H C).symm
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun m _ => hd m

-- The list costs 14000 powers of w and row agreement costs 15000.
-- The remaining 1000 absorb the row density and the factor of two.
private lemma incidence_cost (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (hw : 0 < w) (hw' : w ≤ d ^ 10) {J : ℕ} (hj : (J : ℝ) * w ^ 14000 ≤ 1) :
    (J : ℝ) * w ^ 30000 ≤ 1 ∧
    (J : ℝ) * (2 * w ^ 30000) ≤ d ^ 18 * w ^ 15000 := by
  have hhalf := base_half hd hd' hw'
  constructor
  · exact (mul_le_mul_of_nonneg_left (smaller hw hhalf (by decide : 14000 ≤ 30000))
      (Nat.cast_nonneg J)).trans hj
  · have ht : w ^ 999 ≤ d ^ 18 := trade hd hd' hw hw' (by decide)
    have h2 : 2 * w ≤ 1 := by linarith only [hhalf]
    calc
      _ = ((J : ℝ) * w ^ 14000) * ((2 * w) * w ^ 999) * w ^ 15000 := by
        rw [show 30000 = 14000 + (1 + 999) + 15000 from rfl, pow_add, pow_add,
          pow_add, pow_one, mul_assoc (w ^ 14000), mul_left_comm (2 : ℝ) (w ^ 14000)]
        simp only [mul_assoc]
      _ ≤ 1 * (1 * d ^ 18) * w ^ 15000 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hj
          (mul_le_mul h2 ht (by positivity) (by norm_num)) (by positivity) (by norm_num))
          (by positivity)
      _ = _ := by rw [one_mul, one_mul]

private lemma count_edges {N L E r t : ℝ} (hn : 0 ≤ N)
    {J : ℕ} (hj : 0 < J) (h : (J : ℝ) * t ≤ r * L)
    (hL : 0 ≤ L) {b : ℝ} (hb : r * N ≤ b) (he : b * (L * N) ≤ J * E) :
    t * N ^ 2 ≤ E := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hj : (0 : ℝ) < J)
  calc
    _ = (J : ℝ) * t * N ^ 2 := by rw [mul_assoc]
    _ ≤ r * L * N ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = r * N * (L * N) := by rw [sq]; ac_rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_right hb (mul_nonneg hL hn)).trans he

-- Project the fitted points and use the midpoint swap before choosing one index.
private lemma compatible {f : V p n → ℂ} (hd : 0 < d) (hd' : d ≤ 1 / 2)
    {H : Finset (V p n)} (hH : d ^ 18 * (p : ℝ) ^ n ≤ H.card)
    (T : V p n → Finset (V p n × V p n)) (B : V p n → Finset (V p n))
    (M : V p n → Mat p n) (b : V p n → V p n)
    {J : ℕ} (hj : 0 < J) (Q : V p n → Fin J → Mat p n) (q : V p n → Fin J → V p n)
    {L t : ℝ} (hl : 0 ≤ L) (hcost : (J : ℝ) * t ≤ d ^ 18 * L)
    (hpeak : ∀ h ∈ H, ∀ z ∈ T h, z.1 ∉ B h ∧
      d ^ 10 ≤ ‖wigner (centeredDeriv f h) z.1 z.2‖)
    (hhit : ∀ h ∈ H, L * (p : ℝ) ^ n ≤ (matchesOn (T h) (M h) (b h)).card)
    (hcov : ∀ h ∈ H, ∀ m ∉ B h, ∀ ξ, d ^ 1800 ≤ ‖wigner (midProd f m) h ξ‖ →
      ∃ i, ξ = Q m i h + q m i) :
    ∃ (j : V p n → Fin J) (D : V p n → Finset (V p n)),
      (∀ m, D m ⊆ H) ∧
      (∀ m h, h ∈ D m → M h m + b h = Q m (j m) h + q m (j m)) ∧
      t * ((p : ℝ) ^ n) ^ 2 ≤ ∑ m, ((D m).card : ℝ) := by
  let C := fun h => (matchesOn (T h) (M h) (b h)).image Prod.fst
  have hm : ∀ h ∈ H, L * (p : ℝ) ^ n ≤ (C h).card := by
    intro h hh
    unfold C
    rw [card_image_of_injOn]
    · exact hhit h hh
    · intro x hx y hy e
      exact Prod.ext e (by rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2, e])
  let P := fun m i h => M h m + b h = Q m i h + q m i
  have hc : ∀ h ∈ H, ∀ m ∈ C h, ∃ i, P m i h := by
    intro h hh m hm'
    obtain ⟨⟨x, ξ⟩, hz, rfl⟩ := mem_image.mp hm'
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨hB, hw⟩ := hpeak h hh (x, ξ) hz
    change ξ = M h x + b h at he
    have hu : d ^ 1800 ≤ ‖wigner (midProd f x) h ξ‖ := by
      rw [← wigner_centeredDeriv_eq_wigner_midProd]
      exact (smaller hd hd' (by decide : 10 ≤ 1800)).trans hw
    obtain ⟨i, hi⟩ := hcov h hh x hB ξ hu
    exact ⟨i, he.symm.trans hi⟩
  obtain ⟨j, D, hv, ha, he⟩ := select hj H C _ hm P hc
  exact ⟨j, D, hv, ha, count_edges (dim_pos p n).le hj hcost hl hH he⟩

private lemma packet (fourth : Fourth) (hp : 5 ≤ p)
    {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (hA : 10 ≤ A)
    (hq : HQuadHyp p A ((2 : ℝ) ^ (-A))) (hu : d ^ 16 ≤ u4 f)
    {a : ℝ} (ha : (p : ℝ) ^ (-a) = (d ^ A) ^ 30000)
    (ha' : (p : ℝ) ^ (-a / 2) = (d ^ A) ^ 15000) :
    Nonempty (Packet f d a) := by
  let w := d ^ A
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ d ^ 10 := base_le hd hd' hA
  obtain ⟨J, hj, hsteps, hbudget⟩ := budget hd hd' hw hw'
  obtain ⟨hcount, hcost⟩ := incidence_cost hd hd' hw hw' hbudget
  have hJ : (J : ℝ) ≤ (p : ℝ) ^ a := by
    rw [← ha, Real.rpow_neg (Nat.cast_nonneg p), ← div_eq_mul_inv] at hcount
    have hpos := Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (Fact.out : p.Prime).pos : (0 : ℝ) < p) a
    simpa only [one_mul] using (div_le_iff₀ hpos).mp hcount
  choose Q q C hc hcover using
    fun m => column hp (midProd_norm_le hf m) hd hd' hA hq (J := J) 1800 1250 hsteps
  let B := fun h => univ.filter fun m => h ∈ C m
  let H₀ := univ.filter fun h => d ^ 17 ≤ u3Avg (centeredDeriv f h)
  have h0 : d ^ 17 * (p : ℝ) ^ n ≤ H₀.card := good_rows hp hf hd hd' hu
  obtain ⟨H, hsub, hH, hbad⟩ := discard 1200 hd hd' h0 C hc
  have cov : ∀ h ∈ H, ∀ m ∉ B h, ∀ ξ, d ^ 1800 ≤ ‖wigner (midProd f m) h ξ‖ →
      ∃ i, ξ = Q m i h + q m i := by
    intro h _ m hm
    exact hcover m h (fun h' => hm (mem_filter.mpr ⟨mem_univ _, h'⟩))
  choose! T M b hsym hsize hsmall hpeak hhit using
    fun h (hh : h ∈ H) => row fourth hp (centeredDeriv_norm_le hf h)
      hd hd' hA hq (mem_filter.mp (hsub hh)).2 (B h) (hbad h hh)
  obtain ⟨j, D, hvalid, hagree, hedges⟩ :=
    compatible (f := f) hd hd' hH T B M b hj Q q
      (L := w ^ 15000) (t := 2 * w ^ 30000) (by positivity) hcost hpeak hhit cov
  exact ⟨{
    H := H, T := T, B := B, M := M, b := b
    J := J, Q := Q, q := q, j := j, D := D
    count := hJ
    valid := hvalid
    edges := by rw [ha]; exact hedges
    agree := hagree
    sym := hsym
    size := hsize
    small := hsmall
    peak := hpeak
    hit := by rw [ha']; exact hhit
    bad := hbad
    cover := cov }⟩

/-- Extract the row graphs, symmetric fits and compatible column maps from Fourth. -/
theorem extract :
    Conjectures.BenGreen.U4Cubic.Middle.Fourth →
      Conjectures.BenGreen.U4Cubic.Middle.Extract := by
  intro fourth p _ hp n f hf δ Q hδ hδ' hQ hq hu
  obtain ⟨ha, ha'⟩ := cost_eq (Q := Q) p hδ
  refine packet fourth hp hf (by positivity) (by linarith only [hδ'])
    (log_bound hp Q hQ) (hq p hp) ?_ ha ha'
  exact (pow_le_pow_left₀ (by positivity) (by linarith only [hδ] : δ / 2 ≤ δ) 16).trans hu

end

end Conjectures.BenGreen.U4Cubic.MiddleExtract
