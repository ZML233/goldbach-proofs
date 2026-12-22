import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A042Entropy

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Rows.Envelope
/-! # Simultaneous discrepancy for a finite family of row tests -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar
open scoped BigOperators
namespace ArrayChowla.Rows

variable {M N H e m : ℕ} [NeZero M] {W Z : ℕ → ℝ} {B R δ D t : ℝ}
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Deterministic majorant for all adaptive choices of a finite index. -/
theorem exp_envelope (F : ι → ℕ → ℝ)
    (hf : ∀ a, Depends M (F a))
    (hm : ∀ a, Haar.mean M (fun n => exp (F a n)) ≤ exp 18) :
    ∃ G, Depends M G ∧ Haar.mean M G ≤ log (Fintype.card ι) + 18 ∧
      ∀ a n, F a n ≤ G n := by
  let C := log (Fintype.card ι) + 18
  let S (n) := ∑ a, exp (F a n)
  have hs : Depends M S :=
    fun x y h => sum_congr rfl fun a _ => congrArg exp (hf a x y h)
  refine ⟨fun n => S n / exp C + (C - 1), hs.map (fun x => x / exp C + (C-1)), ?_, ?_⟩
  · have hc : Haar.mean M S ≤ exp C := by
      unfold S C
      rw [mean_sum M _ (fun a n => exp (F a n)), exp_add, exp_log (by positivity)]
      exact (sum_le_sum (fun a (_ : a ∈ univ) => hm a)).trans_eq
        (by rw [sum_const, card_univ, nsmul_eq_mul])
    simp only [div_eq_mul_inv]
    rw [mean_add, mean_mul_const, mean_const, ← div_eq_mul_inv]
    have he := (div_le_one (exp_pos C)).mpr hc
    change _ ≤ C
    linarith only [he]
  intro a n
  have hs' : exp (F a n) ≤ S n := single_le_sum
    (f := fun b => exp (F b n)) (fun _ _ => (exp_pos _).le) (mem_univ _)
  have he := add_one_le_exp (F a n - C)
  rw [exp_sub] at he
  linarith only [he, div_le_div_of_nonneg_right hs' (exp_pos C).le]

omit [Nonempty ι] [Fintype ι] in
theorem mean_slide (N : ℕ) (hn : 0 < N) {f : ℕ → ℝ} (hf : Depends M f) :
    Haar.mean M (fun n => 𝔼 i : Fin N, f (n+i.val)) = Haar.mean M f := by
  have : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  rw [show Haar.mean M (fun n => 𝔼 i : Fin N, f (n+i.val)) =
      𝔼 i : Fin N, Haar.mean M (fun n => f (n+i.val)) from
      expect_comm univ univ (fun z : ZMod M => fun i : Fin N => f (z.val+i.val))]
  simp only [mean_shift M hf, Fintype.expect_const]

private theorem payoff_compare {w : ℝ} (ht : 0 < t) (hw : 0 ≤ w)
    {f : ℝ} (hf : |f| ≤ 4) (z : ℝ) :
    w * (z-1) * f ≤ (1/t)*payoff δ t w f (min z D) +
      16 * δ * w + 4 * (w * (z - min z D)) := by
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf)
    (mul_nonneg hw (sub_nonneg.mpr (min_le_left z D)))
  unfold payoff
  rw [← mul_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ ht.ne', one_mul]
  linarith only [hh]

def rowSum (e : ℕ) (W : ℕ → ℝ) (n : ℕ) (f : Fin N → ℝ) : ℝ :=
  𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val) * f i

private theorem pointwise (g : Geometry M N H e m W B) (hr : Rate B R δ D t)
    (Z : ℕ → ℝ) (n : ℕ) (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 4) :
    rowSum e W n (fun i => (Z (n+i.val)-1)*f i) ≤
      ((e:ℝ)/N * (1/t)) * score e W Z δ D t f n +
      16*δ * (𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val)) +
      4 * (𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val) *
        (Z (n+i.val) - clip D Z (n+i.val))) := by
  let F (i : Fin N) := payoff δ t (W (n+i.val)) (f i) (clip D Z (n+i.val))
  have he : (𝔼 i : Fin N, Erase.mark e (n+i.val) * F i) =
      ((e:ℝ)/N) * score e W Z δ D t f n := expect_mark e n F
  rw [show ((e:ℝ)/N * (1/t)) * score e W Z δ D t f n =
      (1/t) * (((e:ℝ)/N) * score e W Z δ D t f n) by ring, ← he,
      mul_expect, mul_expect, mul_expect, ← expect_add_distrib, ← expect_add_distrib]
  unfold rowSum
  refine expect_le_expect fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left
    (payoff_compare (D := D) (δ := δ) hr.pos (g.nonneg (n+i.val)) (hf i) (Z (n+i.val)))
    (Erase.mark_nonneg e (n+i.val))
  dsimp only
  unfold F clip
  linarith only [hh]

theorem Geometry.envelope (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card ι) + 18 ≤ t*H*δ)
    (f : ι → Fin N → ℝ) (hf : ∀ a i, |f a i| ≤ 4) :
    ∃ G : ℕ → ℝ, Depends M G ∧ Haar.mean M G ≤ 23*δ ∧
      ∀ a n, rowSum e W n (fun i => (Z (n+i.val)-1)*f a i) ≤ G n := by
  obtain ⟨A, ha, hma, hle⟩ := exp_envelope (fun a => score e W Z δ D t (f a))
    (fun a => g.score_period hz D t (f a)) (fun a => g.score_moment hz hr (f a) (hf a))
  let U (n : ℕ) := Erase.mark e n * W n
  let V (n : ℕ) := U n * (Z n - clip D Z n)
  let slide (F : ℕ → ℝ) (n : ℕ) := 𝔼 i : Fin N, F (n+i.val)
  have hs {F} (h : Depends M F) : Depends M (slide F) :=
    fun x y he => expect_congr rfl fun i _ => h _ _ (he.add_right i.val)
  have hu : Depends M U := g.marked.of_dvd g.period
  have hv : Depends M V := hu.mul (hz.depends.map fun z => z - min z D)
  let c := (e:ℝ)/N * (1/t)
  have ht := hr.pos
  have hδ := hr.small
  have cp : 0 ≤ c := by unfold c; positivity
  refine ⟨fun n => c * A n + 16*δ * slide U n + 4 * slide V n, ?_, ?_, ?_⟩
  · intro x y he
    dsimp only
    rw [ha _ _ he, hs hu _ _ he, hs hv _ _ he]
  · have hc' : c * Haar.mean M A ≤ 3*δ := by
      refine (mul_le_mul_of_nonneg_left (hma.trans hc) cp).trans ?_
      have hn := g.positive
      have hl : (e:ℝ) * H ≤ 3 * N := by exact_mod_cast g.long
      unfold c
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hl hδ.le]
    unfold slide
    rw [mean_add, mean_add, mean_const_mul, mean_const_mul, mean_const_mul,
      mean_slide N g.positive hu, mean_slide N g.positive hv]
    have hu' : Haar.mean M U ≤ 1 := g.mass
    have hv' : Haar.mean M V ≤ δ := g.tail hz hr
    linarith only [hc', mul_le_mul_of_nonneg_left hu' hδ.le, hv']
  intro a n
  exact (pointwise g hr Z n (f a) (hf a)).trans <| add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (hle a n) cp) le_rfl) le_rfl

end ArrayChowla.Rows
end
end

-- Chowla.Rows.Error
/-! # Weighted block errors and dictionary changes of measure -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows

abbrev Block (N : ℕ) := ℕ → ℕ → Fin N → ℝ

variable {N M H e m : ℕ} {u : Cut} {k : ℕ} {W Z : ℕ → ℝ} {B R δ D t : ℝ}
variable {a b c : Block N}

def One (a : Block N) : Prop := ∀ X n i, |a X n i| ≤ 1

def distance (W : ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) : ℝ :=
  𝔼 i : Fin N, W (n+i.val) * (a i - b i)^2

def err (u : Cut) (k : ℕ) (W : ℕ → ℝ) (a b : Block N) : ℝ :=
  I u k (fun X n => distance W n (a X n) (b X n))

def rowWeight (e : ℕ) (W : ℕ → ℝ) (n : ℕ) : ℝ := Erase.mark e n * W n

def tilt (e : ℕ) (W Z : ℕ → ℝ) (n : ℕ) : ℝ := rowWeight e W n * Z n

def view (N : ℕ) (Y : Obs) : Block N := fun X n i => Y X (n+i.val)

def select {ι : Type*} (A : ι → Fin N → ℝ) (a : ℕ → ℕ → ι) : Block N :=
  fun X n => A (a X n)

theorem one_view {Y : Obs} (h : UnitBound Y) (N : ℕ) : One (view N Y) :=
  fun _ _ _ => h _ _

theorem one_select {ι : Type*} {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a : ℕ → ℕ → ι) : One (select A a) := fun _ _ _ => h _ _

theorem One.bdd (ha : One a) (i : Fin N) : Bdd fun X n => a X n i :=
  ⟨1, fun X n => ha X n _⟩

theorem bdd_distance (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    Bdd fun X n => distance W n (a X n) (b X n) :=
  bdd_expect univ (fun i : Fin N => fun X n => W (n+i.val) * (a X n i - b X n i)^2)
    fun i _ => (hw.comp (· + i.val)).mul ((ha.bdd i).sub (hb.bdd i)).sq

theorem err_expect (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    err u k W a b =
      𝔼 i : Fin N, I u k (fun X n => W (n+i.val) * (a X n i - b X n i)^2) :=
  I_expect u k univ (fun i : Fin N => fun X n => W (n+i.val) * (a X n i - b X n i)^2)
    fun i _ => (hw.comp (· + i.val)).mul ((ha.bdd i).sub (hb.bdd i)).sq

theorem distance_nonneg (hw : ∀ n, 0 ≤ W n) (n : ℕ) (a b : Fin N → ℝ) :
    0 ≤ distance W n a b :=
  expect_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)

theorem distance_comm (W : ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) :
    distance W n a b = distance W n b a :=
  expect_congr rfl fun _ _ => congrArg (_ * ·) (sub_sq_comm _ _)

theorem distance_triangle (hw : ∀ n, 0 ≤ W n) (n : ℕ) (a b c : Fin N → ℝ) :
    distance W n a b ≤ 2 * distance W n a c + 2 * distance W n c b := by
  unfold distance
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  have he : (a i-b i)^2 ≤ 2*(a i-c i)^2 + 2*(c i-b i)^2 := by
    nlinarith [sq_nonneg (a i+b i-2*c i)]
  linarith only [mul_le_mul_of_nonneg_left he (hw (n+i.val))]

theorem err_nonneg (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (h0 : ∀ n, 0 ≤ W n) (ha : One a) (hb : One b) : 0 ≤ err u k W a b :=
  I_nonneg u k (bdd_distance hw ha hb) fun _ _ => distance_nonneg h0 _ _ _

theorem err_comm (u : Cut) (k : ℕ) (W : ℕ → ℝ) (a b : Block N) :
    err u k W a b = err u k W b a :=
  I_congr u k fun _ _ _ _ => distance_comm _ _ _ _

theorem err_triangle (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (h0 : ∀ n, 0 ≤ W n) (ha : One a) (hb : One b) (hc : One c) :
    err u k W a b ≤ 2 * err u k W a c + 2 * err u k W c b := by
  have hx := (bdd_const 2).mul (bdd_distance hw ha hc)
  have hy := (bdd_const 2).mul (bdd_distance hw hc hb)
  refine (I_mono u k (bdd_distance hw ha hb) (hx.add hy)
    (fun _ _ => distance_triangle h0 _ _ _ _)).trans_eq ?_
  rw [I_add u k hx hy, I_const_mul u k _ (bdd_distance hw ha hc),
    I_const_mul u k _ (bdd_distance hw hc hb)]
  rfl

theorem err_add (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (hz : Bdd fun _ n => Z n) (ha : One a) (hb : One b) :
    err u k (fun n => W n + Z n) a b = err u k W a b + err u k Z a b := by
  unfold err distance
  simp only [add_mul, expect_add_distrib]
  exact I_add u k (bdd_distance hw ha hb) (bdd_distance hz ha hb)

theorem err_mono (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (hz : Bdd fun _ n => Z n) (ha : One a) (hb : One b) (hle : ∀ n, W n ≤ Z n) :
    err u k W a b ≤ err u k Z a b :=
  I_mono u k (bdd_distance hw ha hb) (bdd_distance hz ha hb)
    fun _ _ => expect_le_expect fun _ _ =>
      mul_le_mul_of_nonneg_right (hle _) (sq_nonneg _)

theorem sq_test {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |(x-y)^2| ≤ 4 := by
  rw [abs_pow]
  have he : |x-y| ≤ 2 := (abs_sub _ _).trans (by linarith)
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (by norm_num : (2:ℝ)^2 ≤ 4)

variable [NeZero M]

theorem Geometry.mark_bdd (g : Geometry M N H e m W B) :
    Bdd fun _ n => rowWeight e W n := (g.marked.of_dvd g.period).bdd

theorem Geometry.mark_nonneg (g : Geometry M N H e m W B) (n) :
    0 ≤ rowWeight e W n := mul_nonneg (Erase.mark_nonneg _ _) (g.nonneg _)

theorem Geometry.tilt_bdd (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ) :
    Bdd fun _ n => tilt e W Z n := g.mark_bdd.mul hz.depends.bdd

theorem Geometry.tilt_nonneg (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ) (n) :
    0 ≤ tilt e W Z n := mul_nonneg (g.mark_nonneg _) (hz.nonneg _)

theorem Geometry.change (u : Cut) (k : ℕ) (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) :
    |err u k (tilt e W Z) (select A a) (select A b) -
      err u k (rowWeight e W) (select A a) (select A b)| ≤ k * (23*δ) := by
  let f (p : ι × ι) (i : Fin N) := (A p.1 i - A p.2 i)^2
  have hf (p i) : |f p i| ≤ 4 := sq_test (h _ _) (h _ _)
  have h1 := bdd_distance (g.tilt_bdd hz) (one_select h a) (one_select h b)
  have h0 := bdd_distance g.mark_bdd (one_select h a) (one_select h b)
  let D₁ (X n) := distance (tilt e W Z) n (select A a X n) (select A b X n)
  let D₀ (X n) := distance (rowWeight e W) n (select A a X n) (select A b X n)
  change |I u k D₁ - I u k D₀| ≤ _
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨G, hG, hm, he⟩ := g.envelope hz hr hc f hf
    rw [← I_sub u k h1 h0]
    refine (I_mono u k (h1.sub h0) hG.bdd ?_).trans ?_
    · intro X n
      refine le_trans (le_of_eq ?_) (he (a X n,b X n) n)
      unfold distance rowSum
      rw [← expect_sub_distrib]
      exact expect_congr rfl fun i _ => by simp only [select, tilt, rowWeight, f]; ring
    rw [I_eq_mean u k M hG]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  obtain ⟨G, hG, hm, he⟩ := g.envelope hz hr hc (fun p i => -f p i)
    (fun p i => by rw [abs_neg]; exact hf p i)
  rw [← I_sub u k h0 h1]
  refine (I_mono u k (h0.sub h1) hG.bdd ?_).trans ?_
  · intro X n
    refine le_trans (le_of_eq ?_) (he (a X n,b X n) n)
    unfold distance rowSum
    rw [← expect_sub_distrib]
    exact expect_congr rfl fun i _ => by simp only [select, tilt, rowWeight, f]; ring
  rw [I_eq_mean u k M hG]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end ArrayChowla.Rows
end
end

-- Chowla.Rows.Training
/-! # Least squares on a row with many reference words -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows

variable {N : ℕ} {ι β : Type*} [Fintype β]

/-- A fixed tie rule. -/
def best [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ι :=
  Classical.choose (exists_min_image univ f univ_nonempty)

theorem best_le [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ι) :
    f (best f) ≤ f a :=
  (Classical.choose_spec (exists_min_image univ f univ_nonempty)).2 _ (mem_univ a)

def objective (Ω : β → ℕ → ℝ) (n : ℕ) (Q : β → Fin N → ℝ) (a : Fin N → ℝ) : ℝ :=
  𝔼 j, distance (Ω j) n a (Q j)

theorem distance_avg (Ω : β → ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) :
    distance (fun n => 𝔼 j, Ω j n) n a b = 𝔼 j, distance (Ω j) n a b := by
  unfold distance
  simp_rw [expect_mul]
  exact expect_comm _ _ _

theorem train_point {Ω : β → ℕ → ℝ} (hp : ∀ j n, 0 ≤ Ω j n)
    {n : ℕ} {Q : β → Fin N → ℝ} {a b : Fin N → ℝ}
    (h : objective Ω n Q a ≤ objective Ω n Q b) (Y : Fin N → ℝ) :
    distance (fun x => 𝔼 j, Ω j x) n a b ≤
      8 * distance (fun x => 𝔼 j, Ω j x) n b Y + 8 * objective Ω n Q Y := by
  have h₁ : distance (fun x => 𝔼 j, Ω j x) n a b ≤
      2 * objective Ω n Q a + 2 * objective Ω n Q b := by
    rw [distance_avg]
    unfold objective
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun j _ => ?_
    rw [distance_comm _ _ b (Q j)]
    exact distance_triangle (hp j) n a b (Q j)
  have h₂ : objective Ω n Q b ≤ 2 * distance (fun x => 𝔼 j, Ω j x) n b Y +
      2 * objective Ω n Q Y := by
    rw [distance_avg]
    unfold objective
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun j _ => distance_triangle (hp j) n b (Q j) Y
  linarith only [h₁, h₂, h]

variable {W : ℕ → ℝ} {Ω : β → ℕ → ℝ} {Q : β → Block N}
variable {a b Y : Block N}

theorem err_avg (u : Cut) (k : ℕ) (hb : ∀ j, Bdd fun _ n => Ω j n)
    (ha : One a) (hc : One b) :
    err u k (fun n => 𝔼 j, Ω j n) a b = 𝔼 j, err u k (Ω j) a b := by
  unfold err
  simp_rw [distance_avg]
  exact I_expect u k univ
    (fun j X n => distance (Ω j) n (a X n) (b X n))
    (fun j _ => bdd_distance (hb j) ha hc)

theorem train (u : Cut) (k : ℕ) (hb : ∀ j, Bdd fun _ n => Ω j n)
    (hp : ∀ j n, 0 ≤ Ω j n) (he : ∀ n, (𝔼 j, Ω j n) = W n)
    (ha : One a) (hc : One b) (hq : ∀ j, One (Q j)) (hy : One Y)
    (h : ∀ X n, objective Ω n (fun j => Q j X n) (a X n) ≤
      objective Ω n (fun j => Q j X n) (b X n)) :
    err u k W a b ≤ 8 * err u k W b Y + 8 * (𝔼 j, err u k (Ω j) Y (Q j)) := by
  rw [← funext he]
  have hw := bdd_expect univ (fun j _ n => Ω j n) (fun j _ => hb j)
  let O (j : β) : Obs := fun X n => distance (Ω j) n (Y X n) (Q j X n)
  have ho (j) (_ : j ∈ univ) : Bdd (O j) := bdd_distance (hb j) hy (hq j)
  have hm := bdd_expect univ O ho
  have ht := bdd_distance hw hc hy
  refine le_trans (I_mono u k (bdd_distance hw ha hc)
    (((bdd_const 8).mul ht).add ((bdd_const 8).mul hm)) ?_) ?_
  · exact fun X n => train_point hp (h X n) (Y X n)
  rw [I_add u k ((bdd_const 8).mul ht) ((bdd_const 8).mul hm),
    I_const_mul u k 8 ht, I_const_mul u k 8 hm, I_expect u k univ O ho]
  exact le_rfl

end ArrayChowla.Rows
end
end

-- Chowla.Rows.MeanError
/-! # Averaging a family of weighted errors -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows

variable {N : ℕ} {ι : Type*} {Ω : ι → ℕ → ℝ} {a b : Block N}

theorem err_average_over (u : Cut) (k : ℕ) (s : Finset ι)
    (hb : ∀ j ∈ s, Bdd fun _ n => Ω j n) (ha : One a) (hc : One b) :
    err u k (fun n => 𝔼 j ∈ s, Ω j n) a b = 𝔼 j ∈ s, err u k (Ω j) a b := by
  have he (X n) : distance (fun n => 𝔼 j ∈ s, Ω j n) n (a X n) (b X n) =
      𝔼 j ∈ s, distance (Ω j) n (a X n) (b X n) := by
    unfold distance
    simp_rw [expect_mul]
    exact expect_comm _ _ _
  unfold err
  simp_rw [he]
  exact I_expect u k s
    (fun j X n => distance (Ω j) n (a X n) (b X n))
    (fun j hj => bdd_distance (hb j hj) ha hc)

theorem err_weighted (u : Cut) (k : ℕ) (s : Finset ι) (w : ι → ℝ)
    (hb : ∀ j ∈ s, Bdd fun _ n => Ω j n) (ha : One a) (hc : One b) :
    err u k (fun n => ∑ j ∈ s, w j * Ω j n) a b =
      ∑ j ∈ s, w j * err u k (Ω j) a b := by
  have he (X n) : distance (fun n => ∑ j ∈ s, w j * Ω j n) n (a X n) (b X n) =
      ∑ j ∈ s, w j * distance (Ω j) n (a X n) (b X n) := by
    unfold distance
    simp only [sum_mul, mul_assoc, mul_expect]
    exact expect_sum_comm _ _ _
  unfold err
  simp_rw [he]
  rw [I_sum u k s (fun j X n => w j * distance (Ω j) n (a X n) (b X n))
    (fun j hj => (bdd_const _).mul (bdd_distance (hb j hj) ha hc))]
  exact sum_congr rfl fun j hj => I_const_mul u k _ (bdd_distance (hb j hj) ha hc)

theorem err_scale (u : Cut) (k : ℕ) (c : ℝ) {W : ℕ → ℝ}
    (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    err u k (fun n => c * W n) a b = c * err u k W a b := by
  unfold err distance
  simp only [mul_assoc, ← mul_expect]
  exact I_const_mul u k c (bdd_distance hw ha hb)

end ArrayChowla.Rows
end
end

-- Chowla.Bins.Basic
/-! # Bounds on the prime mass of slots

The upper Chebyshev bound controls the mass of arbitrary disjoint bins.
In particular it applies to the last slot after conditioning on all
previous choices.
-/

noncomputable section
noncomputable section

open Finset ArrayChowla.Entropy

namespace ArrayChowla.Bins

/-- The bounds needed at one slot between the deterministic cutoffs. -/
structure Admissible (n : ℕ) (A Z : ℝ) (s : Slot) : Prop where
  lo : ∀ i, A ≤ (s.bin i).x
  hi : ∀ i, ∀ p ∈ (s.bin i).S, (p : ℝ) < Z
  narrow : ∀ i, ∀ p ∈ (s.bin i).S,
    (p : ℝ) ≤ (1 + 1/(n : ℝ)^2) * (s.bin i).x
  size : ∀ i, ((s.bin i).m : ℝ) ≤ (s.bin i).x
  cap : ∀ i, (s.bin i).cap ≤ 256 * (n : ℝ)^2 * Real.log (s.bin i).x

theorem sum_log_primes_le {X : ℝ} (hX : 0 ≤ X) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hu : ∀ p ∈ S, (p : ℝ) ≤ X) :
    ∑ p ∈ S, Real.log p ≤ 2 * X := by
  have hs : S ⊆ Nat.primesLE ⌊X⌋₊ := fun p h => Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff hX).mpr (hu p h), hp p h⟩
  have hθ : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hs fun p h _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le)
    _ = Chebyshev.theta X := by
      rw [Chebyshev.theta_eq_theta_coe_floor X, Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ _ := (Chebyshev.theta_le_log4_mul_x hX).trans (mul_le_mul_of_nonneg_right hθ hX)

/-- Logarithmic cost of publishing all residues of a selected bin. -/
theorem log_modulus_le (b : Bin) : Real.log b.q ≤ 4 * b.x := by
  have hx := b.x_pos
  unfold Bin.q Erase.modulus
  rw [Nat.cast_prod, Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (b.hp p h).ne_zero)]
  exact (sum_log_primes_le (X := 2*b.x) (by positivity) b.S b.hp b.hi).trans_eq (by ring)

/-- A multiplicative interval of width four allows for independent
rounding of the endpoints of the top prime range. -/
theorem mass_log_le (s : Slot) (I : Finset s.Label) {y : ℝ} (hy : 0 < y)
    (h : ∀ i ∈ I, y ≤ (s.bin i).x ∧ (s.bin i).x ≤ 4*y) :
    ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x ≤ 16 := by
  let T := I.biUnion (fun i => (s.bin i).S)
  have hp (p : ℕ) (ht : p ∈ T) : p.Prime := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
    exact (s.bin i).hp p hi
  have hu (p : ℕ) (ht : p ∈ T) : (p : ℝ) ≤ 8*y := by
    obtain ⟨i, hi, hp⟩ := mem_biUnion.mp ht
    linarith only [(s.bin i).hi p hp, (h i hi).2]
  apply le_of_mul_le_mul_left _ hy
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ T, Real.log p := by
      unfold T
      rw [sum_biUnion (fun i _ j _ hij => s.disj i j hij)]
      refine sum_le_sum fun i hi => ?_
      let b := s.bin i
      calc
        _ ≤ b.x * (b.mass * Real.log b.x) :=
          mul_le_mul_of_nonneg_right (h i hi).1
            (mul_nonneg b.mass_pos.le (Real.log_nonneg b.hx))
        _ = ∑ _p ∈ b.S, Real.log b.x := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, Bin.mass, mul_div_cancel₀ _ b.x_pos.ne']
          rfl
        _ ≤ ∑ p ∈ b.S, Real.log p :=
          sum_le_sum fun p hp => Real.log_le_log b.x_pos (b.lo p hp)
    _ ≤ _ := (sum_log_primes_le (X := 8*y) (by positivity) T hp hu).trans_eq (by ring)

theorem dyadic_mass_le (s : Slot) {y : ℝ} (hy : 1 < y) :
    (∑ i ∈ univ.filter (fun i => y ≤ (s.bin i).x ∧ (s.bin i).x < 2*y),
      (s.bin i).mass) ≤ 16 / Real.log y := by
  have hy0 := zero_lt_one.trans hy
  let I := univ.filter (fun i => y ≤ (s.bin i).x ∧ (s.bin i).x < 2*y)
  rw [le_div_iff₀ (Real.log_pos hy), sum_mul]
  refine le_trans ?_ (mass_log_le s I hy0 (fun i hi => ?_))
  · refine sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hy0 (mem_filter.mp hi).2.1)
      (s.bin i).mass_pos.le
  · obtain ⟨_, hu⟩ := (mem_filter.mp hi).2
    exact ⟨(mem_filter.mp hi).2.1, by linarith⟩

end ArrayChowla.Bins
end
end

-- Chowla.Bins.Dense
/-! # Extracting dense bins in a dyadic interval

Partition the dyadic interval into n² equal parts. Discard each part
with fewer than Y / (16 n² log Y) primes. The elementary dyadic lower
bound ensures enough primes remain, and the threshold gives the cap
required by the ascent. No prime count in a short interval is needed.
-/

noncomputable section
noncomputable section

open Finset ArrayChowla.Entropy ArrayChowla.Law
namespace ArrayChowla.Bins

/-- Conditions on a single bin in the slot construction. -/
structure Fits (n : ℕ) (A Z : ℝ) (b : Bin) : Prop where
  lo : A ≤ b.x
  hi : ∀ p ∈ b.S, (p : ℝ) < Z
  narrow : ∀ p ∈ b.S, (p : ℝ) ≤ (1 + 1/(n : ℝ)^2) * b.x
  cap : b.cap ≤ 256 * (n : ℝ)^2 * Real.log b.x

theorem Admissible.fits {n : ℕ} {A Z : ℝ} {s : Slot}
    (h : Admissible n A Z s) (i : s.Label) : Fits n A Z (s.bin i) :=
  ⟨h.lo i, h.hi i, h.narrow i, h.cap i⟩

/-- Reindex a disjoint family using the finite type required by a slot. -/
theorem pack {n : ℕ} {A Z : ℝ} {ι : Type} [Fintype ι] (b : ι → Bin)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).S (b j).S)
    (hf : ∀ i, Fits n A Z (b i)) (hm : 0 < ∑ i, (b i).mass) :
    ∃ s : Slot, s.V = ∑ i, (b i).mass ∧ Admissible n A Z s := by
  have hpos : 0 < Fintype.card ι := by
    by_contra! h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp at hm
  let e := (Fintype.equivFin ι).symm
  let s : Slot := ⟨Fintype.card ι, hpos, fun i => b (e i),
    fun i j hij => hd _ _ (e.injective.ne hij)⟩
  refine ⟨s, e.sum_comp (fun i => (b i).mass), ?_⟩
  refine ⟨fun i => (hf (e i)).lo, fun i => (hf (e i)).hi, fun i => (hf (e i)).narrow,
    fun i => ?_, fun i => (hf (e i)).cap⟩
  exact (div_le_one (s.bin i).x_pos).mp (s.bin i).mass_le_one

namespace Shell

/-- Conditions sufficient for a whole band of good bins. -/
structure Large (n Y : ℕ) : Prop where
  hn : 2 ≤ n
  hY : 200^4 ≤ Y
  hnY : 4096 * (n : ℝ)^4 ≤ Y

variable {n Y i p : ℕ}

/-- Subinterval index and lower endpoint. -/
def index (n Y p : ℕ) : ℕ := (p - Y) * n^2 / Y

def left (n Y i : ℕ) : ℝ := Y + (i : ℝ) * Y / (n : ℝ)^2

def piece (n Y i : ℕ) : Finset ℕ := (primes Y).filter fun p => index n Y p = i

def kept (n Y : ℕ) : Finset ℕ :=
  (range (n^2)).filter fun i =>
    (Y : ℝ) ≤ 16 * (n : ℝ)^2 * Real.log Y * (piece n Y i).card

variable (d : Large n Y)

theorem left_lo (n Y i : ℕ) : (Y : ℝ) ≤ left n Y i := by
  unfold left
  exact le_add_of_nonneg_right (by positivity)

theorem sub_band {p : ℕ} (hp : p ∈ piece n Y i) : Y ≤ p ∧ p < 2 * Y :=
  (mem_primes.mp (mem_filter.mp hp).1).1

theorem prime (p : ℕ) (hp : p ∈ piece n Y i) : p.Prime :=
  (mem_primes.mp (mem_filter.mp hp).1).2

include d in
theorem pos : 0 < (Y : ℝ) := by
  exact_mod_cast (show 0 < Y from (by have := d.hY; omega))

include d in
theorem npos : 0 < (n : ℝ) := by
  exact_mod_cast (show 0 < n from (by have := d.hn; omega))

include d in
theorem log_lower : 8 ≤ Real.log Y := by
  have hY : (2 : ℝ)^16 ≤ Y := by
    exact_mod_cast (show 2^16 ≤ Y by have := d.hY; omega)
  have h := Real.log_le_log (by positivity) hY
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

include d in
theorem index_lt (hp : p ∈ primes Y) : index n Y p < n^2 := by
  obtain ⟨h₁,h₂⟩ := (mem_primes.mp hp).1
  have hy := d.hY
  have hn := d.hn
  rw [index, Nat.div_lt_iff_lt_mul (by omega), mul_comm (n^2)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)

include d in
theorem piece_range (hp : p ∈ piece n Y i) :
    left n Y i ≤ p ∧ (p : ℝ) ≤ (1 + 1/(n : ℝ)^2) * left n Y i := by
  have hY : 0 < Y := by have := d.hY; omega
  have hn := npos d
  have hpr := (sub_band hp).1
  have hi := (mem_filter.mp hp).2
  have hlow : i * Y ≤ (p-Y) * n^2 := by
    rw [← hi]
    exact Nat.div_mul_le_self _ _
  have hupp : (p-Y) * n^2 < (i+1) * Y := by
    rw [← Nat.div_lt_iff_lt_mul hY, ← hi]
    exact Nat.lt_succ_self _
  have hlow' : (i : ℝ) * Y ≤ ((p : ℝ)-Y) * (n : ℝ)^2 := by
    rw [← Nat.cast_sub hpr]
    exact_mod_cast hlow
  have hupp' : ((p : ℝ)-Y) * (n : ℝ)^2 < (i+1 : ℝ) * Y := by
    rw [← Nat.cast_sub hpr]
    exact_mod_cast hupp
  constructor
  · unfold left
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    exact hlow'
  · have h : (p : ℝ) ≤ left n Y i + (Y : ℝ)/(n : ℝ)^2 := by
      unfold left
      rw [add_assoc, ← add_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      linarith only [hupp']
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact h.trans (add_le_add_right (div_le_div_of_nonneg_right (left_lo n Y i) (by positivity)) _)

include d in
theorem large_threshold : 32 * (n : ℝ)^2 * Real.log Y ≤ Y := by
  have hy := pos d
  have hlog : Real.log Y ≤ 2 * Real.sqrt Y := by
    have h := Real.log_le_self (Real.sqrt_nonneg (Y : ℝ))
    rw [Real.log_sqrt hy.le] at h
    linarith
  have hroot : 64 * (n : ℝ)^2 ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    linarith only [d.hnY]
  calc
    _ ≤ 32 * (n : ℝ)^2 * (2 * Real.sqrt Y) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (64 * (n : ℝ)^2) * Real.sqrt Y := by ring
    _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = _ := Real.mul_self_sqrt hy.le

include d in
theorem piece_large (hi : i ∈ kept n Y) : 2 ≤ (piece n Y i).card := by
  have hn := npos d
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have h : (2 : ℝ) ≤ (piece n Y i).card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * (n : ℝ)^2 * Real.log Y)
    linarith only [large_threshold d, (mem_filter.mp hi).2]
  exact_mod_cast h

include d in
theorem piece_small (i : ℕ) : ∑ p ∈ piece n Y i, (p : ℝ)⁻¹ ≤ 1/2 := by
  have hy := pos d
  have hc : ((piece n Y i).card : ℝ) * Real.log Y ≤ 2 * (2 * (Y : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (fun p hp => Real.log_le_log hy
      (Nat.cast_le.mpr (sub_band hp).1))) (sum_log_primes_le (by positivity) _ prime ?_)
    intro p hp
    exact_mod_cast (sub_band hp).2.le
  have hcount : ((piece n Y i).card : ℝ) ≤ Y / 2 := by
    linarith only [hc, mul_le_mul_of_nonneg_left (log_lower d) (Nat.cast_nonneg (piece n Y i).card)]
  calc
    _ ≤ ∑ _p ∈ piece n Y i, (Y : ℝ)⁻¹ :=
      sum_le_sum fun p hp => by
        simpa only [one_div] using one_div_le_one_div_of_le hy (Nat.cast_le.mpr (sub_band hp).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hy]
      linarith only [hcount]

/-- Each retained part defines one actual bin. -/
def bin (d : Large n Y) (i : ↥(kept n Y)) : Bin where
  x := left n Y i.val
  S := piece n Y i.val
  hx := le_trans (by exact_mod_cast (show 1 ≤ Y by have := d.hY; omega)) (left_lo n Y _)
  hm := piece_large d i.property
  hp := prime
  lo p hp := (piece_range d hp).1
  hi p hp := by
    have h : (p : ℝ) ≤ 2 * Y := by exact_mod_cast (sub_band hp).2.le
    exact h.trans (mul_le_mul_of_nonneg_left (left_lo n Y _) (by norm_num))
  small := piece_small d _

theorem bin_hi (i : ↥(kept n Y)) : (bin d i).x ≤ 2 * (Y : ℝ) := by
  obtain ⟨p, hp⟩ := card_pos.mp (bin d i).m_pos
  exact ((bin d i).lo p hp).trans (by exact_mod_cast (sub_band hp).2.le)

theorem bin_fits (i : ↥(kept n Y)) : Fits n (Y : ℝ) (2*Y) (bin d i) := by
  refine ⟨left_lo _ _ _, fun p hp => ?_, fun p hp => (piece_range d hp).2, ?_⟩
  · exact_mod_cast (sub_band hp).2
  · rw [Bin.cap, div_le_iff₀ (show 0 < ((bin d i).m : ℝ) by exact_mod_cast (bin d i).m_pos)]
    have h := (mem_filter.mp i.property).2
    change (Y : ℝ) ≤ 16 * (n : ℝ)^2 * Real.log Y * (bin d i).m at h
    have hlog : Real.log Y ≤ Real.log (bin d i).x := Real.log_le_log (pos d) (left_lo n Y _)
    have hinc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (show 0 ≤ 16 * (n : ℝ)^2 by positivity))
      (Nat.cast_nonneg (bin d i).m)
    linarith only [bin_hi d i, h, hinc]

theorem bin_disjoint (i j : ↥(kept n Y)) (hne : i ≠ j) :
    Disjoint (bin d i).S (bin d j).S := by
  refine disjoint_left.mpr fun p hi hj => hne (Subtype.ext ?_)
  exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2

include d in
theorem kept_count :
    (Y : ℝ) ≤ 16 * Real.log Y * (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) := by
  let T : ℝ := 16 * (n : ℝ)^2 * Real.log Y
  have htotal : (primes Y).card = ∑ i ∈ range (n^2), (piece n Y i).card :=
    card_eq_sum_card_fiberwise (s := primes Y) (f := index n Y) (t := range (n^2))
      fun _ hp => mem_range.mpr (index_lt d hp)
  have hfull : ((primes Y).card : ℝ) =
      ∑ i ∈ range (n^2), ((piece n Y i).card : ℝ) := by exact_mod_cast htotal
  have hus : T * (primes Y).card ≤
      T * (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) + (n : ℝ)^2 * Y := by
    rw [hfull, kept, sum_filter, mul_sum, mul_sum]
    have hy : (n : ℝ)^2 * Y = ∑ _i ∈ range (n^2), (Y : ℝ) := by
      rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_pow]
    rw [hy, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · next h =>
      rw [mul_zero, zero_add]
      exact (not_le.mp h).le
  have hn := npos d
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  unfold T at hus
  linarith only [hus, mul_le_mul_of_nonneg_left (Sieve.prime_count d.hY)
    (show (0 : ℝ) ≤ (n : ℝ)^2 by positivity)]

theorem mass_lower :
    1 / (32 * Real.log Y) ≤ ∑ i : ↥(kept n Y), (bin d i).mass := by
  have hy := pos d
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have hcount : (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) ≤
      2 * (Y : ℝ) * (∑ i : ↥(kept n Y), (bin d i).mass) := by
    rw [← sum_coe_sort, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_right (bin_hi d i) (bin d i).mass_pos.le
    rw [Bin.mass, mul_div_cancel₀ _ (bin d i).x_pos.ne'] at h
    exact h
  rw [div_le_iff₀ (by positivity : 0 < 32 * Real.log Y)]
  apply le_of_mul_le_mul_left _ hy
  linarith only [kept_count d, mul_le_mul_of_nonneg_left hcount hl.le]

include d in
theorem exists_slot :
    ∃ s : Slot, 1 / (32 * Real.log Y) ≤ s.V ∧ Admissible n (Y : ℝ) (2*Y) s := by
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have h := mass_lower d
  obtain ⟨s, hs, hf⟩ := pack (bin d) (bin_disjoint d) (bin_fits d)
    (lt_of_lt_of_le (by positivity) h)
  exact ⟨s, h.trans_eq hs.symm, hf⟩

end Shell
end ArrayChowla.Bins
end
end

-- Chowla.Bins.Existence
/-! # Slots of prescribed mass with deterministic cutoffs

Accumulate dyadic bands. The increments of the double logarithm
telescope, so the upper cutoff can be fixed before any bin is chosen.
-/

noncomputable section
noncomputable section

open Finset ArrayChowla.Entropy
namespace ArrayChowla.Bins

variable {n Y : ℕ} {A B Z v : ℝ} {s t : Slot}

theorem Admissible.weaken {a z : ℝ} (h : Admissible n A Z s)
    (ha : a ≤ A) (hz : Z ≤ z) : Admissible n a z s :=
  ⟨fun i => ha.trans (h.lo i), fun i p hp => (h.hi i p hp).trans_le hz,
    h.narrow, h.size, h.cap⟩

theorem Admissible.disjoint (hs : Admissible n A B s) (ht : Admissible n B Z t)
    (i : s.Label) (j : t.Label) : Disjoint (s.bin i).S (t.bin j).S :=
  disjoint_left.mpr fun p hp hq =>
    (hs.hi i p hp).not_ge ((ht.lo j).trans ((t.bin j).lo p hq))

theorem Admissible.append (hs : Admissible n A B s) (ht : Admissible n B Z t)
    (hab : A ≤ B) (hbz : B ≤ Z) :
    ∃ u : Slot, u.V = s.V + t.V ∧ Admissible n A Z u := by
  let b : s.Label ⊕ t.Label → Bin := Sum.elim s.bin t.bin
  have hd (i j : s.Label ⊕ t.Label) (hne : i ≠ j) : Disjoint (b i).S (b j).S := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact s.disj i j (fun e => hne (congrArg _ e))
      | inr j => exact hs.disjoint ht i j
    | inr i =>
      cases j with
      | inl j => exact (hs.disjoint ht j i).symm
      | inr j => exact t.disj i j (fun e => hne (congrArg _ e))
  have hf (i : s.Label ⊕ t.Label) : Fits n A Z (b i) := by
    cases i with
    | inl i => exact (hs.weaken le_rfl hbz).fits i
    | inr i => exact (ht.weaken hab le_rfl).fits i
  have he : (∑ i, (b i).mass) = s.V + t.V := by
    rw [Fintype.sum_sum_type]
    rfl
  obtain ⟨u,hu,hf⟩ := pack b hd hf (he.symm ▸ add_pos s.V_pos t.V_pos)
  exact ⟨u,hu.trans he,hf⟩

/-- Stop accumulating bins once the requested mass is reached. -/
theorem Admissible.trim (hs : Admissible n A Z s) (hv : 0 < v) (h : v ≤ s.V) :
    ∃ t : Slot, v ≤ t.V ∧ t.V ≤ v + 1 ∧ Admissible n A Z t := by
  have aux (I : Finset s.Label) (hI : v ≤ ∑ i ∈ I, (s.bin i).mass) :
      ∃ J : Finset s.Label, v ≤ ∑ i ∈ J, (s.bin i).mass ∧
        (∑ i ∈ J, (s.bin i).mass) ≤ v + 1 := by
    induction I using Finset.induction_on with
    | empty => rw [sum_empty] at hI; exact (hv.not_ge hI).elim
    | @insert i I hi ih =>
      by_cases h' : v ≤ ∑ j ∈ I, (s.bin j).mass
      · exact ih h'
      refine ⟨insert i I, hI, ?_⟩
      rw [sum_insert hi]
      linarith only [h', (s.bin i).mass_le_one]
  obtain ⟨J,hlo,hhi⟩ := aux univ h
  let b : ↥J → Bin := fun i => s.bin i.val
  have he : (∑ i, (b i).mass) = ∑ i ∈ J, (s.bin i).mass :=
    sum_coe_sort J (fun i => (s.bin i).mass)
  obtain ⟨t,ht,hf⟩ := pack b
    (fun i j h => s.disj _ _ fun he => h (Subtype.ext he)) (fun i => hs.fits i.val)
    (hv.trans_le (hlo.trans_eq he.symm))
  rw [← he, ← ht] at hlo hhi
  exact ⟨t,hlo,hhi,hf⟩

private theorem log_increment (d : Shell.Large n Y) :
    Real.log (Real.log (2 * (Y : ℝ))) - Real.log (Real.log Y) ≤
      32 * (1 / (32 * Real.log Y)) := by
  have hY := Shell.pos d
  have hlog : 0 < Real.log Y := by linarith only [Shell.log_lower d]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.log_mul (by norm_num) hY.ne', ← Real.log_div (by positivity) hlog.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Total mass on consecutive complete dyadic bands. -/
theorem accumulated (d : Shell.Large n Y) (k : ℕ) :
    ∃ s : Slot, Real.log (Real.log ((Y : ℝ) * 2^(k+1))) - Real.log (Real.log Y) ≤
      32 * s.V ∧ Admissible n Y ((Y : ℝ) * 2^(k+1)) s := by
  induction k with
  | zero =>
    obtain ⟨s,hm,hs⟩ := Shell.exists_slot d
    rw [pow_one, mul_comm (Y : ℝ)]
    exact ⟨s,(log_increment d).trans (mul_le_mul_of_nonneg_left hm (by norm_num)),hs⟩
  | succ k ih =>
    obtain ⟨s,hms,hs⟩ := ih
    let D := Y * 2^(k+1)
    have hYD : Y ≤ D := Nat.le_mul_of_pos_right _ (by positivity)
    have hYD' : (Y : ℝ) ≤ D := by exact_mod_cast hYD
    have hD : (D : ℝ) = (Y : ℝ) * 2^(k+1) := by unfold D; push_cast; rfl
    have d' : Shell.Large n D := ⟨d.hn,d.hY.trans hYD,d.hnY.trans hYD'⟩
    obtain ⟨t,hmt,ht⟩ := Shell.exists_slot d'
    rw [← hD] at hms hs
    obtain ⟨u,hu,hf⟩ := hs.append ht hYD' (by linarith only [Shell.pos d'])
    have he : (Y : ℝ) * 2^(k+1+1) = 2 * (D : ℝ) := by
      rw [pow_succ _ (k+1), ← mul_assoc, ← hD, mul_comm]
    rw [he]
    refine ⟨u,?_,hf⟩
    rw [hu]
    linarith only [hms, hmt, log_increment d']

private theorem ceiling_cost (hA : 200^4 ≤ A) (hv : 1 ≤ v) :
    2 * (⌈A⌉₊ : ℝ) ^ Real.exp (32*v) ≤ A ^ Real.exp (34*v) := by
  have hA0 : 0 < A := by linarith
  have hA2 : 2 ≤ A := by linarith
  have hB0 : 0 < (⌈A⌉₊ : ℝ) := hA0.trans_le (Nat.le_ceil A)
  have hB : (⌈A⌉₊ : ℝ) ≤ A^2 := by
    nlinarith only [hA2, Nat.ceil_lt_add_one hA0.le]
  have hlB := Real.log_le_log hB0 hB
  rw [Real.log_pow, Nat.cast_ofNat] at hlB
  have hlA : 0 < Real.log A := Real.log_pos (by linarith)
  have he1 : 1 ≤ Real.exp (32*v) := Real.one_le_exp (by linarith)
  have he2 : 3 ≤ Real.exp (2*v) := by linarith only [hv, Real.add_one_le_exp (2*v)]
  rw [Real.le_rpow_iff_log_le (by positivity) hA0,
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow hB0,
    show 34*v = 32*v + 2*v by ring, Real.exp_add]
  calc
    _ ≤ Real.exp (32*v) * Real.log A + Real.exp (32*v) * (2 * Real.log A) :=
      (add_le_add) ((Real.log_le_log (by norm_num) hA2).trans
        (le_mul_of_one_le_left hlA.le he1))
        (mul_le_mul_of_nonneg_left hlB (Real.exp_pos _).le)
    _ = Real.exp (32*v) * 3 * Real.log A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le) hlA.le

/-- Construct a slot of prescribed mass. All primes lie below the indicated
deterministic cutoff, and every bin has a narrow range and a small cap. -/
theorem exists_slot_bounded (hn : 2 ≤ n) (hA : 200^4 ≤ A)
    (hnA : 4096 * (n : ℝ)^4 ≤ A) (hv : 1 ≤ v) :
    ∃ s : Slot, v ≤ s.V ∧ s.V ≤ v+1 ∧ Admissible n A (A ^ Real.exp (34*v)) s := by
  let B := ⌈A⌉₊
  have hAB : A ≤ B := Nat.le_ceil _
  have hB : 200^4 ≤ B := by exact_mod_cast hA.trans hAB
  have d : Shell.Large n B := ⟨hn,hB,hnA.trans hAB⟩
  have hB0 := Shell.pos d
  have hB1 : 1 ≤ (B : ℝ) := by linarith
  have hlog : 0 < Real.log B := by linarith only [Shell.log_lower d]
  let T := (B : ℝ) ^ Real.exp (32*v)
  have hBT : (B : ℝ) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB1
      (Real.one_le_exp (by linarith : 0 ≤ 32*v))
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hB0).mpr hBT)
    (by norm_num : (1 : ℝ) < 2)
  have hlo : T ≤ (B : ℝ) * 2^(k+1) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hB0).mp hk').le
  have hhi : (B : ℝ) * 2^(k+1) ≤ A ^ Real.exp (34*v) := by
    apply le_trans _ (ceiling_cost hA hv)
    calc
      _ = 2 * (2^k * (B : ℝ)) := by rw [pow_succ]; ring
      _ ≤ 2 * T := mul_le_mul_of_nonneg_left ((le_div_iff₀ hB0).mp hk) (by norm_num)
  obtain ⟨s,hm,hs⟩ := accumulated d k
  have hlogT : Real.log T = Real.exp (32*v) * Real.log B := Real.log_rpow hB0 _
  have hT : 0 < Real.log T := hlogT.symm ▸ mul_pos (Real.exp_pos _) hlog
  have hmax := Real.log_le_log hT (Real.log_le_log (hB0.trans_le hBT) hlo)
  rw [hlogT, Real.log_mul (Real.exp_pos _).ne' hlog.ne', Real.log_exp] at hmax
  exact (hs.weaken hAB hhi).trim (by linarith only [hv]) (by linarith only [hm,hmax])

theorem exists_slot (hn : 2 ≤ n) (hA : 200^4 ≤ A)
    (hnA : 4096 * (n : ℝ)^4 ≤ A) (hv : 1 ≤ v) :
    ∃ s : Slot, v ≤ s.V ∧ Admissible n A (A ^ Real.exp (34*v)) s := by
  obtain ⟨s,hlo,_,hs⟩ := exists_slot_bounded hn hA hnA hv
  exact ⟨s,hlo,hs⟩

end ArrayChowla.Bins
end
end

-- Chowla.Bins.Atom
/-! # Conditional atom of the final prime

Keep all earlier choices fixed. If a prime belongs to the top band,
the last bin endpoint is confined to an interval of multiplicative
width four. This works for dyadic rounding and for integer rounding.
-/

noncomputable section
noncomputable section

open Finset ArrayChowla.Entropy ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Bins

private theorem one_band {P p : ℕ} {x : ℝ} (hP : 200^4 ≤ P)
    (hPx : (P : ℝ) ≤ x^2) (hp : p ∈ primes P) :
    (𝔼 q ∈ primes P, if q = p then (1 : ℝ) else 0) * p ≤ 32 * Real.log x := by
  have hP0 : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hc : 0 < ((primes P).card : ℝ) :=
    by exact_mod_cast (card_pos.mpr ⟨p,hp⟩)
  have hlog := Real.log_le_log hP0 hPx
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hp' : (p : ℝ) < 2 * P := by exact_mod_cast (mem_primes.mp hp).1.2
  rw [expect_eq_sum_div_card, sum_ite_eq', ite_eq_left hp, div_mul_eq_mul_div,
    one_mul, div_le_iff₀ hc]
  linarith only [hp', Sieve.prime_count hP, mul_le_mul_of_nonneg_right hlog hc.le]

/-- The unconditional atom after choosing the last bin and then a uniform
prime in the resulting top band is at most 512 divided by p times V. -/
theorem top_prime_atom (s : Slot) (P : s.Label → ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hx : ∀ i, (200 : ℝ)^4 * 2 ≤ (s.bin i).x ∧ X ≤ (s.bin i).x)
    (hP : ∀ i, (P i : ℝ) ≤ X * (s.bin i).x ∧ X * (s.bin i).x < 2 * (P i : ℝ))
    (p : ℕ) :
    (∑ i, s.prior i * (𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0)) * p ≤
      512 / s.V := by
  have hV := s.V_pos
  by_cases h0 : p = 0
  · rw [h0, Nat.cast_zero, mul_zero]
    positivity
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let I := univ.filter (fun i => p ∈ primes (P i))
  have hmass : ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x ≤ 16 := by
    refine mass_log_le s I (y := (p : ℝ) / (2*X)) (by positivity) fun i hi => ?_
    obtain ⟨hlo,hhi⟩ := (mem_primes.mp (mem_filter.mp hi).2).1
    have hlo' : (P i : ℝ) ≤ p := by exact_mod_cast hlo
    have hhi' : (p : ℝ) < 2 * P i := by exact_mod_cast hhi
    constructor
    · rw [div_le_iff₀ (by positivity : 0 < 2*X)]
      linarith only [hhi', (hP i).1]
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2*X)]
      linarith only [hlo', (hP i).2]
  let f (i : s.Label) := 𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0
  have hz (i : s.Label) (hi : i ∉ I) : f i = 0 := by
    have h : p ∉ primes (P i) := fun hp => hi (mem_filter.mpr ⟨mem_univ _, hp⟩)
    simp [f, expect_eq_sum_div_card, h]
  change (∑ i, s.prior i * f i) * p ≤ 512 / s.V
  rw [← sum_subset (subset_univ I) (fun i _ hi => by rw [hz i hi, mul_zero])]
  rw [le_div_iff₀ hV, sum_mul, sum_mul]
  calc
    _ ≤ ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x * 32 := by
      refine sum_le_sum fun i hi => ?_
      have hx0 := (s.bin i).x_pos
      have hsize : 200^4 ≤ P i := by
        have h : (200 : ℝ)^4 ≤ P i := by
          linarith only [(hx i).1, (hP i).2, mul_le_mul_of_nonneg_right hX hx0.le]
        exact_mod_cast h
      have hsq : (P i : ℝ) ≤ (s.bin i).x^2 :=
        (hP i).1.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (hx i).2 hx0.le)
      have hb := one_band hsize hsq (mem_filter.mp hi).2
      calc
        _ = (s.bin i).mass * (f i * p) := by
          rw [Slot.prior]
          field_simp
        _ ≤ (s.bin i).mass * (32 * Real.log (s.bin i).x) :=
          mul_le_mul_of_nonneg_left hb (s.bin i).mass_pos.le
        _ = _ := by ring
    _ ≤ _ := by rw [← sum_mul]; linarith only [hmass]

end ArrayChowla.Bins
end
end

-- Chowla.Entropy.BandMean
/-! # Weighted mixtures of top prime bands -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Entropy.Haar

variable {ι : Type*} [Fintype ι]

/-- The atom of a prime in the mixture of uniform prime bands. -/
def atom (w : ι → ℝ) (P : ι → ℕ) (p : ℕ) : ℝ :=
  ∑ i, w i * (𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0)

theorem atom_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (P : ι → ℕ) (p : ℕ) :
    0 ≤ atom w P p :=
  sum_nonneg fun i _ => mul_nonneg (hw i)
    (expect_nonneg fun q _ => by split <;> norm_num)

theorem atom_sum {T : Finset ℕ} (w : ι → ℝ) {P : ι → ℕ}
    (hT : ∀ i, primes (P i) ⊆ T) (f : ℕ → ℝ) :
    (∑ p : T, atom w P p.val * f p.val) = ∑ i, w i * (𝔼 q ∈ primes (P i), f q) := by
  rw [sum_coe_sort T (fun p => atom w P p * f p)]
  simp only [atom, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [expect_mul, ite_mul, one_mul, zero_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun q hq => ?_
  simp [hT i hq]

/-- Erasure of the top mark follows from a bound on mixture atoms. -/
theorem variance_bands {M : ℕ} [NeZero M] {P : ι → ℕ}
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hne : ∀ i, (primes (P i)).Nonempty)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {δ : ℝ} (hδ : ∀ p, atom w P p * p ≤ δ) :
    mean M (fun z => ((∑ i, w i * markMean (P i) 0 z) - 1)^2) ≤ δ := by
  let T := univ.biUnion (fun i => primes (P i))
  have hT (i : ι) : primes (P i) ⊆ T := fun _ hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩
  have hsum : ∑ p : T, atom w P p.val = 1 := by
    simpa only [mul_one, expect_const (hne _), hn] using atom_sum w hT (fun _ => 1)
  have hp (p : ℕ) (h : p ∈ T) : Nat.Prime p := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact (mem_primes.mp hi).2
  have hdiv (p : ℕ) (h : p ∈ T) : p ∣ M := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact hd i p hi
  have he (z : ℕ) : ∑ i, w i * markMean (P i) 0 z =
      ∑ p : T, atom w P p.val * Erase.mark p.val z :=
    (atom_sum w hT (fun p => Erase.mark p z)).symm
  simp only [he]
  exact variance_primes M hp hdiv (fun p => atom_nonneg hw P p.val) hsum
    (fun p => hδ p.val)

/-- Earlier bins may affect the scale in an arbitrary way within the
stated factor-two window. -/
theorem variance_last {M : ℕ} [NeZero M] (s : Slot) (P : ι × s.Label → ℕ)
    (X : ι → ℝ) (hX : ∀ j, 1 ≤ X j)
    (hx : ∀ j i, (200 : ℝ)^4 * 2 ≤ (s.bin i).x ∧ X j ≤ (s.bin i).x)
    (hP : ∀ j i, (P (j,i) : ℝ) ≤ X j * (s.bin i).x ∧
      X j * (s.bin i).x < 2 * (P (j,i) : ℝ))
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hne : ∀ i, (primes (P i)).Nonempty)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    mean M (fun z => ((∑ i, (w i.1 * s.prior i.2) * markMean (P i) 0 z) - 1)^2)
      ≤ 512 / s.V := by
  refine variance_bands hd hne (fun i => mul_nonneg (hw i.1) (s.prior_nonneg i.2)) ?_ ?_
  · simp only [Fintype.sum_prod_type, ← mul_sum, s.prior_sum, mul_one, hn]
  intro p
  simp only [atom, Fintype.sum_prod_type, mul_assoc, ← mul_sum]
  rw [sum_mul]
  apply le_trans _ (show (∑ j, w j * (512 / s.V)) ≤ 512 / s.V by rw [← sum_mul, hn, one_mul])
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Bins.top_prime_atom s (fun i => P (j,i)) (hX j) (hx j) (hP j) p) (hw j)

end ArrayChowla.Entropy.Haar
end
end
