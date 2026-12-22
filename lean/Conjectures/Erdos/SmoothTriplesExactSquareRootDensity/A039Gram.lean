import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A007Gram
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A024Levels

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Gram.Harmonic
/-! # Four simultaneous removals on harmonic windows

Use one weight function dominated by the reciprocal masses for both
families. Uniform norm bounds on all finite windows avoid any assumptions
about summability outside the lower levels.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace ArrayChowla.Gram
open Levels Levels.Band Levels.Harmonic

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {f a b : Word} {X Y ε δ : ℝ} {h k : ℕ}

structure Bands (s : Finset ι) (P : ι → Finset ℕ) (w : ι → ℝ) : Prop where
  prime : ∀ i ∈ s, ∀ p ∈ P i, Nat.Prime p
  nonempty : ∀ i ∈ s, (P i).Nonempty
  small : ∀ i ∈ s, mass (P i) ≤ 1
  disjoint : Set.PairwiseDisjoint (↑s) P
  weight : ∀ i ∈ s, w i ≤ mass (P i)

/-- The real centered mark. -/
def gap (R : Finset ℕ) (n : ℕ) : ℝ := mark R n - 1

def timesGap (R : Finset ℕ) (a : Word) : Word := fun n => a n * gap R n

/-- Off-diagonal harmonic estimate for products of two tests. -/
def OffDiagonal (W : Waves) (X : ℝ) (h : ℕ) (R T : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ a b : Word, InWindow X 4 a → InWindow X 4 b →
    W.Aligned h 1 a → W.Aligned h 1 b →
    ‖ip (fun n => ((gap R n * gap T n : ℝ) : ℂ))
      (fun n => b n * conj (a n))‖ ≤ δ

/-- A complete common window for all the tests. -/
def window (X : ℝ) : Finset ℕ :=
  (Iic ⌈X*16⌉₊).filter (fun n => X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16)

lemma mem_window {n : ℕ} : n ∈ window X ↔ X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16 := by
  rw [window, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_Iic.mpr (by exact_mod_cast h.2.trans (Nat.le_ceil _)), h⟩⟩

lemma window_bound (hx : 0 < X) : Window (window X) 256 where
  positive := by
    intro n hn
    have hl := (mem_window.mp hn).1
    by_contra! h
    have : n = 0 := Nat.eq_zero_of_le_zero h
    simp [this] at hl
    exact hx.not_ge hl
  ratio := by
    intro n hn m hm
    have hr : (n:ℝ) ≤ 256*m := by linarith [(mem_window.mp hn).2,(mem_window.mp hm).1]
    exact_mod_cast hr

lemma on_window (ha : InWindow X 4 a) (n : ℕ) (hn : n ∉ window X) : a n = 0 := by
  by_contra h
  apply hn
  rw [mem_window]
  have hh := ha n h
  norm_num at hh
  exact hh

lemma mark_nonneg (R : Finset ℕ) (n : ℕ) : 0 ≤ mark R n := by
  have hm : 0 ≤ mass R := sum_nonneg fun p _ => by positivity
  exact mul_nonneg (inv_nonneg.mpr hm) (sum_nonneg fun p _ => by split <;> norm_num)

/-- The diagonal estimate costs at most three times the elementary
multiplicative diameter bound. -/
lemma gap_square {S R : Finset ℕ} (hS : Window S 256) (hp : ∀ p ∈ R, Nat.Prime p)
    (hr : R.Nonempty) (hb : mass R ≤ 1) :
    mass R * (∑ n ∈ S, gap R n ^ 2 / (n:ℝ)) ≤ 768 := by
  have hm := mass_pos hp hr
  have hu := hS.second_moment hp
  have hh := hS.harmonic
  norm_num at hu hh
  simp only [← one_div] at hh
  calc
    _ ≤ mass R * ∑ n ∈ S, (mark R n ^ 2 / (n:ℝ) + 1 / (n:ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) hm.le
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        (by unfold gap; linarith only [mark_nonneg R n]) (Nat.cast_nonneg _)
    _ ≤ mass R * ((mass R)⁻¹ ^ 2 * (256 * mass R * mass R + 256 * mass R) + 256) := by
      rw [sum_add_distrib]
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hh) hm.le
    _ = 512 * mass R + 256 := by field_simp; ring
    _ ≤ 768 := by linarith

def harmonicWeight (n : ℕ) : ℝ := (n:ℝ)⁻¹

lemma harmonic_nonneg (n : ℕ) : 0 ≤ harmonicWeight n := inv_nonneg.mpr (Nat.cast_nonneg _)

lemma pair_timesGap (R : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) harmonicWeight f (timesGap R a) =
      ip (fun n => f n * ((mark R n:ℂ)-1)) a := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,gap,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sub, Complex.ofReal_one, map_mul,map_sub,map_one,Complex.conj_ofReal]
  ring

lemma pair_two_gaps (R T : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) harmonicWeight (timesGap R a) (timesGap T b) =
      ip (fun n => ((gap R n * gap T n : ℝ) : ℂ)) (fun n => b n * conj (a n)) := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

lemma diagonal {R : Finset ℕ} {v : ℝ} (hx : 0 < X) (hh : 0 < h)
    (hp : ∀ p ∈ R, Nat.Prime p) (hr : R.Nonempty) (hb : mass R ≤ 1)
    (hv : v ≤ mass R) (ha : W.Aligned h 1 a) :
    v * ‖pair (window X) harmonicWeight (timesGap R a) (timesGap R a)‖ ≤ 768 := by
  apply le_trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  rw [norm_pair_self (fun n _ => harmonic_nonneg n)]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (mass_pos hp hr).le)
    (gap_square (window_bound hx) hp hr hb)
  intro n _
  rw [harmonicWeight, ← div_eq_inv_mul, timesGap, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha.bound hh n)))
    (Nat.cast_nonneg _)

def Valid (W : Waves) (R : Finset ℕ) (X : ℝ) (h : ℕ) (v : Word) : Prop :=
  ∃ a, InWindow X 4 a ∧ W.Aligned h 1 a ∧ v = timesGap R a

lemma witness (W : Waves) (R : Finset ℕ) (X ε : ℝ) (h : ℕ) (f : Word) :
    ∃ v, Valid W R X h v ∧
      (¬Removes W f R X h ε → ε ≤ ‖pair (window X) harmonicWeight f v‖) := by
  by_cases hr : Removes W f R X h ε
  · exact ⟨timesGap R 0, ⟨0, fun n hn => (hn rfl).elim,
      (Waves.Aligned.zero W h).mono zero_le_one,rfl⟩, fun h => (h hr).elim⟩
  · unfold Removes at hr
    push Not at hr
    obtain ⟨a,k,hk,hw,ha,hfail⟩ := hr
    have hk' : 0 < k := zero_lt_one.trans_le hk
    have hs := ha.scale (inv_nonneg.mpr hk'.le)
    rw [inv_mul_cancel₀ hk'.ne'] at hs
    refine ⟨timesGap R (k⁻¹ • a), ⟨_,hw.scale _,hs,rfl⟩, fun _ => ?_⟩
    rw [pair_timesGap R (hw.scale _), ip_real_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hk'.le), le_inv_mul_iff₀ hk']
    exact hfail.le

/-- Control the exceptional bands for one level and one family. -/
theorem harmonic_control (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (hx : 0 < X) (hh : 0 < h)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (P i) (P j) δ) :
    Control s w ε (100 * (768 + δ * ∑ i ∈ s, w i)) (fun i => Removes W f (P i) X h ε) := by
  refine control_of_pair (Valid := fun i => Valid W (P i) X h)
    (f := f) (S := window X) hw hδ (by norm_num) (by norm_num)
    (fun n _ => harmonic_nonneg n) ?_ ?_ ?_ (fun i _ => witness W (P i) X ε h f)
  · simpa only [harmonicWeight, ← div_eq_inv_mul] using hf _ (window_bound hx)
  · rintro i hi _ ⟨a,_,ha,rfl⟩
    exact diagonal hx hh (hp.prime i hi) (hp.nonempty i hi) (hp.small i hi) (hp.weight i hi) ha
  · rintro i hi j hj hne _ _ ⟨a,wa,ha,rfl⟩ ⟨b,wb,hb,rfl⟩
    rw [pair_two_gaps _ _ wa]
    exact ho i hi j hj hne a b wa wb ha hb

/-- Four estimates with a single index. No comparison factor between
the two masses is needed after taking a common lower weight. -/
theorem four_of_offdiag (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hx : 0 < X) (hh : 0 < h) (hy : 0 < Y) (hk : 0 < k)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w) (hq : Bands s Q w)
    (opx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (P i) (P j) δ)
    (oqx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (Q i) (Q j) δ)
    (opy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Y k (P i) (P j) δ)
    (oqy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Y k (Q i) (Q j) δ)
    (hb : 4 * (100 * (768 + δ * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, Removes W f (P i) X h ε ∧ Removes W f (Q i) X h ε ∧
      Removes W f (P i) Y k ε ∧ Removes W f (Q i) Y k ε :=
  select_four hw he (harmonic_control hw hδ hx hh hf hp opx)
    (harmonic_control hw hδ hx hh hf hq oqx)
    (harmonic_control hw hδ hy hk hf hp opy) (harmonic_control hw hδ hy hk hf hq oqy) hb

end ArrayChowla.Gram
end
end

-- Chowla.Gram.Product
/-! # Products of aligned tests

Pass to the closed convex hull twice. No enlargement of a dictionary
to one for arbitrary convex combinations is required.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace ArrayChowla.Gram
open Levels Levels.Harmonic

variable {W V : Waves} {a b : Word} {H : ℕ}

/-- The ordering agrees with the off-diagonal pairing. -/
def product (a b : Word) : Word := fun n => b n * conj (a n)

lemma product_cut (a b : Word) (l r : ℕ) :
    cut l r (product a b) = product (cut l r a) (cut l r b) := by
  funext n
  simp only [cut,product]
  split <;> simp

/-- Atom set generated by two independent choices of wave. -/
def products (W : Waves) : Waves where
  atoms := {x | ∃ a ∈ W.atoms, ∃ b ∈ W.atoms, x = product a b}
  zero := ⟨0,W.zero,0,W.zero, by funext n; simp [product]⟩
  rotate := by
    rintro _ z hz ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,z • b,W.rotate z hz hb, by funext n; simp [product,mul_assoc]⟩
  neg := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,-b,W.neg hb, by funext n; simp [product]⟩
  restrict := by
    rintro _ l r ⟨a,ha,b,hb,rfl⟩
    exact ⟨cut l r a,W.restrict _ _ ha,cut l r b,W.restrict _ _ hb,product_cut ..⟩
  dilate_mem := by
    rintro _ p hp ⟨a,ha,b,hb,rfl⟩
    exact ⟨dilate p a,W.dilate_mem hp ha,dilate p b,W.dilate_mem hp hb,rfl⟩
  bound := by
    rintro _ ⟨a,ha,b,hb,rfl⟩ n
    rw [product,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (W.bound hb n)).trans (W.bound ha n)

private lemma hull_lift (T : Word → Word) (hc : Continuous T)
    (hlin : ∀ (s t : ℝ) (x y : Word), T (s • x + t • y) = s • T x + t • T y)
    (hm : ∀ x ∈ W.atoms, T x ∈ V.hull) (ha : a ∈ W.hull) :
    T a ∈ V.hull := by
  have hs : W.atoms ⊆ T ⁻¹' V.hull := fun x hx => hm x hx
  have hv : Convex ℝ (T ⁻¹' V.hull) := by
    intro x hx y hy s t h₁ h₂ h₃
    change T _ ∈ V.hull
    rw [hlin]
    exact convex_closedConvexHull hx hy h₁ h₂ h₃
  exact closedConvexHull_min hs hv (isClosed_closedConvexHull.preimage hc) ha

lemma product_hull (ha : a ∈ W.hull) (hb : b ∈ W.hull) :
    product a b ∈ (products W).hull := by
  refine hull_lift (fun x => product x b) ?_ ?_ ?_ ha
  · apply continuous_pi
    intro n
    unfold product
    fun_prop
  · intro s t x y
    funext n
    simp only [product, Pi.add_apply, Pi.smul_apply, Complex.real_smul, map_add,
      map_mul,Complex.conj_ofReal]
    ring
  intro x hx
  refine hull_lift (product x) ?_ ?_ ?_ hb
  · apply continuous_pi
    intro n
    unfold product
    fun_prop
  · intro s t y z
    funext n
    simp only [product, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    ring
  exact fun y hy => Waves.mem_hull ⟨x,hx,y,hy,rfl⟩

lemma product_aligned (ha : W.Aligned H 1 a) (hb : W.Aligned H 1 b) :
    (products W).Aligned H 1 (product a b) where
  nonneg := zero_le_one
  at_zero := by simp [product,hb.at_zero]
  read := by
    intro i
    obtain ⟨x,hx,he⟩ := ha.read i
    obtain ⟨y,hy,hf⟩ := hb.read i
    rw [product_cut,he,hf,one_smul,one_smul]
    exact ⟨_,product_hull hx hy,(one_smul ℝ _).symm⟩

lemma product_window {X r : ℝ} (ha : InWindow X r a) (b : Word) :
    InWindow X r (product a b) := by
  intro n hn
  apply ha n
  intro hz
  exact hn (by simp [product,hz])

/-- A dictionary of approximants in relative coordinates for all starts.
A point outside the block never enters the hypotheses. -/
structure Net (W : Waves) (H : ℕ) (D : Finset Word) (ρ : ℝ) : Prop where
  nonempty : D.Nonempty
  nonneg : 0 ≤ ρ
  bound : ∀ d ∈ D, ∀ v ∈ range H, ‖d v‖ ≤ 1
  approx : ∀ z : ℕ, ∀ a ∈ W.atoms, ∃ d ∈ D, ∀ v ∈ range H, ‖a (z+v) - d v‖ ≤ ρ

/-- Pairwise products lose at most a factor two in mesh and square
the number of words. -/
theorem Net.products {D : Finset Word} {ρ : ℝ} (hn : Net W H D ρ) :
    ∃ E : Finset Word, E.card ≤ D.card^2 ∧ Net (Gram.products W) H E (2*ρ) := by
  classical
  let E := (D ×ˢ D).image (fun x => product x.1 x.2)
  refine ⟨E, card_image_le.trans (by rw [card_product,sq]), ?_⟩
  refine ⟨(hn.nonempty.product hn.nonempty).image _,by have := hn.nonneg; positivity,?_,?_⟩
  · intro d hd v hv
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    simp only [product, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn.bound b hb v hv)).trans (hn.bound a ha v hv)
  · rintro z _ ⟨a,ha,b,hb,rfl⟩
    obtain ⟨x,hx,ex⟩ := hn.approx z a ha
    obtain ⟨y,hy,ey⟩ := hn.approx z b hb
    refine ⟨product x y, mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,?_⟩
    intro v hv
    have he : product a b (z+v) - product x y v =
        (b (z+v)-y v)*conj (a (z+v)) + y v * conj (a (z+v)-x v) := by
      rw [product,product,map_sub]
      ring
    rw [he,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (W.bound ha _)).trans (ey v hv)
    · rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hn.bound y hy v hv)).trans (ex v hv)

end ArrayChowla.Gram
end
end
