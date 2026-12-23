import Mathlib
import Conjectures.Goldbach.ZpFactorGap

namespace MixedPower
open Finset

noncomputable section

def alt (i : Fin 3 → ℕ) (a b c : ℝ) : ℝ :=
  a^i 0 * b^i 1 * c^i 2 - a^i 0 * b^i 2 * c^i 1 -
  a^i 1 * b^i 0 * c^i 2 + a^i 1 * b^i 2 * c^i 0 +
  a^i 2 * b^i 0 * c^i 1 - a^i 2 * b^i 1 * c^i 0

lemma flipL (i : Fin 3 → ℕ) (a b c : ℝ) : alt i b a c = -alt i a b c := by
  unfold alt
  ring

lemma flipR (i : Fin 3 → ℕ) (a b c : ℝ) : alt i a c b = -alt i a b c := by
  unfold alt
  ring

lemma sorted_alt {i : Fin 3 → ℕ} (hi : StrictMono i) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) : 0 ≤ alt i a b c := by
  rcases hab.eq_or_lt with rfl | hab
  · linarith only [flipL i a a c]
  rcases hbc.eq_or_lt with rfl | hbc
  · linarith only [flipR i a b b]
  have hi1 := hi (show (0:Fin 3) < 1 by decide)
  have hi2 := hi (show (1:Fin 3) < 2 by decide)
  let r := i 1 - i 0
  let s := i 2 - i 0
  have hr : 0 < r := by omega
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hrs : (r:ℝ) ≤ s := by exact_mod_cast (show r ≤ s by omega)
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have hpow (u : ℝ) (hu : 0 ≤ u) : (u^r)^((s:ℝ)/r) = u^s := by
    rw [← Real.rpow_natCast_mul hu, mul_div_cancel₀ _ hr'.ne', Real.rpow_natCast]
  have hv := (convexOn_rpow ((one_le_div hr').mpr hrs)).secant_mono_aux1
    (Set.mem_Ici.mpr (pow_nonneg ha r)) (Set.mem_Ici.mpr (pow_nonneg hc r))
    (pow_lt_pow_left₀ hab ha hr.ne') (pow_lt_pow_left₀ hbc hb hr.ne')
  rw [hpow a ha, hpow b hb, hpow c hc] at hv
  have h1 : i 1 = i 0 + r := by omega
  have h2 : i 2 = i 0 + s := by omega
  calc
    0 ≤ (a^i 0 * b^i 0 * c^i 0) *
        ((c^r - b^r)*a^s + (b^r - a^r)*c^s - (c^r - a^r)*b^s) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hv)
    _ = alt i a b c := by
      simp only [alt, h1, h2, pow_add]
      ring

lemma paired {i j : Fin 3 → ℕ} (hi : StrictMono i) (hj : StrictMono j)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ alt i a b c * alt j a b c := by
  have L (x y z : ℝ) : alt i x y z * alt j x y z = alt i y x z * alt j y x z := by
    rw [flipL i x y z, flipL j x y z, neg_mul_neg]
  have R (x y z : ℝ) : alt i x y z * alt j x y z = alt i x z y * alt j x z y := by
    rw [flipR i x y z, flipR j x y z, neg_mul_neg]
  have h {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
      0 ≤ alt i x y z * alt j x y z :=
    mul_nonneg (sorted_alt hi hx hxy hyz) (sorted_alt hj hx hxy hyz)
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact h ha hab hbc
    · rw [R]
      rcases le_total a c with hac | hca
      · exact h ha hac hcb
      · rw [L]
        exact h hc hca hab
  · rw [L]
    rcases le_total a c with hac | hca
    · exact h hb hba hac
    · rw [R]
      rcases le_total b c with hbc | hcb
      · exact h hb hbc hca
      · rw [L]
        exact h hc hcb hba

def tri (A : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, f a b c

lemma triL (A : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    tri A (fun a b c => f b a c) = tri A f := by
  unfold tri
  rw [sum_comm]

lemma triR (A : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    tri A (fun a b c => f a c b) = tri A f := by
  unfold tri
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

lemma triple (A : Finset ℕ) (f g h : ℕ → ℝ) :
    (∑ a ∈ A, f a) * (∑ b ∈ A, g b) * (∑ c ∈ A, h c) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, f a * g b * h c := by
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum A g (f a), sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]

def term (x w : ℕ → ℝ) (i j : Fin 3 → ℕ) (a b c : ℕ) :=
  w a*w b*w c * alt j (x a) (x b) (x c) * ((x a)^i 0 * (x b)^i 1 * (x c)^i 2)

lemma determinant (A : Finset ℕ) (x w : ℕ → ℝ) (i j : Fin 3 → ℕ) :
    (Matrix.of (fun a b : Fin 3 => ∑ m ∈ A, w m * (x m)^(i a + j b))).det =
      tri A (term x w i j) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, triple, ← sum_sub_distrib, ← sum_add_distrib, tri]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [term, alt, pow_add]
  ring

lemma symm_tri (A : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    tri A (fun a b c =>
      f a b c + f a c b + f b a c + f b c a + f c a b + f c b a) =
      6 * tri A f := by
  have h1 := triR A f
  have h2 := triL A f
  have h3 := (triL A (fun a b c => f a c b)).trans h1
  have h4 := (triR A (fun a b c => f b a c)).trans h2
  have h5 := (triR A (fun a b c => f b c a)).trans h3
  simp only [tri, sum_add_distrib] at *
  linarith only [h1, h2, h3, h4, h5]

lemma term_six (x w : ℕ → ℝ) (i j : Fin 3 → ℕ) (a b c : ℕ) :
    let f := term x w i j
    f a b c + f a c b + f b a c + f b c a + f c a b + f c b a =
      w a*w b*w c * (alt i (x a) (x b) (x c) * alt j (x a) (x b) (x c)) := by
  dsimp only [term]
  rw [flipR j (x c) (x a) (x b), flipL j (x a) (x c) (x b),
      flipR j (x b) (x a) (x c), flipL j (x a) (x b) (x c),
      flipR j (x a) (x b) (x c)]
  generalize alt j (x a) (x b) (x c) = t
  unfold alt
  ring

lemma positive (A : Finset ℕ) (x w : ℕ → ℝ) (i j : Fin 3 → ℕ)
    (hi : StrictMono i) (hj : StrictMono j)
    (hx : ∀ m ∈ A, 0 ≤ x m) (hw : ∀ m ∈ A, 0 ≤ w m) :
    0 ≤ (Matrix.of (fun a b : Fin 3 => ∑ m ∈ A, w m * (x m)^(i a + j b))).det := by
  rw [determinant]
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 6)
  rw [← symm_tri]
  unfold tri
  refine sum_nonneg fun a ha => sum_nonneg fun b hb => sum_nonneg fun c hc => ?_
  refine le_of_le_of_eq ?_ (term_six x w i j a b c).symm
  exact mul_nonneg (mul_nonneg (mul_nonneg (hw a ha) (hw b hb)) (hw c hc))
    (paired hi hj (hx a ha) (hx b hb) (hx c hc))

end
end MixedPower

open MixedPower Finset

theorem Conjectures.Goldbach.ExplorepAMixedMinors : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let D := fun k : ℕ => ∑ m ∈ A, (1-2*x m)*(x m)^k
    B = ∅ → ∀ i j : Fin 3 → ℕ, StrictMono i → StrictMono j → 0 ≤ (Matrix.of (fun a b : Fin 3 => D (i a + j b))).det) := by
  classical
  intro N hN _hE A x B D hB i j hi hj
  have hx (m : ℕ) (hm : m ∈ A) : 0 < x m ∧ x m ≤ 1/2 := by
    have ht := (mem_filter.mp hm).2.1
    have hnp : ¬ m.Prime := by
      intro hp
      have : m ∈ B := mem_filter.mpr ⟨hm, hp⟩
      rw [hB] at this
      exact notMem_empty _ this
    have hs := (Conjectures.Goldbach.ZpFactorGap m (by omega)).2 hnp
    exact ⟨hs.1, hs.2.1⟩
  refine MixedPower.positive A x (fun m => 1-2*x m) i j hi hj
    (fun m hm => (hx m hm).1.le) ?_
  intro m hm
  linarith only [(hx m hm).2]
