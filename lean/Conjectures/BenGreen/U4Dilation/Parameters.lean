import Conjectures.BenGreen.U4Dilation.Slice
import Conjectures.BenGreen.U4Dilation.Extension

namespace GreenDilation
noncomputable section
open Finset
open scoped Pointwise Classical

/-- The elementary parameter K controls density and doubling. The second
parameter P also pays for a logarithmic number of doubling digits. -/
structure Large (p : ℕ) (K P : ℝ) : Prop where
  primeBound : 5 ≤ p
  two : 2 ≤ K
  le : K ≤ P
  p_le : (p : ℝ) ≤ P
  digits : K ^ steps p ≤ P
  cutoff : Real.exp (K^60) ≤ (p : ℝ)

variable {p : ℕ} {K P : ℝ}

lemma Large.twoP (h : Large p K P) : 2 ≤ P := h.two.trans h.le

lemma Large.one (h : Large p K P) : 1 ≤ P := le_trans (by norm_num) h.twoP

lemma Large.pos (h : Large p K P) : 0 < P := zero_lt_one.trans_le h.one

lemma base_pow (hk : 2 ≤ K) {m n : ℕ} (h : m ≤ n) : K ^ m ≤ K ^ n :=
  pow_le_pow_right₀ (by linarith : 1 ≤ K) h

lemma base_le (hk : 2 ≤ K) {m : ℕ} (hm : 1 ≤ m) : K ≤ K ^ m :=
  (pow_one K).symm.trans_le (base_pow hk hm)

lemma two_pow_le (hk : 2 ≤ K) (m : ℕ) : (2:ℝ)^m ≤ K^m :=
  pow_le_pow_left₀ (by norm_num) hk m

private lemma exp_power {x y : ℝ} (h : x ≤ y) :
    x ≤ Real.exp y := h.trans (by linarith [Real.add_one_le_exp y])

private lemma height_exp (hK : 2 ≤ K) {k : ℕ} (hk : (k : ℝ) ≤ K^13) :
    (height k : ℝ) ≤ Real.exp (K^28) := by
  have h0 : 0 ≤ K := by linarith
  have hb : (4 : ℝ) ≤ K^2 := by nlinarith
  calc
    _ ≤ (k:ℝ)^k * 4^k := by
      exact_mod_cast Nat.mul_le_mul_right (4^k) (Nat.factorial_le_pow k)
    _ = ((k : ℝ) * 4)^k := (mul_pow _ _ _).symm
    _ ≤ (Real.exp (K^15))^k := by
      apply pow_le_pow_left₀ (by positivity)
      apply exp_power
      exact (mul_le_mul hk hb (by norm_num) (by positivity)).trans_eq (by ring)
    _ ≤ Real.exp (K^28) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ K ^ 15)).trans_eq (by ring)

private lemma box_exp (hK : 2 ≤ K) {k : ℕ} (hk : (k : ℝ) ≤ K^13) :
    (boxSize k : ℝ) ≤ Real.exp (K^42) := by
  have h0 : 0 ≤ K := by linarith
  have hb : (5 : ℝ) ≤ K^28 := by
    exact le_trans (by norm_num : (5:ℝ) ≤ 2^3) ((two_pow_le hK 3).trans (base_pow hK (by decide)))
  have h1 : 1 ≤ Real.exp (K^28) := Real.one_le_exp (by positivity)
  have h2 : 4 * (height k : ℝ) + 1 ≤ Real.exp (K^29) := by
    calc
      _ ≤ 5 * Real.exp (K^28) := by linarith [height_exp hK hk]
      _ ≤ Real.exp (K^28) * Real.exp (K^28) :=
        mul_le_mul_of_nonneg_right (exp_power hb) (by positivity)
      _ ≤ Real.exp (K^29) := by
        rw [← Real.exp_add, Real.exp_le_exp, show 29 = 28+1 by rfl, pow_succ K 28]
        nlinarith only [mul_le_mul_of_nonneg_left hK (show 0 ≤ K^28 by positivity)]
  unfold boxSize
  push_cast
  refine (pow_le_pow_left₀ (by positivity) h2 k).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ K ^ 29)).trans_eq (by ring)

theorem Large.sizes (h : Large p K P) {k : ℕ} (hk : (k : ℝ) ≤ K^13) :
    height k < p ∧ 4 * (K * (boxSize k : ℝ)) ^ 2 ≤ p ∧
      (k:ℝ) ^ steps p ≤ P ^ 13 := by
  have hK := h.two
  have h0 : 0 ≤ K := by linarith
  have hb : (4 : ℝ) ≤ K^42 :=
    le_trans (by norm_num : (4:ℝ) ≤ 2^2) ((two_pow_le hK 2).trans (base_pow hK (by decide)))
  have ht : K * (boxSize k : ℝ) ≤ Real.exp (K^42) * Real.exp (K^42) :=
    mul_le_mul (exp_power (base_le hK (by decide))) (box_exp hK hk) (by positivity) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have hh : K^28 < K^60 := pow_lt_pow_right₀ (by linarith : 1 < K) (by decide)
    exact_mod_cast (height_exp hK hk).trans_lt ((Real.exp_lt_exp.mpr hh).trans_le h.cutoff)
  · refine (mul_le_mul (exp_power hb) (pow_le_pow_left₀ (by positivity) ht 2)
        (by positivity) (by positivity)).trans (le_trans ?_ h.cutoff)
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have h5 : 5 ≤ K^18 :=
      le_trans (by norm_num : (5:ℝ) ≤ 2^3) ((two_pow_le hK 3).trans (base_pow hK (by decide)))
    calc
      _ = 5 * K^42 := by norm_num; ring
      _ ≤ K^18 * K^42 := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = K^60 := by ring
  · refine (pow_le_pow_left₀ (by positivity) hk (steps p)).trans ?_
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h.digits _

variable {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y]

structure Chunk (K : ℝ) (S : Finset X) (f : X → Y) : Prop where
  ne : S.Nonempty
  size : (Fintype.card X : ℝ) ≤ K * S.card
  diff : ((pairs S f - pairs S f).card : ℝ) ≤ K * S.card

lemma Chunk.mono {S : Finset X} {f : X → Y} (h : Chunk K S f) (hkp : K ≤ P) : Chunk P S f :=
  ⟨h.ne, h.size.trans (by gcongr), h.diff.trans (by gcongr)⟩

variable [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]

theorem chunk_slice (h : Large p K P) {S : Finset X} {f : X → Y} (hs : Chunk K S f) :
    ∃ (U : Submodule (ZMod p) X) (L : X →ₗ[ZMod p] Y) (a : X) (b : Y) (D : Finset U),
      (Fintype.card X : ℝ) ≤ P^13 * Fintype.card U ∧
      (Fintype.card U : ℝ) ≤ P * D.card ∧ D.Nonempty ∧
      2 * (((D.card : ℝ) / Fintype.card U)⁻¹ - 1)^2 ≤ (p : ℝ) - 1 ∧
      ∀ x ∈ D, a + (x : X) ∈ S ∧ f (a + x) = L (a+x) + b := by
  obtain ⟨g, B, hf, hb, hk⟩ := extend_graph S f hs.ne h.two hs.size hs.diff
  obtain ⟨hh, hq, hd⟩ := h.sizes hk
  obtain ⟨U, L, a, b, D, hu, hD, he⟩ := affine_slice g B hb hh S hs.ne
  have hK := h.two
  have h0 : 0 < K := by linarith
  have hp : (5:ℝ) ≤ p := by exact_mod_cast h.primeBound
  have hN : (0:ℝ) < Fintype.card X := by positivity
  have hM : (0:ℝ) < Fintype.card U := by positivity
  have hr : (Fintype.card U : ℝ) ≤ (K * (boxSize B.card : ℝ)) * D.card := by
    apply le_of_mul_le_mul_left _ hN
    calc
      _ ≤ K * S.card * (Fintype.card U : ℝ) := mul_le_mul_of_nonneg_right hs.size hM.le
      _ = K * ((S.card : ℝ) * Fintype.card U) := by ring
      _ ≤ K * (Fintype.card X * ((boxSize B.card : ℝ) * D.card)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hD) h0.le
      _ = _ := by ring
  have hbP : K * boxSize B.card ≤ P := by
    refine le_trans ?_ h.p_le
    nlinarith [sq_nonneg (K * boxSize B.card - 1)]
  have hc := hr.trans (mul_le_mul_of_nonneg_right hbP (Nat.cast_nonneg _))
  have hne : D.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, mul_zero] at hc
    exact hM.not_ge hc
  refine ⟨U, L, a, b, D, ?_, hc, hne, ?_, ?_⟩
  · rw [mul_comm]
    exact (show (Fintype.card X : ℝ) ≤ (Fintype.card U : ℝ) * (B.card : ℝ) ^ steps p by
      exact_mod_cast hu).trans (mul_le_mul_of_nonneg_left hd hM.le)
  · have hd0 : (0:ℝ) < D.card := Nat.cast_pos.mpr hne.card_pos
    rw [inv_div]
    have h1 : (1 : ℝ) ≤ Fintype.card U / (D.card : ℝ) :=
      (one_le_div hd0).mpr (Nat.cast_le.mpr (card_le_univ _))
    have h2 := (div_le_iff₀ hd0).mpr hr
    have h3 := pow_le_pow_left₀ (sub_nonneg.mpr h1) ((sub_le_self _ zero_le_one).trans h2) 2
    linarith
  · intro x hx
    obtain ⟨ht, hL⟩ := he x hx
    exact ⟨ht, (hf _ ht).symm.trans hL⟩

end
end GreenDilation
