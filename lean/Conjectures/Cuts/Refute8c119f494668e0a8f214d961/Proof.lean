import Mathlib
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionPrimeNumberTheorem

-- SPDX-License-Identifier: Apache-2.0
/- Original formalization for Erdős 1210. The main construction is adapted
from Ke Yu, Admissible tuples of diameter less than k log k,
Hexagon 2612.05276v1, https://hexagonmath.org/2612.05276v1.
Companion publication https://doi.org/10.5281/zenodo.25472547.
This proof uses the published paper, with an elementary geometric-series
bound and a smaller saving sufficient to make the signed sum diverge.
We translate the resulting sets by CRT to obtain terminal windows. -/

/- 1. Average over the nonzero classes of each small prime -/

namespace WindowPacking
open Filter Topology Real

/-- Fraction retained when the omitted class is drawn from the nonzero classes. -/
noncomputable def ratio (p d : ℕ) : ℝ :=
  if p ∣ d then 1 else 1 - 1 / ((p : ℝ) - 1)

noncomputable def weight (P : Finset ℕ) (d : ℕ) : ℝ := ∏ p ∈ P, ratio p d

theorem ratio_nonneg {p : ℕ} (hp : p.Prime) (d : ℕ) : 0 ≤ ratio p d := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold ratio
  split
  · exact zero_le_one
  · apply sub_nonneg.mpr
    rw [div_le_iff₀ (by linarith : (0:ℝ) < p - 1)]
    linarith

theorem weight_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (d : ℕ) :
    0 ≤ weight P d :=
  Finset.prod_nonneg (fun p hp => ratio_nonneg (hP p hp) d)

theorem weight_mul {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {a : ℕ}
    (ha : ∀ p ∈ P, ¬ p ∣ a) (d : ℕ) : weight P (a * d) = weight P d := by
  apply Finset.prod_congr rfl
  intro p hp
  simp only [ratio, (hP p hp).dvd_mul, ha p hp, false_or]

theorem single_average {p : ℕ} (hp : p.Prime) (i : ℕ) (W : ℝ) :
    let R := (Finset.range p).erase 0
    (∑ r ∈ R, if i % p ≠ r then W else 0) = (R.card : ℝ) * (ratio p i * W) := by
  intro R
  have hr : (R.card : ℝ) = p - 1 := by
    rw [show R = _ from rfl, Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos),
      Finset.card_range, Nat.cast_sub (show 1 ≤ p from hp.pos), Nat.cast_one]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [← Finset.sum_filter, Finset.filter_ne, Finset.sum_const, nsmul_eq_mul]
  unfold ratio
  by_cases hd : p ∣ i
  · have hn : i % p ∉ R := by
      rw [Nat.mod_eq_zero_of_dvd hd]
      exact Finset.notMem_erase _ _
    rw [ite_eq_left hd, Finset.erase_eq_of_notMem hn, one_mul]
  · have hn : i % p ∈ R := Finset.mem_erase.mpr
      ⟨fun h => hd (Nat.dvd_of_mod_eq_zero h), Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
    rw [ite_eq_right hd, Finset.card_erase_of_mem hn, Nat.cast_sub (Finset.card_pos.mpr ⟨_, hn⟩),
      Nat.cast_one, hr]
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    field_simp

theorem select_residue {p : ℕ} (hp : p.Prime) (A : Finset ℕ) (W : ℕ → ℝ) :
    ∃ r : ℕ, r < p ∧ (∑ i ∈ A, ratio p i * W i) ≤
      ∑ i ∈ A.filter (fun i => i % p ≠ r), W i := by
  classical
  let R := (Finset.range p).erase 0
  have hr : R.Nonempty := ⟨1, Finset.mem_erase.mpr
    ⟨one_ne_zero, Finset.mem_range.mpr hp.one_lt⟩⟩
  let f : ℕ → ℝ := fun r => ∑ i ∈ A, if i % p ≠ r then W i else 0
  have av : (∑ r ∈ R, f r) = ∑ _r ∈ R, ∑ i ∈ A, ratio p i * W i := by
    unfold f
    rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => single_average hp i (W i))
  by_contra! h
  refine (lt_irrefl _ (lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty hr
    (f := f) (g := fun _ => ∑ i ∈ A, ratio p i * W i) ?_) av.symm))
  intro r hr'
  have hb := h r (Finset.mem_range.mp (Finset.mem_erase.mp hr').2)
  rw [Finset.sum_filter] at hb
  exact hb

/-- Deterministic averaging, one prime at a time. -/
theorem thin (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (A : Finset ℕ) :
    ∃ B : Finset ℕ, B ⊆ A ∧ (∑ i ∈ A, weight P i) ≤ (B.card : ℝ) ∧
      ∀ p ∈ P, ∃ r : ℕ, ∀ i ∈ B, ¬ i ≡ r [MOD p] := by
  classical
  induction P using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨A, Finset.Subset.refl _, ?_, by simp⟩
    simp [weight]
  | @insert p P hnot ih =>
    have hprime := hp p (Finset.mem_insert_self p P)
    obtain ⟨r, hr, hsum⟩ := select_residue hprime A (weight P)
    obtain ⟨B, hBA, hb, hg⟩ := ih (fun l hl => hp l (Finset.mem_insert_of_mem hl))
      (A.filter (fun i => i % p ≠ r))
    refine ⟨B, hBA.trans (Finset.filter_subset _ _), ?_, ?_⟩
    · refine le_trans ?_ (hsum.trans hb)
      simp only [weight, Finset.prod_insert hnot, le_refl]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · refine ⟨r, ?_⟩
        intro i hi heq
        exact (Finset.mem_filter.mp (hBA hi)).2 (Eq.trans heq (Nat.mod_eq_of_lt hr))
      · exact hg q hq'

end WindowPacking

/- 2. Count smooth parts by adjoining powers of a new prime -/

namespace WindowPacking
open Filter Topology Real

def Smooth (P : Finset ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ q : ℕ, q.Prime → q ∣ d → q ∈ P

theorem smooth_one (P : Finset ℕ) : Smooth P 1 := by
  refine ⟨one_pos, ?_⟩
  intro q hq hd
  exact (hq.not_dvd_one hd).elim

theorem Smooth.mul_pow {P : Finset ℕ} {d p : ℕ} (hd : Smooth P d)
    (hp : p.Prime) (j : ℕ) : Smooth (insert p P) (p ^ j * d) := by
  refine ⟨mul_pos (pow_pos hp.pos _) hd.1, ?_⟩
  intro q hq hq'
  rcases hq.dvd_mul.mp hq' with hl | hr
  · exact Finset.mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow hl)))
  · exact Finset.mem_insert_of_mem (hd.2 q hq hr)

/-- Bound for every finite selection of products. -/
def Major (P : Finset ℕ) (f : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ D : Finset ℕ, (∀ d ∈ D, Smooth P d) → (∑ d ∈ D, weight P d * f d) ≤ B

noncomputable def extend (p N : ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  (1 - 1 / ((p : ℝ) - 1)) * f d +
    ∑ j ∈ Finset.range N, f (p ^ (j+1) * d)

theorem extend_vanish {N p : ℕ} {f : ℕ → ℝ} (hp : p.Prime)
    (hf : ∀ d > N, f d = 0) (d : ℕ) (hd : N < d) : extend p N f d = 0 := by
  unfold extend
  rw [hf d hd, mul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  exact hf _ (hd.trans_le (Nat.le_mul_of_pos_left d (pow_pos hp.pos _)))

theorem separate_power {p i j d e : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d)
    (eq : p ^ i * d = p ^ j * e) : j ≤ i := by
  by_contra! hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from hij)
  rw [add_right_comm i 1 k, pow_succ, pow_add, mul_assoc, mul_assoc] at eq
  have h := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) eq
  exact hd (h.symm ▸ (dvd_mul_of_dvd_right (dvd_mul_right p e) (p^k)))

theorem unique_power {p i j d e : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) (he : ¬ p ∣ e)
    (eq : p ^ i * d = p ^ j * e) : d = e ∧ i = j := by
  have h : i = j := le_antisymm (separate_power hp he eq.symm) (separate_power hp hd eq)
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) eq, rfl⟩

theorem weight_extend {P : Finset ℕ} {d p : ℕ} (hp : p.Prime) (hn : p ∉ P)
    (hP : ∀ q ∈ P, Nat.Prime q) (hd : Smooth P d) (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (N+1), weight (insert p P) (p^j*d) * f (p^j*d)) =
      weight P d * extend p N f d := by
  have h0 : ¬p ∣ d := fun h => hn (hd.2 p hp h)
  rw [Finset.sum_range_succ', add_comm, extend, mul_add, Finset.mul_sum]
  congr 1
  · rw [pow_zero, one_mul]
    simp only [weight, Finset.prod_insert hn, ratio, h0, ite_false]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    have hq : ∀ q ∈ P, ¬ q ∣ p ^ (j+1) := by
      intro q hmem hdv
      have h := hP q hmem
      exact hn (((Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow hdv)) ▸ hmem)
    have hdiv : p ∣ p ^ (j+1) * d :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _
    have he : weight (insert p P) (p ^ (j+1) * d) = weight P d := by
      rw [show weight (insert p P) (p ^ (j+1) * d) =
        ratio p (p ^ (j+1) * d) * weight P (p ^ (j+1) * d) from Finset.prod_insert hn,
        weight_mul hP hq, ratio, ite_eq_left hdiv, one_mul]
    rw [he]

theorem Major.extend {P : Finset ℕ} {p : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (h : Major (insert p P) f B) (hp : p.Prime) (hn : p ∉ P)
    (hP : ∀ q ∈ P, Nat.Prime q) (N : ℕ) : Major P (extend p N f) B := by
  classical
  intro D hD
  let U := D ×ˢ Finset.range (N+1)
  let a : ℕ × ℕ → ℕ := fun z => p ^ z.2 * z.1
  have hu : ∀ z ∈ U, Smooth P z.1 := fun z hz => hD _ (Finset.mem_product.mp hz).1
  have hinj : Set.InjOn a (U : Set (ℕ × ℕ)) := by
    intro z hz w hw hzw
    have h1 := hu z hz
    have h2 := hu w hw
    exact Prod.ext_iff.mpr (unique_power (i := z.2) (j := w.2) (d := z.1) (e := w.1)
      hp (fun hv => hn (h1.2 p hp hv)) (fun hv => hn (h2.2 p hp hv)) hzw)
  have hsm : ∀ t ∈ U.image a, Smooth (insert p P) t := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    exact (hu z hz).mul_pow hp _
  have hsum := h _ hsm
  rw [Finset.sum_image hinj] at hsum
  unfold U at hsum
  rw [Finset.sum_product] at hsum
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hsum
  intro d hd
  exact (weight_extend hp hn hP (hD d hd) N f).symm

end WindowPacking

/- 3. A geometric series controls the truncation error -/

namespace WindowPacking
open Filter Topology Real

/-- The exponential error in the counting estimate survives insertion
of a prime, with a controlled multiplicative cost. -/
theorem exp_increment {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1/4) :
    exp w ≤ 4/3 ∧ exp w - 1 ≤ 2 * w := by
  have h := Real.add_one_le_exp (-w)
  rw [Real.exp_neg, le_inv_comm₀ (by linarith) (exp_pos _)] at h
  have h' : exp w * (-w + 1) ≤ 1 := by
    rw [← one_div] at h
    exact (le_div_iff₀ (by linarith : 0 < -w + 1)).mp h
  have h'' : exp w ≤ 4/3 := by
    nlinarith [mul_le_mul_of_nonneg_left hu (exp_pos w).le]
  exact ⟨h'', by nlinarith [mul_le_mul_of_nonneg_right h'' hw]⟩

theorem tilt_factor {x w : ℝ} (hx : 2 ≤ x) (hw : 0 ≤ w) (hu : w ≤ 1/4) :
    exp w < x ∧
    1 - 1 / (x - 1) + exp w / (x - exp w) ≤ exp (12 * w / x) := by
  obtain ⟨he, hinc⟩ := exp_increment hw hu
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hxE : 0 < x - exp w := by linarith
  have hprod : x / 2 * (x / 3) ≤ (x - 1) * (x - exp w) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) hx1.le
  refine ⟨by linarith, le_trans ?_ (add_one_le_exp _)⟩
  calc
    _ = x * (exp w - 1) / ((x - 1) * (x - exp w)) + 1 := by field_simp; ring
    _ ≤ x * (2 * w) / (x / 2 * (x / 3)) + 1 := by
      gcongr
    _ = _ := by field_simp; ring

theorem power_sum {x y : ℝ} (hy : 0 < y) (hx : y < x) :
    HasSum (fun j : ℕ => (y/x)^(j+1)) (y / (x-y)) := by
  have hx0 := hy.trans hx
  have h := (hasSum_geometric_of_lt_one (div_pos hy hx0).le
    ((div_lt_one hx0).mpr hx)).mul_right (y/x)
  have he : (1-y/x)⁻¹ * (y/x) = y/(x-y) := by
    rw [one_sub_div hx0.ne']
    field_simp
  rw [he] at h
  exact h.congr_fun (fun j => pow_succ _ j)

def Potential (f : ℕ → ℝ) (C L A s : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → C + L * log d - A * exp (s * log d) ≤ (d:ℝ) * f d

theorem lower_power {f : ℕ → ℝ} {C L A s : ℝ} (hpot : Potential f C L A s)
    (hL : 0 ≤ L) {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (j : ℕ) :
    (1 / (p:ℝ)) ^ (j+1) * (C + L * log d + L * log p) -
      (exp (s * log p) / (p:ℝ)) ^ (j+1) * (A * exp (s * log d)) ≤
    (d:ℝ) * f (p ^ (j+1) * d) := by
  have hpr : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hg := hpot (p ^ (j+1) * d) (mul_pos (pow_pos hp.pos _) hd)
  rw [Nat.cast_mul, Nat.cast_pow, log_mul (pow_pos hp0 _).ne' hd0.ne',
    log_pow, mul_add s, mul_left_comm s, exp_add, exp_nat_mul] at hg
  have h1 : C + L * log d + L * log p ≤ C + L * (↑(j+1) * log p + log d) := by
    have hj : (1:ℝ) ≤ (↑(j+1) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hl := (Real.log_pos hpr).le
    have : L * log p ≤ L * (↑(j+1) * log p) := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hl hj) hL
    linarith
  rw [div_pow, div_pow, one_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← sub_div]
  apply (div_le_iff₀ (pow_pos hp0 _)).mpr
  refine le_trans (sub_le_sub_right h1 _) ?_
  rw [mul_comm ((d : ℝ) * _), ← mul_assoc]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hg

theorem lower_tail {f : ℕ → ℝ} {C L A s : ℝ} (hpot : Potential f C L A s)
    (hL : 0 ≤ L) {p d N : ℕ} (hp : p.Prime) (hd : 0 < d)
    (he : exp (s * log p) < p) (hf : ∀ d > N, f d = 0) :
    1 / ((p:ℝ)-1) * (C + L * log d + L * log p) -
      exp (s * log p) / ((p:ℝ)-exp (s * log p)) * (A * exp (s * log d)) ≤
    (d:ℝ) * ∑ j ∈ Finset.range N, f (p ^ (j+1) * d) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hf' : HasSum (fun j : ℕ => f (p ^ (j+1) * d))
      (∑ j ∈ Finset.range N, f (p ^ (j+1) * d)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hj' := Nat.le_of_not_lt (mt Finset.mem_range.mpr hj)
    have hx : j+1 < p^(j+1) := Nat.lt_pow_self hp.one_lt
    exact hf _ (lt_of_lt_of_le (by omega : N < p^(j+1)) (Nat.le_mul_of_pos_right _ hd))
  exact hasSum_le (lower_power hpot hL hp hd)
    (((power_sum one_pos hp1).mul_right _).sub ((power_sum (exp_pos _) he).mul_right _))
    (hf'.mul_left _)

end WindowPacking

/- 4. The first logarithmic moment -/

namespace WindowPacking
open Filter Topology Real

/-- An elementary inequality records the effect of a prime. The affine
coefficient gains at least log p / p and the error has a geometric sum. -/
theorem step_bound {x a b z u v : ℝ} (hx : 2 ≤ x) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (ht : 1 - 1 / (x - 1) + u ≤ v) :
    a + b/x - z * v ≤ (1 - 1 / (x-1)) * (a-z) +
      (1 / (x-1) * (a+b) - u * z) := by
  have h0 : 0 < x - 1 := by linarith
  have hc : b / x ≤ b / (x-1) := by gcongr; linarith
  calc
    _ ≤ a + b/(x-1) - z * (1 - 1/(x-1) + u) :=
      sub_le_sub (add_le_add_right hc _) (mul_le_mul_of_nonneg_left ht hz)
    _ = _ := by ring

theorem Potential.extend {f : ℕ → ℝ} {C L A s : ℝ} {N p : ℕ}
    (h : Potential f C L A s) (hL : 0 ≤ L) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hf : ∀ d > N, f d = 0) (hp : p.Prime) (hw : s * log (p : ℝ) ≤ 1/4) :
    Potential (extend p N f) (C + L * (log p / p)) L
      (A * exp (12 * s * (log p / p))) s := by
  intro d hd
  have hx : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl : 0 ≤ log (p : ℝ) := Real.log_nonneg (by linarith)
  obtain ⟨he, ht⟩ := tilt_factor hx (mul_nonneg hs hl) hw
  have hcoeff : 0 ≤ (1:ℝ) - 1 / (p - 1) := by
    rw [sub_nonneg, div_le_iff₀ (by linarith : (0:ℝ) < p - 1)]
    linarith
  have h0 := mul_le_mul_of_nonneg_left (h d hd) hcoeff
  have h1 := lower_tail h hL hp hd he hf
  have h2 := step_bound (a := C + L * log d) hx (mul_nonneg hL hl)
    (mul_nonneg hA (exp_pos (s * log d)).le) ht
  calc
    _ = (C + L * log d) + (L * log p) / p -
        (A * exp (s * log d)) * exp (12 * (s * log p) / (p : ℝ)) := by
          rw [show 12 * s * (log p / p) = 12 * (s * log p) / (p : ℝ) by ring]
          ring
    _ ≤ _ := h2
    _ ≤ _ := add_le_add h0 h1
    _ = _ := by unfold WindowPacking.extend; ring

/-- Integrate the lower potential one prime at a time. Thus no
probability distribution on an infinite product is required. -/
theorem Major.estimate {P : Finset ℕ} {f : ℕ → ℝ} {C L A s B : ℝ} {N : ℕ}
    (h : Major P f B) (hpot : Potential f C L A s)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hf : ∀ d > N, f d = 0)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hw : ∀ p ∈ P, s * log (p : ℝ) ≤ 1/4) :
    C + L * (∑ p ∈ P, log p / p) -
      A * exp (12 * s * ∑ p ∈ P, log p / p) ≤ B := by
  classical
  induction P using Finset.induction_on generalizing f C A with
  | empty =>
    have h1 := h {1} (by simp [smooth_one])
    have h2 := hpot 1 Nat.one_pos
    simp only [Finset.sum_singleton, weight, Finset.prod_empty, one_mul] at h1
    simp only [Nat.cast_one, log_one, mul_zero, add_zero, exp_zero, mul_one, one_mul] at h2
    simpa only [Finset.sum_empty, mul_zero, add_zero, exp_zero, mul_one] using h2.trans h1
  | @insert p P hn ih =>
    have hp := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have recb := ih (h.extend hp hn hP' N)
      (hpot.extend hL hA hs hf hp (hw p (Finset.mem_insert_self p P)))
      (mul_nonneg hA (exp_pos _).le) (extend_vanish hp hf) hP'
      (fun q hq => hw q (Finset.mem_insert_of_mem hq))
    rw [Finset.sum_insert hn, mul_add (12*s), exp_add, mul_add L, ← add_assoc, ← mul_assoc]
    exact recb

end WindowPacking

/- 5. Translate a set missing residue classes into a terminal window -/

namespace WindowPacking
open Filter Topology

/-- One missed class per small prime suffices. No primality conjecture
about the translated set is needed. -/
theorem transport {m : ℕ} (S : Finset ℕ)
    (hs : ∀ i ∈ S, 1 ≤ i ∧ i ≤ m)
    (ha : ∀ p : ℕ, p.Prime → p ≤ m → ∃ r : ℕ, ∀ i ∈ S, ¬ i ≡ r [MOD p]) :
    ∃ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a < n) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) ∧ m < n - 1 ∧
      (A ∩ Finset.Ico (n - m) n).card = S.card := by
  classical
  let P := (Finset.range (m + 1)).filter Nat.Prime
  have pm (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ m := by
    have ht := Finset.mem_filter.mp hp
    exact ⟨ht.2, Nat.le_of_lt_succ (Finset.mem_range.mp ht.1)⟩
  have residues (p : ℕ) : ∃ r : ℕ, p ∈ P → ∀ i ∈ S, ¬ i ≡ r [MOD p] := by
    by_cases hp : p ∈ P
    · obtain ⟨r, hr⟩ := ha p (pm p hp).1 (pm p hp).2
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose r hr using residues
  let z : ℕ → ℕ := fun p => p - ((1 + r p) % p)
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset z (fun p : ℕ => p) P
    (fun p hp => (pm p hp).1.ne_zero) (by
      intro p hp q hq hne
      exact (Nat.coprime_primes (pm p hp).1 (pm q hq).1).mpr hne)
  have avoids (p : ℕ) (hp : p ∈ P) (i : ℕ) (hi : i ∈ S) :
      ¬ p ∣ k + 1 + i := by
    intro hd
    have he : 1 + r p ≡ (1 + r p) % p [MOD p] := by
      show (1 + r p) % p = ((1 + r p) % p) % p
      rw [Nat.mod_mod]
    have hh : k + 1 + r p ≡ 0 [MOD p] := by
      rw [add_assoc]
      have eq : z p + ((1 + r p) % p) = p :=
        Nat.sub_add_cancel (Nat.mod_lt _ (pm p hp).1.pos).le
      have h := (hk p hp).add he
      rw [eq] at h
      exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
    exact hr p hp i hi (Nat.ModEq.add_left_cancel (Nat.ModEq.refl (k + 1))
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans hh.symm))
  let A := S.image (fun i => k + 1 + i)
  have interval : ∀ a ∈ A, 1 ≤ a ∧ a < k + 1 + m + 1 ∧ k + 1 + m + 1 - m ≤ a := by
    intro a h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have := hs i hi
    omega
  refine ⟨k + 1 + m + 1, A, fun a h => ⟨(interval a h).1, (interval a h).2.1⟩,
    ?_, by omega, ?_⟩
  · intro a ha' b hb' hab
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb'
    apply Nat.coprime_of_dvd
    intro p hp hpi hpj
    by_cases h : p ≤ m
    · exact avoids p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩) i hi hpi
    · have modij : i ≡ j [MOD p] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (k + 1))
        ((Nat.modEq_zero_iff_dvd.mpr hpi).trans (Nat.modEq_zero_iff_dvd.mpr hpj).symm)
      have ie : i = j := by
        change i % p = j % p at modij
        rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (hs i hi).2 (by omega)),
            Nat.mod_eq_of_lt (lt_of_le_of_lt (hs j hj).2 (by omega))] at modij
        exact modij
      exact hab (congrArg (fun t => k + 1 + t) ie)
  · rw [Finset.inter_eq_left.mpr (show A ⊆ Finset.Ico _ _ from fun a h =>
      Finset.mem_Ico.mpr ⟨(interval a h).2.2, (interval a h).2.1⟩)]
    exact Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
end WindowPacking

/- 6. The saving needed to contradict summability -/

namespace WindowPacking
open Filter Topology Real

def Admissible (n : ℕ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, 1 ≤ i ∧ i ≤ n) ∧
  ∀ p : ℕ, p.Prime → p ≤ n → ∃ r : ℕ, ∀ i ∈ S, ¬ i ≡ r [MOD p]

def Envelope : Prop :=
  ∃ e : ℕ → ℝ, (∀ m, 0 ≤ e m) ∧ Summable e ∧
    ∀ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a < n) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) →
    ∀ m : ℕ, 1 ≤ m → m < n - 1 →
    (((A ∩ Finset.Ico (n - m) n).card : ℝ) -
      (((Finset.range (m + 1)).filter Nat.Prime).card : ℝ)) ≤ (m : ℝ) * ((m : ℝ) + 1) * e m

theorem bound_of_envelope (h : Envelope) :
    ∃ e : ℕ → ℝ, (∀ m, 0 ≤ e m) ∧ Summable e ∧
      ∀ m : ℕ, 1 ≤ m → ∀ S : Finset ℕ, Admissible m S →
        (S.card : ℝ) - Nat.primeCounting m ≤ (m : ℝ) * (m + 1) * e m := by
  obtain ⟨e, he, hs, he'⟩ := h
  refine ⟨e, he, hs, ?_⟩
  intro m hm S hS
  obtain ⟨n, A, ha, hc, hmn, heq⟩ := transport S hS.1 hS.2
  have ht := he' n A ha hc m hm hmn
  rw [heq, ← Nat.count_eq_card_filter_range] at ht
  exact ht

noncomputable def height (n : ℕ) : ℝ := log (log (log (log (n : ℝ))))

theorem height_tendsto : Tendsto height atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

theorem log_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log b - log a ≤ (b - a) / a := by
  rw [← Real.log_div hb.ne' ha.ne', sub_div, div_self ha.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hb ha)

theorem height_step (n : ℕ) (hn : 0 < (n : ℝ)) (ht : 0 < log (n : ℝ))
    (hL : 0 < log (log (n : ℝ))) (hu : 0 < log (log (log (n : ℝ)))) :
    height (n+1) - height n ≤
      1 / ((n : ℝ) * log n * log (log n) * log (log (log n))) := by
  have hst : 0 < log ((n : ℝ) + 1) :=
    ht.trans_le (Real.log_le_log hn (by linarith))
  have hsL : 0 < log (log ((n : ℝ) + 1)) :=
    hL.trans_le (Real.log_le_log ht (Real.log_le_log hn (by linarith)))
  have hsu : 0 < log (log (log ((n : ℝ) + 1))) :=
    hu.trans_le (Real.log_le_log hL (Real.log_le_log ht (Real.log_le_log hn (by linarith))))
  unfold height
  rw [Nat.cast_add, Nat.cast_one,
    show (1 : ℝ) / ((n : ℝ) * log n * log (log n) * log (log (log n))) =
      1 / (n : ℝ) / log n / log (log n) / log (log (log n)) by ring]
  refine (log_step hu hsu).trans (div_le_div_of_nonneg_right ?_ hu.le)
  refine (log_step hL hsL).trans (div_le_div_of_nonneg_right ?_ hL.le)
  refine (log_step ht hst).trans (div_le_div_of_nonneg_right ?_ ht.le)
  simpa only [add_sub_cancel_left] using log_step hn (show 0 < (n : ℝ) + 1 by positivity)

theorem refute_by_saving {c : ℝ} (hc : 0 < c)
    (gain : ∀ᶠ m : ℕ in atTop, ∃ S : Finset ℕ, Admissible m S ∧
      c * (m : ℝ) / (log m * log (log m) * log (log (log m))) ≤
        (S.card : ℝ) - Nat.primeCounting m) : ¬ Envelope := by
  intro h
  obtain ⟨e, he, hs, hupper⟩ := bound_of_envelope h
  have ht : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL := tendsto_log_atTop.comp ht
  have hu := tendsto_log_atTop.comp hL
  have steps : ∀ᶠ m : ℕ in atTop,
      c / 2 * height (m+1) - c / 2 * height m ≤ e m := by
    filter_upwards [gain, eventually_ge_atTop 1, ht.eventually (eventually_gt_atTop 0),
      hL.eventually (eventually_gt_atTop 0), hu.eventually (eventually_gt_atTop 0)]
      with m hm hm1 hp hq hr
    obtain ⟨S, hS, hlow⟩ := hm
    change 0 < log (log (m : ℝ)) at hq
    change 0 < log (log (log (m : ℝ))) at hr
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
    have hmp : 0 < (m : ℝ) := by positivity
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left (height_step m hmp hp hq hr)
      (show 0 ≤ c / 2 by positivity)).trans ?_
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) * (m + 1) by positivity)
    refine le_trans ?_ (hlow.trans (hupper m hm1 S hS))
    field_simp
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.1 steps
  have hg : Tendsto (fun n => c / 2 * height n) atTop atTop :=
    height_tendsto.const_mul_atTop (by positivity)
  obtain ⟨n, hn, hlarge⟩ := ((eventually_ge_atTop M).and
    (hg.eventually (eventually_gt_atTop ((∑' i, e i) + c / 2 * height M)))).exists
  have ub := (Finset.sum_le_sum (s := Finset.Ico M n)
    (fun i hi => hM i (Finset.mem_Ico.mp hi).1)).trans
      (hs.sum_le_tsum _ (fun i _ => he i))
  rw [Finset.sum_Ico_sub (fun i => c / 2 * height i) hn] at ub
  exact (not_lt_of_ge ub) (lt_sub_iff_add_lt.mpr hlarge)

end WindowPacking

/- 7. Enumerate the products of a large prime and a smooth part -/

namespace WindowPacking
open Filter Topology Real

noncomputable def high (n : ℕ) (Q : ℝ) (d : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊(n:ℝ) / d⌋₊ \ Nat.primesLE ⌊Q⌋₊

theorem mem_high {n d q : ℕ} {Q : ℝ} (hd : 0 < d) (h : q ∈ high n Q d) :
    q.Prime ∧ Q < q ∧ q * d ≤ n := by
  obtain ⟨hl, hq⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hu, hp⟩ := Nat.mem_primesLE.mp hl
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  refine ⟨hp, lt_of_not_ge (fun hh => hq (Nat.mem_primesLE.mpr ⟨Nat.le_floor hh, hp⟩)), ?_⟩
  have hq' := (Nat.le_floor_iff (by positivity : 0 ≤ (n:ℝ) / d)).mp hu
  exact_mod_cast (le_div_iff₀ hd').mp hq'

theorem count_high {n d : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) :
    (Nat.primeCounting ⌊(n:ℝ) / d⌋₊ : ℝ) - Q ≤ (high n Q d).card := by
  have hsub : Nat.primesLE ⌊Q⌋₊ ⊆ Finset.Icc 1 ⌊Q⌋₊ := by
    intro p hp
    obtain ⟨a, b⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨b.pos, a⟩
  have hcard : (Nat.primesLE ⌊Q⌋₊).card ≤ ⌊Q⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
  let f := Nat.primesLE ⌊(n:ℝ) / d⌋₊
  have tot : Nat.primeCounting ⌊(n:ℝ) / d⌋₊ ≤ (high n Q d).card + ⌊Q⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Finset.card_sdiff_add_card_inter f
      (Nat.primesLE ⌊Q⌋₊)]
    exact Nat.add_le_add_left ((Finset.card_le_card Finset.inter_subset_right).trans hcard) _
  have h : (Nat.primeCounting ⌊(n:ℝ) / d⌋₊ : ℝ) ≤ (high n Q d).card + (⌊Q⌋₊ : ℝ) :=
    by exact_mod_cast tot
  exact sub_le_iff_le_add.mpr (h.trans (add_le_add_right (Nat.floor_le hQ) _))

theorem high_empty {n d : ℕ} (hd : n < d) (Q : ℝ) : high n Q d = ∅ := by
  refine Finset.eq_empty_of_forall_notMem ?_
  intro q hq
  obtain ⟨hp, _, hb⟩ := mem_high (Nat.zero_lt_of_lt hd) hq
  exact (not_le_of_gt hd) ((Nat.le_mul_of_pos_left _ hp.pos).trans hb)

theorem product_unique {P : Finset ℕ} {d e q r : ℕ} (_hd : Smooth P d) (he : Smooth P e)
    (hq : q.Prime) (hr : r.Prime) (hqp : q ∉ P) (eq : q*d = r*e) :
    d = e ∧ q = r := by
  have hx : q ∣ r*e := eq ▸ dvd_mul_right q d
  have hqe : ¬q ∣ e := fun h => hqp (he.2 _ hq h)
  have hqr := (Nat.prime_dvd_prime_iff_eq hq hr).mp ((hq.dvd_mul.mp hx).resolve_right hqe)
  subst r
  exact ⟨Nat.eq_of_mul_eq_mul_left hq.pos eq, rfl⟩

theorem product_count {n : ℕ} {Q : ℝ} {P D : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ Q) (hD : ∀ d ∈ D, Smooth P d) :
    ∃ S : Finset ℕ,
      (∀ i ∈ S, 1 ≤ i ∧ i ≤ n) ∧
      (∀ p : ℕ, p.Prime → (p:ℝ) ≤ Q → ∃ r : ℕ, ∀ i ∈ S, ¬ i ≡ r [MOD p]) ∧
      (∑ d ∈ D, weight P d * ((high n Q d).card : ℝ)) ≤ (S.card:ℝ) := by
  classical
  let U := D.sigma (high n Q)
  let a : (Σ _d : ℕ, ℕ) → ℕ := fun x => x.2 * x.1
  have hprime : ∀ p ∈ P, Nat.Prime p := fun p h => (hP p h).1
  have hx : ∀ x ∈ U, Smooth P x.1 ∧ x.2.Prime ∧ Q < (x.2:ℝ) ∧ a x ≤ n := by
    intro x h
    obtain ⟨hd, hq⟩ := Finset.mem_sigma.mp h
    exact ⟨hD _ hd, mem_high (hD _ hd).1 hq⟩
  have hinj : Set.InjOn a (U : Set (Σ _d : ℕ, ℕ)) := by
    rintro ⟨d, q⟩ hd ⟨e, r⟩ he eq
    obtain ⟨h1, h2, h3, _⟩ := hx _ hd
    obtain ⟨h4, h5, _⟩ := hx _ he
    obtain ⟨hde, hqr⟩ := product_unique (d := d) (e := e) (q := q) (r := r)
      h1 h4 h2 h5 (fun h => (not_le_of_gt h3) (hP _ h).2) eq
    subst e r
    rfl
  obtain ⟨S, hs, hweight, hsmall⟩ := thin P hprime (U.image a)
  refine ⟨S, ?_, ?_, le_trans (le_of_eq ?_) hweight⟩
  · intro i hi
    obtain ⟨x, hu, rfl⟩ := Finset.mem_image.mp (hs hi)
    obtain ⟨hsm, hq, _, hn⟩ := hx _ hu
    exact ⟨Nat.mul_pos hq.pos hsm.1, hn⟩
  · intro p hp hq
    by_cases hmem : p ∈ P
    · exact hsmall _ hmem
    refine ⟨0, ?_⟩
    intro i hi heq
    obtain ⟨x, hu, rfl⟩ := Finset.mem_image.mp (hs hi)
    obtain ⟨hsm, hx', hgt, _⟩ := hx _ hu
    rcases hp.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp heq) with hdv | hdv
    · have he := (Nat.prime_dvd_prime_iff_eq hp hx').mp hdv
      exact (not_le_of_gt hgt) (he ▸ hq)
    · exact hmem (hsm.2 p hp hdv)
  · rw [Finset.sum_image hinj]
    unfold U
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro d hd
    have he : ∀ q ∈ high n Q d, weight P (q*d) = weight P d := by
      intro q hq
      obtain ⟨hp, hgt, _⟩ := mem_high (hD d hd).1 hq
      apply weight_mul hprime
      intro p hmem hdv
      have hx' := (Nat.prime_dvd_prime_iff_eq (hprime p hmem) hp).mp hdv
      exact (not_le_of_gt hgt) (hx' ▸ (hP _ hmem).2)
    rw [show (∑ q ∈ high n Q d, weight P (a ⟨d, q⟩)) =
      ∑ _q ∈ high n Q d, weight P d from Finset.sum_congr rfl he,
      Finset.sum_const, nsmul_eq_mul, mul_comm]

end WindowPacking

/- 8. Complete the square at every auxiliary prime -/

namespace WindowPacking
open Filter Topology Real

/-- A representative of the opposite of the square of p modulo M.
The choice M for the zero class is harmless since M < p. -/
def omitted (M p : ℕ) : ℕ := M - (p^2 % M)

theorem omitted_le (M p : ℕ) : omitted M p ≤ M := Nat.sub_le _ _

theorem omitted_mod {M : ℕ} (hM : 0 < M) (p : ℕ) :
    omitted M p + p^2 ≡ 0 [MOD M] := by
  change (omitted M p + p^2) % M = 0 % M
  rw [← Nat.add_mod_mod, omitted, Nat.sub_add_cancel (Nat.mod_lt _ hM).le, Nat.mod_self,
    Nat.zero_mod]

noncomputable def signCode {r : ℕ} (z : ZMod r) : ℕ := min z.val (-z).val

theorem signCode_sq {r : ℕ} [NeZero r] (z : ZMod r) : (signCode z : ZMod r)^2 = z^2 := by
  unfold signCode
  rcases min_choice z.val (-z).val with h | h
  · rw [h, ZMod.natCast_zmod_val]
  · rw [h, ZMod.natCast_zmod_val, neg_sq]

theorem signCode_le {r : ℕ} [NeZero r] (z : ZMod r) : signCode z ≤ r / 2 := by
  by_cases h : z = 0
  · simp [h, signCode]
  let _ : NeZero z := ⟨h⟩
  rw [signCode, ZMod.val_neg_of_ne_zero]
  have := z.val_lt
  omega

/-- For fixed j the square of the small representative determines i modulo r. -/
theorem complete_square {M p j i r : ℕ} [NeZero r] (hM : 0 < M) (hr : r ∣ M)
    (hi : i = omitted M p + p*j) :
    (signCode (r := r) ((j : ZMod r) - 2 * (p:ZMod r)) : ZMod r)^2 =
      (j : ZMod r)^2 - 4 * (i : ZMod r) := by
  rw [signCode_sq]
  have hh := (ZMod.natCast_eq_natCast_iff _ _ r).mpr ((omitted_mod hM p).of_dvd hr)
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_zero] at hh
  rw [hi, Nat.cast_add, Nat.cast_mul]
  linear_combination 4 * hh

theorem same_code {M p q j i l r : ℕ} (hM : 0 < M)
    (hr : r ∣ M) (hpr : r.Prime) (hl : 3 ≤ r)
    (hi : i = omitted M p + p*j) (hl' : l = omitted M q + q*j)
    (hc : signCode (r := r) ((j : ZMod r) - 2 * (p:ZMod r)) = signCode (r := r) ((j : ZMod r) - 2 * (q:ZMod r))) :
    i ≡ l [MOD r] := by
  let _ : Fact r.Prime := ⟨hpr⟩
  have h₂ : (2 : ZMod r) ≠ 0 := by
    intro hz
    have hd := (CharP.cast_eq_zero_iff (ZMod r) r 2).mp (by simpa only [Nat.cast_ofNat] using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h₄ : (4 : ZMod r) ≠ 0 := by
    rw [show (4 : ZMod r) = 2 * 2 by norm_num]
    exact mul_ne_zero h₂ h₂
  have ha := complete_square hM hr hi
  rw [hc, complete_square hM hr hl'] at ha
  exact (ZMod.natCast_eq_natCast_iff _ _ r).mp (mul_left_cancel₀ h₄ (sub_right_inj.mp ha.symm))

theorem modEq_product {R : Finset ℕ} (hR : ∀ r ∈ R, Nat.Prime r) {i l : ℕ}
    (hc : ∀ r ∈ R, i ≡ l [MOD r]) : i ≡ l [MOD ∏ r ∈ R, r] := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert r R hn ih =>
    have hr := hR r (Finset.mem_insert_self r R)
    have hR' : ∀ s ∈ R, Nat.Prime s := fun s h => hR s (Finset.mem_insert_of_mem h)
    have hcop : Nat.Coprime r (∏ s ∈ R, s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro s hs
      exact (Nat.coprime_primes hr (hR' s hs)).mpr (fun e => hn (e.symm ▸ hs))
    rw [Finset.prod_insert hn]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨hc r (Finset.mem_insert_self r R), ih hR' (fun s hs => hc s (Finset.mem_insert_of_mem hs))⟩

end WindowPacking

/- 9. Count the excluded classes with a single injection -/

namespace WindowPacking
open Filter Topology Real

/-- A set covering one class at every large prime. -/
def Covers (n : ℕ) (Q : ℝ) (E : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Q < p → p ≤ n → ∃ r : ℕ, ∀ i : ℕ,
    1 ≤ i → i ≤ n → i ≡ r [MOD p] → i ∈ E

theorem quotient_bound {n M p i : ℕ} {Q : ℝ} (hQ : 0 < Q) (hMq : (M:ℝ) ≤ Q)
    (hp : Q < (p:ℝ)) (hi : i ≤ n) (hr : i ≡ omitted M p [MOD p]) :
    ∃ j : ℕ, j ≤ ⌊(n:ℝ)/Q⌋₊ ∧ i = omitted M p + p*j := by
  have hmp : M < p := by exact_mod_cast hMq.trans_lt hp
  have hres : i % p = omitted M p :=
    Eq.trans hr (Nat.mod_eq_of_lt ((omitted_le M p).trans_lt hmp))
  have hi' := Nat.mod_add_div i p
  rw [hres] at hi'
  refine ⟨i / p, Nat.le_floor ?_, hi'.symm⟩
  apply (le_div_iff₀ hQ).mpr
  calc
    _ ≤ (↑(i / p) : ℝ) * p := mul_le_mul_of_nonneg_left hp.le (by positivity)
    _ ≤ n := by exact_mod_cast (Nat.div_mul_le_self i p).trans hi

theorem count_codes (E R : Finset ℕ) (n J M : ℕ) (hM : 0 < M) (he : M = ∏ r ∈ R, r)
    (hR : ∀ r ∈ R, Nat.Prime r ∧ 3 ≤ r)
    (hi : ∀ i ∈ E, i ≤ n)
    (hform : ∀ i ∈ E, ∃ p j : ℕ, j ≤ J ∧ i = omitted M p + p*j) :
    E.card ≤ (J+1) * (n/M+1) * ∏ r ∈ R, (r/2+1) := by
  classical
  have hex : ∀ i : E, ∃ p j : ℕ, j ≤ J ∧ i.val = omitted M p + p*j :=
    fun i => hform i.val i.property
  choose p j hj hrep using hex
  let code : (i : E) → (r : R) → Fin (r.val/2+1) := fun i r =>
    ⟨signCode (r := r.val) ((j i : ZMod r.val) - 2 * (p i : ZMod r.val)), by
      let _ : NeZero r.val := ⟨(hR r.val r.property).1.ne_zero⟩
      exact Nat.lt_succ_of_le (signCode_le _)⟩
  let enc : E → (Fin (J+1) × Fin (n/M+1)) × ((r : R) → Fin (r.val/2+1)) :=
    fun i => ((⟨j i, Nat.lt_succ_of_le (hj i)⟩,
      ⟨i.val/M, Nat.lt_succ_of_le (Nat.div_le_div_right (hi i.val i.property))⟩), code i)
  have hinj : Function.Injective enc := by
    intro x y h
    have h1 : j x = j y := congrArg (fun z => z.1.1.val) h
    have h2 : x.val / M = y.val / M := congrArg (fun z => z.1.2.val) h
    have h3 : code x = code y := congrArg Prod.snd h
    have h4 : x.val ≡ y.val [MOD M] := by
      rw [he]
      apply modEq_product (fun r hr => (hR r hr).1)
      intro r hr
      have hrv : r ∣ M := he ▸ Finset.dvd_prod_of_mem (fun v : ℕ => v) hr
      have hy : y.val = omitted M (p y) + p y * j x := by rw [h1]; exact hrep y
      apply same_code hM hrv (hR r hr).1 (hR r hr).2 (hrep x) hy
      have hc := congrArg Fin.val (congrFun h3 ⟨r, hr⟩)
      change signCode (r := r) ((j x : ZMod r) - 2 * (p x : ZMod r)) =
        signCode (r := r) ((j y : ZMod r) - 2 * (p y : ZMod r)) at hc
      rw [h1] at hc ⊢
      exact hc
    have hr : x.val % M = y.val % M := h4
    apply Subtype.ext
    exact (Nat.mod_add_div x.val M).symm.trans (by rw [hr, h2, Nat.mod_add_div])
  have hcount := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_pi] at hcount
  simp only [Fintype.card_fin] at hcount
  rw [← Finset.prod_finset_coe (fun r : ℕ => r/2+1) R]
  exact hcount

theorem exceptional_set (R : Finset ℕ) (n M : ℕ) (Q : ℝ)
    (hM : 0 < M) (he : M = ∏ r ∈ R, r) (hMq : (M:ℝ) ≤ Q)
    (hR : ∀ r ∈ R, Nat.Prime r ∧ 3 ≤ r) :
    ∃ E : Finset ℕ, Covers n Q E ∧
      E.card ≤ (⌊(n:ℝ)/Q⌋₊+1) * (n/M+1) * ∏ r ∈ R, (r/2+1) := by
  classical
  let E := (Finset.Icc 1 n).filter
    (fun i => ∃ p : ℕ, Q < p ∧ i ≡ omitted M p [MOD p])
  have hQ : 0 < Q := lt_of_lt_of_le (by exact_mod_cast hM) hMq
  refine ⟨E, ?_, ?_⟩
  · intro p _ hp _
    exact ⟨omitted M p, fun i h1 h2 h =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, p, hp, h⟩⟩
  · have hle : ∀ i ∈ E, i ≤ n := fun _ hi =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    refine count_codes E R n _ M hM he hR hle ?_
    intro i hi
    obtain ⟨p, hp, hv⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨p, quotient_bound hQ hMq hp (hle _ hi) hv⟩

end WindowPacking

/- 10. Prune the selected products and compare to the maximum -/

namespace WindowPacking
open Filter Topology Real

theorem extremal (n : ℕ) : ∃ S : Finset ℕ, Admissible n S ∧
    ∀ A : Finset ℕ, Admissible n A → A.card ≤ S.card := by
  classical
  let F := (Finset.Icc 1 n).powerset.filter (Admissible n)
  have mem (A : Finset ℕ) (h : Admissible n A) : A ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun i hi =>
      Finset.mem_Icc.mpr (h.1 i hi)), h⟩
  have h0 : Admissible n ∅ := ⟨by simp, fun _ _ _ => ⟨0, by simp⟩⟩
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image Finset.card ⟨∅, mem _ h0⟩
  exact ⟨S, (Finset.mem_filter.mp hS).2, fun A h => hmax _ (mem A h)⟩

theorem Covers.prune {E A : Finset ℕ} {n : ℕ} {Q : ℝ} (hE : Covers n Q E)
    (hA : ∀ i ∈ A, 1 ≤ i ∧ i ≤ n)
    (ha : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Q → ∃ r : ℕ, ∀ i ∈ A, ¬ i ≡ r [MOD p]) :
    Admissible n (A \ E) := by
  refine ⟨fun i hi => hA i (Finset.mem_sdiff.mp hi).1, ?_⟩
  intro p hp hpn
  rcases le_or_gt (p:ℝ) Q with h | h
  · obtain ⟨r, hr⟩ := ha p hp h
    exact ⟨r, fun i hi => hr i (Finset.mem_sdiff.mp hi).1⟩
  · obtain ⟨r, hr⟩ := hE p hp h hpn
    refine ⟨r, ?_⟩
    intro i hi hm
    obtain ⟨hiA, hiE⟩ := Finset.mem_sdiff.mp hi
    exact hiE (hr i (hA _ hiA).1 (hA _ hiA).2 hm)

noncomputable def scaled (n : ℕ) (Q t : ℝ) (d : ℕ) : ℝ :=
  (t / n) * ((high n Q d).card : ℝ)

theorem scaled_support {n : ℕ} (Q t : ℝ) : ∀ d > n, scaled n Q t d = 0 := by
  intro d hd
  simp only [scaled, high_empty hd, Finset.card_empty, Nat.cast_zero, mul_zero]

theorem scaled_nonneg {n : ℕ} {Q t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    0 ≤ scaled n Q t d := by unfold scaled; positivity

theorem packing_bound {E S P : Finset ℕ} {n : ℕ} {Q t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ Q)
    (hE : Covers n Q E) (hmax : ∀ A : Finset ℕ, Admissible n A → A.card ≤ S.card) :
    Major P (scaled n Q t) (t / n * ((S.card : ℝ) + E.card)) := by
  intro D hD
  obtain ⟨A, hint, hsmall, hsum⟩ := product_count (n := n) hP hD
  have hcard : A.card ≤ S.card + E.card := by
    rw [← Finset.card_sdiff_add_card_inter A E]
    exact Nat.add_le_add (hmax _ (hE.prune hint hsmall))
      (Finset.card_le_card Finset.inter_subset_right)
  have h' : (A.card:ℝ) ≤ S.card + (E.card:ℝ) := by exact_mod_cast hcard
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hsum.trans h') (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold scaled
  ring

end WindowPacking

/- 11. Bound the loss from the large primes -/

namespace WindowPacking
open Filter Topology Real

theorem local_cost {r : ℕ} (_hp : r.Prime) (hr : 3 ≤ r) :
    ((r/2+1 : ℕ) : ℝ) ≤ exp (-(1/4)) * (r:ℝ) := by
  have he := add_one_le_exp (-(1/4))
  have h : (4:ℝ) * ((r/2+1 : ℕ):ℝ) ≤ 3 * (r:ℝ) := by
    exact_mod_cast (show 4 * (r/2+1) ≤ 3 * r by omega)
  have h' := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) r)
  linarith

theorem product_cost (R : Finset ℕ) (hR : ∀ r ∈ R, Nat.Prime r ∧ 3 ≤ r) :
    ((∏ r ∈ R, (r/2+1) : ℕ) : ℝ) ≤
      exp (-((R.card:ℝ)/4)) * ((∏ r ∈ R, r : ℕ) : ℝ) := by
  rw [Nat.cast_prod, Nat.cast_prod]
  calc
    _ ≤ ∏ r ∈ R, exp (-(1/4)) * (r:ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun r h => local_cost (hR r h).1 (hR r h).2)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← exp_nat_mul]
      ring_nf

theorem scaled_cost {n M : ℕ} {Q T : ℝ} (hM : 0 < M) (hMq : (M:ℝ) ≤ Q)
    (hT : 0 ≤ T) (hQ : (n:ℝ) / Q = exp T) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r ∧ 3 ≤ r)
    (hprod : M = ∏ r ∈ R, r)
    (hk : 8 * T ≤ R.card) :
    ((((⌊(n:ℝ)/Q⌋₊+1) * (n/M+1) * ∏ r ∈ R, (r/2+1) : ℕ)) : ℝ) ≤
      4 * n * exp (-T) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hq := hm.trans_le hMq
  have hq1 : 1 ≤ (n:ℝ)/Q := by rw [hQ]; exact one_le_exp hT
  have hm1 : 1 ≤ (n:ℝ)/M := hq1.trans (div_le_div_of_nonneg_left (by positivity) hm hMq)
  have h1 : (⌊(n:ℝ)/Q⌋₊:ℝ)+1 ≤ 2 * exp T := by
    have hx := Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/Q)
    linarith
  have h2 : ((n/M:ℕ):ℝ)+1 ≤ 2*((n:ℝ)/M) := by
    have hx : ((n/M:ℕ) : ℝ) ≤ (n:ℝ)/M := Nat.cast_div_le
    linarith
  have h3 := product_cost R hR
  rw [← hprod] at h3
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (2 * exp T) * (2 * ((n:ℝ) / M)) * (exp (-((R.card:ℝ)/4)) * M) := by
      gcongr
    _ = 4 * n * exp (T + -((R.card:ℝ)/4)) := by
      rw [exp_add]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

theorem exp_cost {t T : ℝ} (ht : 0 < t) (hT : 4 * log t ≤ T) :
    exp (-(T/2)) ≤ 1 / t ^ 2 := by
  calc
    _ ≤ exp (-((2:ℕ) * log t)) := exp_le_exp.mpr (by norm_num; linarith)
    _ = _ := by rw [exp_neg, exp_nat_mul, exp_log ht, one_div]

theorem small_cost {t T : ℝ} (ht : 2 ≤ t) (hT : 4 * log t ≤ T) :
    4 * exp (-T) ≤ 1 / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have he := exp_cost ht0 hT
  have hx : exp (-T) = exp (-(T/2)) ^ 2 := by rw [sq, ← exp_add]; ring_nf
  rw [hx]
  calc
    _ ≤ 4 * (1 / t ^ 2)^2 := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith

theorem cover_with_cost {n M : ℕ} {Q T t : ℝ}
    (hM : 0 < M) (hMq : (M:ℝ) ≤ Q) (hT : 0 ≤ T) (hQ : (n:ℝ) / Q = exp T)
    (R : Finset ℕ) (hR : ∀ r ∈ R, Nat.Prime r ∧ 3 ≤ r)
    (hprod : M = ∏ r ∈ R, r) (hk : 8 * T ≤ R.card) (ht : 2 ≤ t) (hT' : 4 * log t ≤ T) :
    ∃ E : Finset ℕ, Covers n Q E ∧ (E.card : ℝ) ≤ (n:ℝ) / t ^ 2 := by
  obtain ⟨E, hc, hb⟩ := exceptional_set R n M Q hM hprod hMq hR
  refine ⟨E, hc, ?_⟩
  have h' := scaled_cost hM hMq hT hQ R hR hprod hk
  refine ((Nat.cast_le.mpr hb).trans h').trans ?_
  have h := mul_le_mul_of_nonneg_left (small_cost ht hT') (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_one_div, mul_left_comm, ← mul_assoc] at h
  exact h

end WindowPacking

/- 12. Lower bound for the contribution of a smooth part -/

namespace WindowPacking
open Filter Topology Real

def Accurate (C x : ℝ) : Prop :=
  |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / log x| ≤ C * (x / (log x)^2)

theorem reciprocal_estimate {C t z : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (hz : z ≤ t/2) :
    1 - 4*C/t + z/t ≤ t / (t-z) - C * t / (t-z)^2 := by
  have hu : 0 < t - z := by linarith
  have h1 : 1 + z/t ≤ t / (t-z) := by
    field_simp
    nlinarith [sq_nonneg z]
  have h2 : t / (t-z)^2 ≤ 4/t := by
    field_simp
    nlinarith [sq_nonneg (t-2*z)]
  have h3 : C*t/(t-z)^2 ≤ 4*C/t := by
    rw [mul_div_assoc, mul_comm 4 C, mul_div_assoc C]
    exact mul_le_mul_of_nonneg_left h2 hC
  linarith

theorem pnt_lower {C t : ℝ} {n d : ℕ} (hC : 0 ≤ C) (hn : 0 < (n:ℝ))
    (hd : 0 < (d:ℝ)) (ht : 0 < t) (he : log n = t) (hdt : log d ≤ t/2)
    (hx : Accurate C ((n:ℝ)/d)) :
    1 - 4*C/t + log d/t ≤ (d:ℝ) * (t/n * (Nat.primeCounting ⌊(n:ℝ)/d⌋₊ : ℝ)) := by
  have hlog : log ((n:ℝ)/d) = t - log d := by rw [log_div hn.ne' hd.ne', he]
  have hlow := (abs_le.mp hx).1
  rw [hlog] at hlow
  have hp : (n:ℝ)/d/(t-log d) - C * ((n:ℝ)/d/(t-log d)^2) ≤
      (Nat.primeCounting ⌊(n:ℝ)/d⌋₊ : ℝ) := by linarith
  refine (reciprocal_estimate hC ht hdt).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (div_pos ht hn).le) hd.le)
  have hu : 0 < t - log d := by linarith
  field_simp

theorem cutoff_cost {t T Q : ℝ} {n d : ℕ} (hn : 0 < (n:ℝ))
    (hQ : Q = (n:ℝ) * exp (-T)) (hT : 4 * log t ≤ T) (ht : 0 < t)
    (hd : (d:ℝ) ≤ exp (T/2)) :
    (d:ℝ) * (t/n * Q) ≤ 1/t := by
  calc
    _ = t * (d * exp (-T)) := by rw [hQ]; field_simp
    _ ≤ t * (exp (T/2) * exp (-T)) := by gcongr
    _ = t * exp (-(T/2)) := by rw [← exp_add]; ring_nf
    _ ≤ t * (1/t^2) := mul_le_mul_of_nonneg_left (exp_cost ht hT) ht.le
    _ = _ := by field_simp

theorem small_product {C t T Q : ℝ} {n d : ℕ} (hC : 0 ≤ C)
    (hn : 0 < (n:ℝ)) (he : log n = t) (ht : 0 < t)
    (hT : 4 * log t ≤ T) (hT0 : 0 ≤ T) (hT1 : T ≤ t)
    (hQ : Q = (n:ℝ) * exp (-T)) (hd : 0 < d) (hd' : log d ≤ T / 2)
    (hx : ∀ x : ℝ, Q ≤ x → Accurate C x) :
    1 - (4*C+1)/t + 1/t * log d ≤ (d:ℝ) * scaled n Q t d := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hQx : Q ≤ (n:ℝ)/d := by
    apply (le_div_iff₀ hd0).mpr
    rw [hQ, mul_assoc, ← Real.exp_log hd0, ← Real.exp_add]
    exact mul_le_of_le_one_right hn.le (exp_le_one_iff.mpr (by linarith))
  have hp := pnt_lower hC hn hd0 ht he (by linarith : log d ≤ t/2) (hx _ hQx)
  have hq := cutoff_cost hn hQ hT ht ((log_le_iff_le_exp hd0).mp hd')
  have hsub := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (count_high (n := n) (d := d) hQ0.le) (div_pos ht hn).le) hd0.le
  unfold scaled
  rw [mul_sub, mul_sub] at hsub
  refine le_trans ?_ hsub
  rw [add_div, one_div, inv_mul_eq_div]
  rw [one_div] at hq
  linarith

theorem large_product {t T z s C : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (hT : T ≤ t) (hs : 1/t ≤ s) (hz : T/2 ≤ z) :
    1 - (4*C+1)/t + 1/t * z ≤ 2 * exp (-(s*T/2)) * exp (s*z) := by
  have h1 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hz)
  have h2 : 1/t * (T/2) ≤ 1 := by field_simp; linarith
  have h3 : 0 ≤ (4*C+1)/t := by positivity
  have h4 : 0 ≤ s * (z-T/2) := mul_nonneg ((by positivity : 0 ≤ 1/t).trans hs)
    (sub_nonneg.mpr hz)
  rw [mul_assoc, ← exp_add, show -(s*T/2) + s*z = s*(z-T/2) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num : (0:ℝ) ≤ 2))
  linarith

theorem scaled_potential {C t T Q s : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hn : 0 < (n:ℝ)) (he : log n = t) (ht : 0 < t)
    (hT : 4 * log t ≤ T) (hT0 : 0 ≤ T) (hT1 : T ≤ t)
    (hQ : Q = (n:ℝ) * exp (-T)) (hs : 1/t ≤ s)
    (hx : ∀ x : ℝ, Q ≤ x → Accurate C x) :
    Potential (scaled n Q t) (1 - (4*C+1)/t) (1/t) (2 * exp (-(s*T/2))) s := by
  intro d hd
  rcases le_total (log (d:ℝ)) (T/2) with h | h
  · exact (sub_le_self _ (by positivity)).trans (small_product hC hn he ht hT hT0 hT1 hQ hd h hx)
  · exact (sub_nonpos.mpr (large_product hC ht hT1 hs h)).trans
      (mul_nonneg (Nat.cast_nonneg _) (scaled_nonneg ht.le _))

end WindowPacking

/- 13. Choose the auxiliary odd primes -/

namespace WindowPacking
open Filter Topology Real

/-- We use only a small proportion of the available odd primes. -/
theorem auxiliary_count {C t L T : ℝ} (h : Accurate C t) (hl : log t = L)
    (hL : 0 < L) (hc : 2*C ≤ L) (he : t = 1000 * T * L) (hT : 1 ≤ T) :
    500 * T ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
  unfold Accurate at h
  rw [hl] at h
  have hh := (abs_le.mp h).1
  have ht : 0 < t := by rw [he]; positivity
  have h1 : C * (t / L^2) ≤ 500 * T := by
    have hsub : C ≤ L/2 := by linarith
    apply le_trans (mul_le_mul_of_nonneg_right hsub (by positivity : 0 ≤ t / L^2))
    rw [he]
    field_simp
    norm_num
  have h2 : t / L = 1000 * T := (div_eq_iff hL.ne').mpr he
  linarith

theorem auxiliary_primes {t T : ℝ} (hT : 1 ≤ T)
    (hn : 500 * T ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ)) (ht : 0 < t) :
    ∃ R : Finset ℕ, (∀ r ∈ R, Nat.Prime r ∧ 3 ≤ r ∧ (r:ℝ) ≤ t) ∧
      8 * T ≤ (R.card:ℝ) ∧ (R.card:ℝ) ≤ 10 * T := by
  let S := (Nat.primesLE ⌊t⌋₊).erase 2
  have hs : Nat.primeCounting ⌊t⌋₊ ≤ S.card + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    by_cases hmem : 2 ∈ Nat.primesLE ⌊t⌋₊
    · exact (Finset.card_erase_add_one hmem).symm.le
    · simp [S, Finset.erase_eq_of_notMem hmem]
  have hs' : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast hs
  have h10 : 0 ≤ 10 * T := by positivity
  have hf := Nat.floor_le h10
  have hg := Nat.lt_floor_add_one (10*T)
  have hle : ⌊10*T⌋₊ ≤ S.card := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  obtain ⟨R, hR, hcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨R, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨h2, hpr⟩ := Finset.mem_erase.mp (hR hr)
    obtain ⟨hrt, hp⟩ := Nat.mem_primesLE.mp hpr
    have := hp.two_le
    exact ⟨hp, by omega, (Nat.le_floor_iff ht.le).mp hrt⟩
  · rw [hcard]; linarith
  · rw [hcard]; exact hf

theorem auxiliary_product {t L T : ℝ} {R : Finset ℕ}
    (ht : 0 < t) (hl : log t = L) (hL : 0 < L) (hT : T ≤ t/2)
    (he : t = 1000 * T * L) (hr : ∀ r ∈ R, (r : ℝ) ≤ t)
    (hk : (R.card:ℝ) ≤ 10 * T) :
    ((∏ r ∈ R, r : ℕ) : ℝ) ≤ exp (t-T) := by
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _r ∈ R, t := Finset.prod_le_prod₀ (fun r _ => Nat.cast_nonneg r) hr
    _ = exp ((R.card : ℝ) * L) := by
      rw [Finset.prod_const, ← hl, exp_nat_mul, exp_log ht]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hk hL.le
      linarith

theorem cover_ready {n : ℕ} {C t L T : ℝ}
    (h : Accurate C t) (hl : log t = L) (hL : 0 < L)
    (hc : 2*C ≤ L) (he : t = 1000 * T * L) (hT : 1 ≤ T)
    (ht : 2 ≤ t) (hT1 : T ≤ t/2) (hT2 : 4 * L ≤ T) (hen : exp t = n) :
    ∃ E : Finset ℕ, Covers n (exp (t-T)) E ∧ (E.card:ℝ) ≤ (n:ℝ) / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  obtain ⟨R, hR, hmin, hmax⟩ :=
    auxiliary_primes hT (auxiliary_count h hl hL hc he hT) ht0
  have hprod := auxiliary_product ht0 hl hL hT1 he (fun r hr => (hR r hr).2.2) hmax
  have hM : 0 < ∏ r ∈ R, r := Finset.prod_pos (fun r hr => (hR r hr).1.pos)
  have hq : (n:ℝ) / exp (t-T) = exp T := by
    rw [← hen, ← exp_sub, sub_sub_cancel]
  exact cover_with_cost hM hprod (by linarith : 0 ≤ T) hq R
    (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1⟩) rfl hmin ht (by rwa [hl])

end WindowPacking

/- 14. Effective counting estimates from the approved prime number theorem -/

namespace WindowPacking
open Filter Topology Real

open AnalyticNumberTheory.PrimeDistribution

/-- An effective first-order estimate, deduced from the approved Chebyshev
bounds by keeping just the quadratic term of the exponential. -/
theorem count_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / log x| ≤ C * (x / (log x)^2) := by
  obtain ⟨A, hA, hpi⟩ := primePi_sub_theta_div_log_isBigO.exists_pos
  obtain ⟨B, hB, c, hc, hθ⟩ := abs_theta_sub_id_le_exp
  refine ⟨A + B * (2 / c^2), by positivity, ?_⟩
  filter_upwards [hpi.bound, eventually_ge_atTop (2 : ℝ)] with x h hx
  have hx0 : 0 < x := by linarith
  have ht : 0 < log x := Real.log_pos (by linarith)
  have he : exp (-c * √(log x)) ≤ (2 / c^2) / log x := by
    have hh := Real.pow_div_factorial_le_exp (c * √(log x)) (by positivity) 2
    rw [mul_pow, Real.sq_sqrt ht.le] at hh
    norm_num [Nat.factorial] at hh
    rw [neg_mul, Real.exp_neg]
    field_simp
    linarith
  change ‖primePi x - Chebyshev.theta x / log x‖ ≤ A * ‖x / log x ^ 2‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < x / log x ^ 2)] at h
  change |primePi x - x / log x| ≤ _
  rw [add_mul]
  refine (abs_sub_le (primePi x) (Chebyshev.theta x / log x) (x / log x)).trans
    (add_le_add h ?_)
  rw [← sub_div, abs_div, abs_of_pos ht]
  calc
    _ ≤ B * x * exp (-c * √(log x)) / log x :=
      div_le_div_of_nonneg_right (hθ x hx) ht.le
    _ ≤ B * x * (2 / c^2 / log x) / log x :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) ht.le
    _ = _ := by ring

theorem prime_moment_estimate :
    ∀ᶠ Y : ℝ in atTop, Y / 2 ≤ ∑ p ∈ Nat.primesLE ⌊exp Y⌋₊, log p / p ∧
      (∑ p ∈ Nat.primesLE ⌊exp Y⌋₊, log p / p) ≤ 2 * Y := by
  filter_upwards [eventually_ge_atTop (2 * mertensOneBound)] with Y hY
  have hp := mertensOneBound_pos
  have hx : 1 ≤ exp Y := Real.one_le_exp_iff.mpr (by linarith)
  have h := abs_le.mp (abs_mertens_one_sub_log_le hx)
  rw [Real.log_exp] at h
  constructor <;> linarith

end WindowPacking

/- 15. Choose cutoffs at every large integer endpoint -/

namespace WindowPacking
open Filter Topology Real

/-- Variables at one integer endpoint. Large fixed constants only
affect the starting index, which the divergence argument does not use. -/
structure Scale (n : ℕ) (C : ℝ) where
  t : ℝ
  L : ℝ
  u : ℝ
  T : ℝ
  Y : ℝ
  hn : 0 < (n:ℝ)
  ht : 2 ≤ t
  hl : 1 ≤ L
  hu : 3000000 ≤ u
  log_n : log (n:ℝ) = t
  log_t : log t = L
  log_L : log L = u
  t_eq : t = 1000 * T * L
  T_eq : T = 80 * Y * u
  T_lb : 4 * L ≤ T
  T_ub : T ≤ t / 2
  Y_pos : 0 < Y
  Y_ub : 4 * Y ≤ t
  Y_cost : 8 * (5*C+2) ≤ Y
  small_C : 2*C ≤ L
  acc : ∀ x : ℝ, t ≤ x → Accurate C x
  moment : Y/2 ≤ ∑ p ∈ Nat.primesLE ⌊exp Y⌋₊, log p / p ∧
    (∑ p ∈ Nat.primesLE ⌊exp Y⌋₊, log p / p) ≤ 2*Y

theorem scale_inequalities {t L u T Y : ℝ} (ht : 0 < t) (hl : 24000 ≤ L)
    (hu : 1 ≤ u) (hL : log t = L) (hu' : log L = u)
    (hT : t = 1000 * T * L) (hY : T = 80 * Y * u) :
    4 * L ≤ T ∧ T ≤ t / 2 ∧ 4 * Y ≤ t ∧ L / 480000 ≤ Y := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T := by
    by_contra! hbad
    have := mul_nonpos_of_nonpos_of_nonneg (show 1000*T ≤ 0 by linarith) hL0.le
    linarith
  have hY0 : 0 < Y := by
    by_contra! hbad
    have := mul_nonpos_of_nonpos_of_nonneg (show 80*Y ≤ 0 by linarith) hu0.le
    linarith
  have h3 : L ^ 3 / 6 ≤ t := by
    have h := Real.pow_div_factorial_le_exp L hL0.le 3
    rw [← hL, exp_log ht] at h
    rw [← hL]
    norm_num [Nat.factorial] at h
    exact h
  have hb : T ≤ t / 2 := by
    have := mul_le_mul_of_nonneg_left hl hT0.le
    linarith
  refine ⟨?_, hb, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < 1000*L by positivity)
    have h4 := mul_le_mul_of_nonneg_right hl (sq_nonneg L)
    linarith
  · have := mul_le_mul_of_nonneg_left hu hY0.le
    linarith
  · have huu : u ≤ L := by rw [← hu']; linarith [Real.log_le_sub_one_of_pos hL0]
    apply le_of_mul_le_mul_right _ (show 0 < 80000 * L * u by positivity)
    have h4 := mul_le_mul_of_nonneg_right huu (sq_nonneg L)
    have hh : t = Y * (80000 * L * u) := by rw [hT, hY]; ring
    linarith

theorem scale_eventually {C : ℝ}
    (hp : ∀ᶠ x : ℝ in atTop, Accurate C x) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Scale n C) := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp hp
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp prime_moment_estimate
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp ht
  have hu : Tendsto (fun n : ℕ => log (log (log (n:ℝ)))) atTop atTop :=
    tendsto_log_atTop.comp hl
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop D), hl.eventually (eventually_ge_atTop 24000),
    hl.eventually (eventually_ge_atTop (2*C)),
    hl.eventually (eventually_ge_atTop (480000 * Z)),
    hl.eventually (eventually_ge_atTop (480000 * (8 * (5*C+2)))),
    hu.eventually (eventually_ge_atTop 3000000)]
    with n hn ht2 htD hl1 hlC hlZ hlY hu1
  let t := log (n:ℝ)
  let L := log t
  let u := log L
  let T := t / (1000 * L)
  let Y := T / (80 * u)
  change 2 ≤ t at ht2
  change D ≤ t at htD
  change 24000 ≤ L at hl1
  change 480000 * Z ≤ L at hlZ
  change 480000 * (8 * (5*C+2)) ≤ L at hlY
  change 3000000 ≤ u at hu1
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hT : t = 1000 * T * L := by unfold T; field_simp
  have hY : T = 80 * Y * u := by unfold Y; field_simp
  obtain ⟨h1, h2, h3, h4⟩ := scale_inequalities ht0 hl1 (show 1 ≤ u by linarith)
    rfl rfl hT hY
  exact ⟨⟨t, L, u, T, Y, by positivity, ht2, by linarith, hu1, rfl, rfl, rfl, hT, hY,
    h1, h2, by linarith, h3, by linarith, hlC,
    fun x hx => hD x (htD.trans hx), hZ Y (by linarith)⟩⟩

end WindowPacking

/- 16. Compare the normalized gain to the errors -/

namespace WindowPacking
open Filter Topology Real

/-- Discarding large smooth parts loses only a small fraction of the
first logarithmic moment. Numerical constants have considerable slack. -/
theorem tilt_small {u L T t Y W : ℝ} (hu : 3000000 ≤ u) (hl : 0 < L)
    (hlog : log L = u) (hT : T = 80 * Y * u) (ht : t = 1000 * T * L)
    (hY : 0 < Y) (hw : W ≤ 2*Y) :
    2 * exp (-(1/(4*Y)*T/2)) * exp (12 * (1/(4*Y)) * W) ≤ Y / (8*t) := by
  have hu0 : 0 < u := by linarith
  have hpen : -(1/(4*Y)*T/2) + 12 * (1/(4*Y)) * W ≤ 6 - 10*u := by
    rw [hT]
    field_simp
    linarith
  have hb : 1280000 * u ≤ exp (9*u-6) := by
    have h1 := Real.pow_div_factorial_le_exp u hu0.le 2
    norm_num [Nat.factorial] at h1
    refine le_trans ?_ (h1.trans (exp_le_exp.mpr (show u ≤ 9*u-6 by linarith)))
    nlinarith [mul_le_mul_of_nonneg_right hu hu0.le]
  have hi : Y / (8*t) = 1 / (640000*L*u) := by rw [ht, hT]; field_simp; ring
  rw [hi, mul_assoc, ← exp_add]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hpen) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [le_div_iff₀ (by positivity : 0 < 640000*L*u)]
  calc
    _ = 1280000 * u / exp (9*u-6) := by
      rw [show L = exp u by rw [← hlog, exp_log hl], div_eq_mul_inv,
        ← exp_neg, show -(9*u-6) = (6-10*u)+u by ring, exp_add]
      ring
    _ ≤ 1 := (div_le_one (exp_pos _)).mpr hb

theorem normalized_upper {t C : ℝ} {n : ℕ} (hn : 0 < (n:ℝ)) (ht : 0 < t)
    (hl : log n = t) (hp : Accurate C n) :
    t / n * (Nat.primeCounting n : ℝ) ≤ 1 + C/t := by
  unfold Accurate at hp
  rw [Nat.floor_natCast, hl] at hp
  refine (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mp (abs_le.mp hp).2) (div_pos ht hn).le).trans ?_
  apply le_of_eq
  field_simp
  ring

theorem normalize_gain {C t L u Y X H D P W Z : ℝ}
    (hX : 0 < X) (ht : 0 < t) (hL : 0 < L) (hu : 0 < u)
    (he : t = 80000 * Y * L * u) (hc : 8*(5*C+2) ≤ Y)
    (hprime : t/X * P ≤ 1 + C/t)
    (hloss : D ≤ X / t^2) (hmom : Y/2 ≤ W) (htilt : Z ≤ Y/(8*t))
    (hmain : 1 - (4*C+1)/t + 1/t*W - Z ≤ t/X * (H+D)) :
    1 / 320000 * X / (t * L * u) ≤ H-P := by
  have cd : t/X * D ≤ 1/t := by
    refine (mul_le_mul_of_nonneg_left hloss (div_pos ht hX).le).trans_eq ?_
    field_simp
  have cm : Y/(2*t) ≤ 1/t * W := by field_simp; linarith
  have cc : (4*C+1)/t + C/t + 1/t ≤ Y/(8*t) := by field_simp; linarith
  have cy : Y/(4*t) + Y/(8*t) + Y/(8*t) = Y/(2*t) := by ring
  have hlow : Y/(4*t) ≤ t/X * (H-P) := by
    rw [mul_sub]
    rw [mul_add] at hmain
    linarith
  apply le_of_mul_le_mul_left _ (div_pos ht hX)
  refine le_trans (le_of_eq ?_) hlow
  field_simp
  linarith

end WindowPacking

/- 17. Obtain the saving and contradict the envelope -/

namespace WindowPacking
open Filter Topology Real

theorem Scale.saving {n : ℕ} {C : ℝ} (z : Scale n C) (hC : 0 ≤ C) :
    ∃ S : Finset ℕ, Admissible n S ∧
      (1:ℝ) / 320000 * n / (z.t * z.L * z.u) ≤ (S.card:ℝ) - Nat.primeCounting n := by
  let Q := exp (z.t - z.T)
  let P := Nat.primesLE ⌊exp z.Y⌋₊
  let s : ℝ := 1 / (4 * z.Y)
  have hL : 0 < z.L := zero_lt_one.trans_le z.hl
  have ht : 0 < z.t := by linarith only [z.ht]
  have hu : 0 < z.u := by linarith only [z.hu]
  have hY := z.Y_pos
  have hT : 1 ≤ z.T := by linarith only [z.T_lb, z.hl]
  have hs : 0 < s := by unfold s; positivity
  have hs' : 1 / z.t ≤ s := one_div_le_one_div_of_le (by positivity) z.Y_ub
  have hen : exp z.t = n := by rw [← z.log_n, exp_log z.hn]
  have hQ : Q = (n:ℝ) * exp (-z.T) := by
    unfold Q
    rw [sub_eq_add_neg, exp_add, hen]
  have hQt : z.t ≤ Q := by
    unfold Q
    rw [← log_le_iff_le_exp ht, z.log_t]
    linarith only [z.T_lb, z.T_ub, hL]
  have hQn : Q ≤ (n:ℝ) := by
    unfold Q
    rw [← hen, exp_le_exp]
    linarith only [hT]
  obtain ⟨E, hcover, hloss⟩ := cover_ready (z.acc z.t le_rfl) z.log_t hL z.small_C
    z.t_eq hT z.ht z.T_ub z.T_lb hen
  obtain ⟨S, hS, hmax⟩ := extremal n
  have hP : ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ exp z.Y := by
    intro p hp
    have hh := Nat.mem_primesLE.mp hp
    exact ⟨hh.2, (Nat.le_floor_iff (exp_pos z.Y).le).mp hh.1⟩
  have hpQ : ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ Q := by
    intro p hp
    obtain ⟨hpr, hle⟩ := hP p hp
    exact ⟨hpr, hle.trans (exp_le_exp.mpr (by linarith only [z.T_ub, z.Y_ub, ht]))⟩
  have hwork : ∀ p ∈ P, s * log p ≤ 1/4 := by
    intro p hp
    obtain ⟨hpr, hle⟩ := hP p hp
    have hh := (log_le_iff_le_exp (show 0 < (p:ℝ) by exact_mod_cast hpr.pos)).mpr hle
    unfold s
    field_simp
    linarith
  have hpot := scaled_potential hC z.hn z.log_n ht
    (show 4 * log z.t ≤ z.T by rw [z.log_t]; exact z.T_lb)
    (zero_le_one.trans hT) (by linarith only [z.T_ub, ht] : z.T ≤ z.t) hQ hs'
    (fun x hx => z.acc x (hQt.trans hx))
  have hsum := packing_bound ht.le hpQ hcover hmax
  have hmain := hsum.estimate hpot (by positivity) (by positivity) hs.le
    (scaled_support Q z.t) (fun p hp => (hP p hp).1) hwork
  have htlt := tilt_small z.hu hL z.log_L z.T_eq z.t_eq hY z.moment.2
  have htpr := normalized_upper z.hn ht z.log_n (z.acc _ (hQt.trans hQn))
  have he : z.t = 80000 * z.Y * z.L * z.u := by rw [z.t_eq, z.T_eq]; ring
  exact ⟨S, hS, normalize_gain z.hn ht hL hu he z.Y_cost htpr hloss z.moment.1 htlt hmain⟩

/-- There is no nonnegative summable uniform envelope for the window excess. -/
theorem no_envelope : ¬ Envelope := by
  obtain ⟨C, hC, hp⟩ := count_estimate
  refine refute_by_saving (c := 1/320000) (by norm_num) ?_
  filter_upwards [scale_eventually (C := C) hp] with n hn
  obtain ⟨z⟩ := hn
  rw [z.log_n, z.log_t, z.log_L]
  exact z.saving hC.le

end WindowPacking
