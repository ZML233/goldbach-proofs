import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcSieveTree

/-!
The discrepancy at a leaf is paid once per distinct squarefree
modulus. At depth j the additional main terms are controlled by the
degree-j part of a nonnegative product, with a free parameter b.
-/

namespace GN06.Arc.Sieve

open Finset GN06.Segments GN06.ColumnGraph
open GN06.Centers (modulus)
noncomputable section

variable {R S Q : Finset ℕ} {p j : ℕ} {E V : ℝ}

def height (j : ℕ) := 2^(1024*j*j)

def Band (R : Finset ℕ) (j : ℕ) : Prop :=
  ∀ p ∈ R, p.Prime ∧ 2^j ≤ p ∧ p < 2^(1024*j)

theorem Band.subset (hr : Band R j) (hs : S ⊆ R) : Band S j :=
  fun p ht => hr p (hs ht)

theorem Band.pos (hr : Band R j) : 0 < modulus R :=
  prod_pos fun p ht => (hr p ht).1.pos

theorem Band.bound (hr : Band R j) (hj : R.card ≤ j) : modulus R ≤ height j := by
  calc
    _ ≤ ∏ _p ∈ R, 2^(1024*j) := prod_le_prod (fun p h => (hr p h).2.2.le)
    _ = (2^(1024*j))^R.card := prod_const _
    _ ≤ (2^(1024*j))^j := Nat.pow_le_pow_right (by positivity) hj
    _ = _ := by rw [height, ← pow_mul]

theorem Band.clean_pos (hr : Band R j) : 0 < clean R := by
  apply prod_pos
  intro p ht
  have hp : (1:ℝ) < p := by exact_mod_cast (hr p ht).1.one_lt
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)

theorem Band.clean_le (hr : Band R j) : clean R ≤ 1 := by
  apply prod_le_one₀
  · intro p ht
    have hp : (1:ℝ) < p := by exact_mod_cast (hr p ht).1.one_lt
    exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hp)).mpr hp.le)
  · exact fun p _ => sub_le_self _ (by positivity)

private theorem Band.support (hr : Band R j) (hp : p.Prime) (h : p ∣ modulus R) : p ∈ R := by
  obtain ⟨q,hq,rfl⟩ := prime_in_product (f := id) (fun p ht => (hr p ht).1) hp h
  exact hq

theorem Band.count (hr : Band R j) :
    (R.powerset.filter (fun S => S.card ≤ j)).card ≤ height j := by
  have hcard : (Icc 1 (height j)).card = height j := by simp [Nat.card_Icc]
  refine le_trans ?_ hcard.le
  apply card_le_card_of_injOn modulus
  · intro S hs
    obtain ⟨hs,hj⟩ := mem_filter.mp hs
    have h := hr.subset (mem_powerset.mp hs)
    exact mem_Icc.mpr ⟨h.pos,h.bound hj⟩
  · intro S hs Q hq he
    have hS := hr.subset (mem_powerset.mp (mem_filter.mp hs).1)
    have hQ := hr.subset (mem_powerset.mp (mem_filter.mp hq).1)
    ext p
    constructor
    · intro h
      apply hQ.support (hS p h).1
      rw [← he]
      exact dvd_prod_of_mem id h
    · intro h
      apply hS.support (hQ p h).1
      rw [he]
      exact dvd_prod_of_mem id h

/-- A term of degree j is amplified by c^j. Bernoulli's inequality
controls the whole product by the c-th power of the normalization. -/
theorem Band.rankin (hr : Band R j) (c : ℕ) :
    (c:ℝ)^j * (∑ S ∈ R.powerset.filter (fun S => S.card = j), den S) ≤
      (∏ p ∈ R, (1 - 1 / (p:ℝ))⁻¹)^c := by
  rw [mul_sum]
  calc
    _ = ∑ S ∈ R.powerset.filter (fun S => S.card = j),
        ∏ p ∈ S, (c:ℝ) * (1 / (p:ℝ)) := by
      apply sum_congr rfl
      intro S hs
      rw [prod_mul_distrib, prod_const, (mem_filter.mp hs).2, prod_div_distrib,
        prod_const_one, den, modulus, Nat.cast_prod]
    _ ≤ ∑ S ∈ R.powerset, ∏ p ∈ S, (c:ℝ) * (1 / (p:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
    _ = ∏ p ∈ R, (1 + (c:ℝ) * (1 / (p:ℝ))) := (prod_one_add _).symm
    _ ≤ ∏ p ∈ R, ((1 - 1 / (p:ℝ))⁻¹)^c := by
      apply prod_le_prod₀ (by intros; positivity)
      intro p ht
      have hp : (1:ℝ) < p := by exact_mod_cast (hr p ht).1.one_lt
      have hx : 0 < 1 - 1 / (p:ℝ) := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
      have hu : 1 + 1 / (p:ℝ) ≤ (1 - 1 / (p:ℝ))⁻¹ := by
        rw [← one_div (1 - 1 / (p:ℝ)), le_div_iff₀ hx]
        nlinarith [sq_nonneg (1 / (p:ℝ))]
      have hnn : 0 ≤ 1 / (p:ℝ) := by positivity
      exact (one_add_mul_le_pow (by linarith only [hnn] : -2 ≤ 1 / (p:ℝ)) c).trans
        (pow_le_pow_left₀ (by positivity) hu c)
    _ = _ := prod_pow _ _ _

theorem Band.tail (hr : Band R j) (hj : 5 ≤ j) (b : ℕ) :
    (∑ S ∈ R.powerset.filter (fun S => S.card = j), den S) ≤
      ((2:ℝ)^160)^(2^b : ℕ) / (2:ℝ)^(b*j) := by
  have hn := PrimeWeights.normalization hj hr
  have ht := (hr.rankin (2^b)).trans
    (pow_le_pow_left₀ (zero_le_one.trans hn.1) hn.2 _)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at ht
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact ht

/-- E bounds one rounding error. V multiplies the density of the
last layer. -/
def charge (j : ℕ) (E V : ℝ) (S : Finset ℕ) :=
  (if S.card ≤ j then E else 0) + (if S.card = j then V * den S else 0)

theorem charge_nonneg (hE : 0 ≤ E) (hV : 0 ≤ V) (S : Finset ℕ) :
    0 ≤ charge j E V S := by
  unfold charge
  have hn := den_nonneg S
  split_ifs <;> positivity

theorem Band.budget (hr : Band R j) (hj : 5 ≤ j) (b : ℕ) (hE : 0 ≤ E) (hV : 0 ≤ V) :
    (∑ S ∈ R.powerset, charge j E V S) ≤ (height j : ℝ) * E +
      V * (((2:ℝ)^160)^(2^b : ℕ) / (2:ℝ)^(b*j)) := by
  unfold charge
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr.count) hE)
    (mul_le_mul_of_nonneg_left (hr.tail hj b) hV)

end
end GN06.Arc.Sieve
