import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part13Damage
-- SPDX-License-Identifier: Apache-2.0

-- Chamber
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

structure Chamber (r : Regime p (Fintype.card K)) (c : ℝ) (n : ℕ) : Prop
    extends FlatStage r n where
  control : GapControl r c n
  low : 0 < c
  small : 100*c ≤ 1
  reach_small : r.reach n^2 ≤ n
  reach_gap : 2*(r.reach n) ≤ n

lemma Regime.chamber (r : Regime p (Fintype.card K)) (hc : 0 < c) (hc' : 100*c ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Chamber r c n := by
  filter_upwards [r.flat_ready,gap_control r hc,r.reach_tiny 2] with n h h' he
  exact ⟨h,h',hc,hc',by omega,(Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) _)).trans he⟩

lemma trivial_class (hF : F ∈ monics K j) : classSet 1 F j 0 = monics K j := by
  ext G
  rw [mem_class]
  exact ⟨fun he => he.1,fun hg => ⟨hg,one_dvd _,by simpa using degree_between hg hF⟩⟩

lemma Flat.bare (t : FieldStage r n) (hf : Flat r n j α) :
    |∑ F ∈ monics K j, α F| ≤ (Fintype.card K:ℝ)^j/((n:ℝ)+1)^5 := by
  have hm : (X:K[X])^j ∈ monics K j := mem_monics.mpr ⟨monic_X_pow _,natDegree_X_pow j⟩
  have he := hf 1 _ 0 one_ne_zero hm (by simp)
  rw [trivial_class hm,Regime.apLoss,show (r.order n)^2=r.quad n from rfl,r.factor_pow] at he
  refine he.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact (pow_le_pow_left₀ (by positivity) t.n_size _).trans
    (pow_le_pow_right₀ t.factor_one (by decide))

lemma Chamber.type_one (t : Chamber r c n) (h0 : shape 0 n 0 s h)
    (hm : A.Monic) (he : A.natDegree+j=n) (hj : 3*n ≤ 4*j) (lam : Bool) :
    |∑ F ∈ hard (obstacle (shift s h) (r.zone n)) j, r.hitSign n lam s h (A*F)| ≤
      (Fintype.card K:ℝ)^j/((n:ℝ)+1)^5 := by
  have hu := (t.shifted s h A j h0 hm he hj lam).bare t.toFieldStage
  rw [hard,sum_filter]
  exact hu

end
end ShiftFactor

-- PairSum
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

variable {U : Finset (K[X])} {φ : K[X] → ℝ}

omit [Fintype K] [DecidableEq K] in
lemma rough_mul (hU : PrimeSet U) :
    Rough U (A*B) ↔ Rough U A ∧ Rough U B := by
  refine ⟨fun h => ⟨fun _ hp hd => h _ hp (dvd_mul_of_dvd_left hd B),
    fun _ hp hd => h _ hp (dvd_mul_of_dvd_right hd A)⟩,?_⟩
  exact fun h P hp hd => ((hU P hp).2.prime.dvd_or_dvd hd).elim (h.1 P hp) (h.2 P hp)

omit [Fintype K] [DecidableEq K] in
lemma sift_small (hf : ∀ F, |α F| ≤ 1) (U : Finset (K[X])) (F : K[X]) :
    |sift U α F| ≤ 1 := by
  unfold sift
  split
  · exact hf _
  norm_num

lemma sift_screen (r : Regime p (Fintype.card K)) (n : ℕ) (H : K[X]) (α : K[X] → ℝ) :
    Screened r n H (sift (obstacle H (r.zone n)) α) := by
  intro F hf
  by_contra hh
  exact hf (ite_eq_right hh)

lemma swap_pair (a j : ℕ) (α β φ : K[X] → ℝ) :
    pair a j α β φ = pair j a β α φ := by
  unfold pair
  rw [sum_comm]
  exact sum_congr rfl fun F _ => sum_congr rfl fun M _ => by rw [mul_comm M F,mul_comm (α M)]

lemma sift_pair (a j : ℕ) (U : Finset (K[X])) (α β φ : K[X] → ℝ) :
    pair a j (sift U α) (sift U β) φ =
      ∑ M ∈ hard U a, ∑ F ∈ hard U j, α M * β F * φ (M*F) := by
  unfold pair hard
  rw [sum_filter]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_filter]
  by_cases hM : Rough U M
  · rw [ite_eq_left hM]
    refine sum_congr rfl fun F _ => ?_
    simp only [sift,ite_eq_left hM]
    split <;> simp
  simp [sift,hM]

lemma hit_le (r : Regime p (Fintype.card K)) (n : ℕ) (lam : Bool) (s : K) (h F : K[X]) :
    |r.hitSign n lam s h F| ≤ 1 := p.entry_le ..

lemma simple_pair (hp : ∀ F, |φ F| ≤ 1) (a j : ℕ) (α β : K[X] → ℝ) :
    |pair a j α β φ| ≤ (∑ M ∈ monics K a, |α M|)*(∑ F ∈ monics K j, |β F|) := by
  unfold pair
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun M _ => (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun F _ => ?_
  rw [abs_mul,abs_mul]
  exact mul_le_of_le_one_right (by positivity) (hp _)

end
end ShiftFactor
