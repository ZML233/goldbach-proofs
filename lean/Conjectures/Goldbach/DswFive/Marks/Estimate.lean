import Conjectures.Goldbach.DswFive.Marks.Marked
-- SPDX-License-Identifier: Apache-2.0

/-! ## Pair -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


structure Coeff (L : Poly → Poly) (b : Poly → Poly → ℝ) : Prop where
  bound : ∀ T J, |b T J| ≤ 1
  specified : ∀ T J, b T J ≠ 0 → L (T*J) = T

def strand (a : 𝓚) (y v u h₂ : ℕ) (h : Poly) (b : Poly → Poly → ℝ) (T X : Poly) : ℝ :=
  ∑ E ∈ Slice.outer v h, ∑ J ∈ Slice.marks y u h, b T J *
    Slice.sign y h₂ h E (T*J) (C (-a)*X)

def pair (a : 𝓚) (y v w u e j : ℕ) (h : Poly) (b : Poly → Poly → ℝ) (T : Poly) : ℝ :=
  ∑ X ∈ Slice.support y e, strand a y v w (j-w) h b T X * strand a y v u (j-u) h b T X

theorem pair_swap (a : 𝓚) (y v w u e j : ℕ) (h : Poly) (b : Poly → Poly → ℝ) (T : Poly) :
    pair a y v w u e j h b T = pair a y v u w e j h b T :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem pair_expand (a : 𝓚) (y v w u e j : ℕ) (h : Poly) (b : Poly → Poly → ℝ) (T : Poly) :
    pair a y v w u e j h b T = ∑ q ∈ Slice.rows y v w u h, (b T q.J * b T q.M) *
      ∑ X ∈ Slice.support y e, factor T y (j-w) (j-u) h q (C (-a)*X) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  unfold pair
  refine sum_congr rfl fun X _ => ?_
  rw [Slice.sum_rows,strand,strand]
  simp_rw [sum_mul,mul_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun D _ => sum_congr rfl fun J _ => sum_congr rfl fun M _ =>
    by dsimp only [factor]; ring

theorem force {t y h₁ h₂ : ℕ} {q : Duo} {h T X : Poly} (ht : T ∈ Slice.outer t h)
    (hg : factor T y h₁ h₂ h q X ≠ 0) : T ∣ q.E-q.D := by
  obtain ⟨Y,_,hl,_⟩ := Slice.sign_witness (left_ne_zero_of_mul hg)
  obtain ⟨Z,_,hr,_⟩ := Slice.sign_witness (right_ne_zero_of_mul hg)
  exact (mem_filter.mp ht).2.dvd_of_dvd_mul_left
    ⟨q.E*q.M*Z-q.D*q.J*Y,by linear_combination q.D*hl-q.E*hr⟩

theorem pair_point {a : 𝓚} {y t e h₁ h₂ : ℕ} {h T : Poly} {L : Poly → Poly}
    {b : Poly → Poly → ℝ} (hb : Coeff L b) (ht : T ∈ Slice.outer t h) (q : Duo) :
    |(b T q.J * b T q.M) * ∑ X ∈ Slice.support y e, factor T y h₁ h₂ h q (C (-a)*X)| ≤
      (if q.D=q.E then line T a y h₁ h₂ e h q else 0) +
      active L t a y h₁ h₂ e h q T := by
  rw [abs_mul,abs_mul]
  have hle : |b T q.J| * |b T q.M| ≤ 1 := (mul_le_mul
    (hb.bound _ _) (hb.bound _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hn := active_nonneg L t a y h₁ h₂ e h q T
  by_cases hd : q.D=q.E
  · rw [ite_eq_left hd]
    exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans (le_add_of_nonneg_right hn)
  rw [ite_eq_right hd,zero_add]
  by_cases hm : b T q.M=0
  · rw [hm,abs_zero,mul_zero,zero_mul]
    exact hn
  by_cases hx : T ∣ q.E-q.D
  · have hr : ready L t T q := ⟨Ne.symm hd,(mem_filter.mp ht).1,hx,hb.specified _ _ hm⟩
    rw [active,ite_eq_left hr]
    exact mul_le_of_le_one_left (abs_nonneg _) hle
  have hz (X : Poly) : factor T y h₁ h₂ h q (C (-a)*X) = 0 :=
    Classical.byContradiction fun he => hx (force ht he)
  simp only [hz,sum_const_zero,abs_zero,mul_zero]
  exact hn

theorem pair_bound {d v y t K : ℕ} {L : Poly → Poly} {b : Poly → Poly → ℝ}
    (hk : v/(d+1) ≤ K) (ht : d < t) (hb : Coeff L b) (a : 𝓚) (w u e j : ℕ) (h : Poly) :
    (∑ T ∈ Slice.outer t h, |pair a y v w u e j h b T|) ≤
      (∑ T ∈ Slice.outer t h, ∑ q ∈ Slice.rows y v w u h,
        if q.D=q.E then line T a y (j-w) (j-u) e h q else 0) +
      ∑ i ∈ range (2^K), ∑ q ∈ Slice.rows y v w u h,
        active L t a y (j-w) (j-u) e h q (atIndex d i q.E q.D) := by
  have hT (T : Poly) (ht' : T ∈ Slice.outer t h) :
      |pair a y v w u e j h b T| ≤
      (∑ q ∈ Slice.rows y v w u h, if q.D=q.E then line T a y (j-w) (j-u) e h q else 0) +
      ∑ q ∈ Slice.rows y v w u h, active L t a y (j-w) (j-u) e h q T := by
    rw [pair_expand,← sum_add_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => pair_point hb ht' q)
  refine (sum_le_sum hT).trans ?_
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  rw [sum_comm, sum_comm (s := range (2^K))]
  exact sum_le_sum fun q hq => group_indices hq hk ht L a _ _ _

end DswLeastPrime.Mark
end
end

/-! ## Charge -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


def cost (d i t y v w u : ℕ) (h : Poly) : ℝ :=
  ∑ q ∈ Slice.rows y v w u h,
    if t=(atIndex d i q.E q.D).natDegree then Slice.correction y q else 0

theorem cost_sum {y v w u : ℕ} (h : Poly) (d i : ℕ) (I : Finset ℕ)
    (hy : 0 < y) (hv : y < v) (hw : 0 < w) (hu : 0 < u) :
    ∑ t ∈ I, cost d i t y v w u h ≤
      (𝓺:ℝ)^(2*v+u+w) * (1001 * Real.exp 9) / (y:ℝ)^4 := by
  unfold cost
  rw [sum_comm]
  refine le_trans ?_ (Slice.rows_extra h hy hv hw hu)
  refine sum_le_sum fun q _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact Slice.correction_nonneg _ _

theorem selection (L : Poly → Poly) (d i t y v w u e h₁ h₂ : ℕ) (a : 𝓚) (h : Poly) :
    letI := selector L d i t
    (∑ q ∈ (Slice.rows y v w u h).filter (usable a y v w u e h₁ h₂ h),
      Slice.correction y q) ≤ cost d i t y v w u h := by
  let _ := selector L d i t
  rw [sum_filter]
  refine sum_le_sum fun q _ => ?_
  split
  · rename_i hq
    obtain ⟨X,Y,Z,_,hh⟩ := hq
    have ht : t = (atIndex d i q.E q.D).natDegree := (mem_primes.mp hh.clean.fixed).2.2.symm
    rw [ite_eq_left ht]
  · split
    · exact Slice.correction_nonneg _ _
    · exact le_rfl

section
variable [τ : TagChoice baseChar]
theorem split_active (a : 𝓚) (y v w u e h₁ h₂ : ℕ) (h : Poly) :
    (∑ q ∈ Slice.rows y v w u h, active τ.recover τ.len a y h₁ h₂ e h q q.tag) ≤
    (∑ q ∈ (Slice.rows y v w u h).filter (usable a y v w u e h₁ h₂ h),
      line q.tag a y h₁ h₂ e h q) +
    ∑ q ∈ Slice.rows y v w u h, rejected a y v w u e h₁ h₂ h q := by
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  unfold active rejected
  have hh : 0 ≤ line q.tag a y h₁ h₂ e h q := abs_nonneg _
  by_cases hv : usable a y v w u e h₁ h₂ h q <;>
    by_cases hr : ready τ.recover τ.len q.tag q <;> simp [hv,hr,hh]
end

theorem charge {n y e v w u h₁ h₂ Q m d i t : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    {L : Poly → Poly} {η ξ : ℝ} (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n)
    (hy : 1 ≤ y) (hyt : y < t) (htv : t ≤ v) (hvu : v ≤ u+t)
    (hl : v+e ≤ n) (he : t+y ≤ e) (hQ : n / (y + 1) ≤ Q)
    (g : Fits t v w u e h₁ h₂ m) (hη : 0 ≤ η)
    (est : letI := selector L d i t
           TaggedEstimate v u w m h₁ h₂ y y η ξ) :
    (𝓺:ℝ)^t * (∑ q ∈ Slice.rows y v w u h,
      active L t a y h₁ h₂ e h q (atIndex d i q.E q.D)) ≤
    (𝓺:ℝ)^(e-u-w) * (((OddGoldbach.avoid y h)^2 * (y:ℝ) / euler 1) *
      cost d i t y v w u h) * η +
    (𝓺:ℝ)^(2*v+e)*ξ + (𝓺:ℝ)^(2*v+e-y)*(8*(n:ℝ)*((2:ℝ)^Q)^2) := by
  let _ := selector L d i t
  have hv := retain (h := h) ha g hy est hη
  have hr := reject (w := w) (h₁ := h₁) (h₂ := h₂) ha hh0 hh_deg hyt htv hvu hl he hQ
  have hs := selection L d i t y v w u e h₁ h₂ a h
  have hg := (split_active a y v w u e h₁ h₂ h).trans (add_le_add
    (hv.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (charge_nonneg _ _))
        (by positivity)) hη) le_rfl)) hr)
  refine (mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ (𝓺:ℝ)^t by positivity)).trans_eq ?_
  have hm := g.first
  change (𝓺:ℝ)^t * ((𝓺:ℝ)^m * _ * η + (𝓺:ℝ)^(m+2*v+u+w)*ξ +
    (𝓺:ℝ)^(2*v+e-(t+y)) * _) = _
  rw [show e-u-w=t+m by omega,show 2*v+e=t+(m+2*v+u+w) by omega,
    show t+(m+2*v+u+w)-y=t+(t+(m+2*v+u+w)-(t+y)) by omega,
    pow_add (𝓺:ℝ) t m,pow_add (𝓺:ℝ) t (m+2*v+u+w),
    pow_add (𝓺:ℝ) t (t+(m+2*v+u+w)-(t+y))]
  ring

end DswLeastPrime.Mark
end
end

/-! ## Total -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


def price (y : ℕ) (h : Poly) :=
  (1001 * Real.exp 9 / euler 1) * (OddGoldbach.avoid y h)^2 / (y:ℝ)^3

theorem price_nonneg (y : ℕ) (h : Poly) : 0 ≤ price y h := by
  have := euler_pos 1
  unfold price
  positivity

structure Room (n y v w u t : ℕ) : Prop where
  yt : y < t
  tv : t+y ≤ v
  vu : v ≤ u+t
  space : v+t+w+u+y ≤ n

def Estimates (n y v w u t : ℕ) (η : ℝ) : Prop :=
  ∀ [τ : TagChoice baseChar], τ.len=t →
    TaggedEstimate v u w (n-v-t-w-u) (n-t-w) (n-t-u) y y η (1/(n:ℝ)^10)

theorem pay {n y v t Q : ℕ} {R : ℝ} (hb : Slice.RareBudget n y Q)
    (hn : 1 ≤ n) (he : v+t+y ≤ n)
    (hr : R ≤ (1+8*(n:ℝ))*((2:ℝ)^Q)^2) :
    (𝓺:ℝ)^t * ((𝓺:ℝ)^(2*v+(n-v)-(t+y))*R) ≤
      (𝓺:ℝ)^(n+v) * (1/(n:ℝ)^10) := by
  rw [← mul_assoc,← pow_add,show t+(2*v+(n-v)-(t+y))=2*v+(n-v)-y by omega]
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
  rw [← mul_assoc, mul_comm ((𝓺:ℝ) ^ (2*v+(n-v)-y))]
  refine (hb.pay hn (by omega : y ≤ n-v) (by omega : 2*v+(n-v) ≤ n+v)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ order_gt_one_real.le (by omega))
    (by positivity)

theorem active_one {n y v w u Q t : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (L : Poly → Poly) (d i : ℕ) {η : ℝ} (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n)
    (hy : 1 ≤ y) (hQ : n / (y + 1) ≤ Q) (hb : Slice.RareBudget n y Q)
    (hr : Room n y v w u t) (hη : 0 ≤ η) (est : Estimates n y v w u t η) :
    (𝓺:ℝ)^t * (∑ q ∈ Slice.rows y v w u h,
      active L t a y (n-t-w) (n-t-u) (n-v) h q (atIndex d i q.E q.D)) ≤
    (𝓺:ℝ)^(n-v-u-w) * (((OddGoldbach.avoid y h)^2 * (y:ℝ) / euler 1) *
      cost d i t y v w u h) * η +
    (𝓺:ℝ)^(n+v) * (2*(1/(n:ℝ)^10)) := by
  obtain ⟨hyt,htv,hvu,hsp⟩ := hr
  have hg : Fits t v w u (n-v) (n-t-w) (n-t-u) (n-v-t-w-u) :=
    ⟨by omega,by omega,by omega⟩
  have hh := charge (L := L) (d := d) (i := i) ha hh0 hh_deg hy hyt (by omega) hvu
    (by omega) (by omega) hQ hg hη (est (τ := selector L d i t) rfl)
  refine hh.trans ?_
  have hp := pay (R := 8*(n:ℝ)*((2:ℝ)^Q)^2) hb (by omega) (by omega : v+t+y ≤ n)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [← mul_assoc,← pow_add,show t+(2*v+(n-v)-(t+y))=2*v+(n-v)-y by omega,
    show 2*v+(n-v)=n+v by omega] at hp
  rw [show 2*v+(n-v)=n+v by omega,add_assoc, two_mul,mul_add]
  exact add_le_add le_rfl (add_le_add le_rfl hp)

theorem price_bound {n y v w u : ℕ} {a : ℝ} {h : Poly}
    (hy : 0 < y) (hv : v+w+u ≤ n)
    (ha : a ≤ (𝓺:ℝ)^(2*v+u+w)*(1001 * Real.exp 9)/(y:ℝ)^4) :
    (𝓺:ℝ)^(n-v-u-w) * (((OddGoldbach.avoid y h)^2 * (y:ℝ) / euler 1) * a) ≤
      (𝓺:ℝ)^(n+v) * price y h := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (charge_nonneg _ _))
    (by positivity)).trans_eq ?_
  rw [show n+v=(n-v-u-w)+(2*v+u+w) by omega,pow_add (𝓺:ℝ) (n-v-u-w)]
  have := euler_pos 1
  unfold price
  field_simp

theorem active_total {n y v w u Q : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (L : Poly → Poly) (d i : ℕ) {η : ℝ} (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n)
    (hy : 1 ≤ y) (hv : y < v) (hu : 0 < u) (hw : 0 < w) (hsp : v+w+u ≤ n)
    (hQ : n / (y + 1) ≤ Q) (hb : Slice.RareBudget n y Q)
    {I : Finset ℕ} (hi : I.card ≤ n) (hη : 0 ≤ η)
    (est : ∀ t ∈ I, Room n y v w u t ∧ Estimates n y v w u t η) :
    (∑ t ∈ I, (𝓺:ℝ)^t * ∑ q ∈ Slice.rows y v w u h,
      active L t a y (n-t-w) (n-t-u) (n-v) h q (atIndex d i q.E q.D)) ≤
    (𝓺:ℝ)^(n+v) * (price y h * η + (n:ℝ) * (2*(1/(n:ℝ)^10))) := by
  refine (sum_le_sum fun t ht => active_one ha L d i hh0 hh_deg hy hQ hb
    (est t ht).1 hη (est t ht).2).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,
    mul_add ((𝓺:ℝ)^(n+v)),← mul_assoc ((𝓺:ℝ)^(n+v)) (price y h)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right
      (price_bound (h := h) hy hsp (cost_sum h d i I hy hv hw hu)) hη
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)) (by positivity)

end DswLeastPrime.Mark
end
end

/-! ## Bound -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


theorem pay_diag {n y v w u Q t : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (hh_deg : h.natDegree ≤ n) (hy : 1 ≤ y) (hQ : n / (y + 1) ≤ Q)
    (hr : Room n y v w u t) (hb : Slice.RareBudget n y Q) :
    (𝓺:ℝ)^t * (∑ T ∈ Slice.outer t h, ∑ q ∈ Slice.rows y v w u h,
      if q.D = q.E then line T a y (n-t-w) (n-t-u) (n-v) h q else 0) ≤
      (𝓺:ℝ)^(n+v) * (1/(n:ℝ)^10) := by
  obtain ⟨_,htv,_,hs⟩ := hr
  have hp : ((2:ℝ)^Q)^2 ≤ (1+8*(n:ℝ))*((2:ℝ)^Q)^2 :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (pay hb (by omega) (by omega : v+t+y ≤ n) hp)
  exact mul_le_mul_of_nonneg_left
    (diag_total ha hh_deg (by omega) htv (by omega) hQ) (by positivity)

def chargeSum (K n y : ℕ) (h : Poly) (η : ℝ) : ℝ :=
  (n:ℝ)*(1/(n:ℝ)^10) +
    (2:ℝ)^K * (price y h * η + (n:ℝ) * (2*(1/(n:ℝ)^10)))

theorem chargeSum_nonneg (K n y : ℕ) (h : Poly) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ chargeSum K n y h η := by
  have := price_nonneg y h
  unfold chargeSum
  positivity

theorem aggregate {n y v w u Q d K : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    {L : Poly → Poly} {b : Poly → Poly → ℝ} (hc : Coeff L b)
    {η : ℝ} (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n)
    (hy : 1 ≤ y) (hu : 0 < u) (hw : 0 < w)
    (hk : v/(d+1) ≤ K) (hQ : n / (y + 1) ≤ Q) (hb : Slice.RareBudget n y Q)
    {I : Finset ℕ} (hi : I.card ≤ n) (hη : 0 ≤ η)
    (est : ∀ t ∈ I, d < t ∧ Room n y v w u t ∧ Estimates n y v w u t η) :
    (∑ t ∈ I, (𝓺:ℝ)^t * ∑ T ∈ Slice.outer t h,
      |pair a y v w u (n-v) (n-t) h b T|) ≤
    (𝓺:ℝ)^(n+v) * chargeSum K n y h η := by
  rcases I.eq_empty_or_nonempty with hi'|⟨t₀,ht₀⟩
  · rw [hi',sum_empty]
    exact mul_nonneg (by positivity) (chargeSum_nonneg K n y h hη)
  obtain ⟨hyt,htv,_,hsp⟩ := (est t₀ ht₀).2.1
  have hvy : y < v := by omega
  have hroom : v+w+u ≤ n := by omega
  refine (sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
    (pair_bound hk (est t ht).1 hc a w u (n-v) (n-t) h)
    (show (0:ℝ) ≤ (𝓺:ℝ)^t by positivity)).trans ?_
  simp only [mul_add ((𝓺:ℝ)^_),sum_add_distrib]
  unfold chargeSum
  rw [mul_add ((𝓺:ℝ)^(n+v))]
  apply add_le_add
  · refine (sum_le_sum fun t ht => pay_diag ha hh_deg hy hQ (est t ht).2.1 hb).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)) (by positivity)
  · simp_rw [mul_sum (s := range (2^K))]
    rw [sum_comm]
    refine (sum_le_sum fun i _ => active_total ha L d i hh0 hh_deg hy hvy hu hw hroom
      hQ hb hi hη (fun t ht => (est t ht).2)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm]

end DswLeastPrime.Mark
end
end

/-! ## Square -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


/-- General weighted forms are needed since the choice of the large
factor in either mark may depend on the remaining factors. -/
def cell (a : 𝓚) (n y v t u : ℕ) (h : Poly) (b c : Poly → Poly → ℝ)
    (T : Poly) : ℝ :=
  ∑ X ∈ Slice.support y (n-v), c T X * strand a y v u (n-t-u) h b T X

def corr (a : 𝓚) (n y v t w u : ℕ) (h : Poly) (b : Poly → Poly → ℝ) : ℝ :=
  (𝓺:ℝ)^t * ∑ T ∈ Slice.outer t h, |pair a y v w u (n-v) (n-t) h b T|

theorem corr_nonneg (a : 𝓚) (n y v t w u : ℕ) (h : Poly) (b : Poly → Poly → ℝ) :
    0 ≤ corr a n y v t w u h b :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)

theorem corr_swap (a : 𝓚) (n y v t w u : ℕ) (h : Poly) (b : Poly → Poly → ℝ) :
    corr a n y v t w u h b = corr a n y v t u w h b := by
  unfold corr
  exact congrArg (_ * ·) (sum_congr rfl fun T _ => congrArg abs (pair_swap _ _ _ _ _ _ _ _ _ _))

theorem square_inner {n y v t : ℕ} {a : 𝓚} {h T : Poly} {b c : Poly → Poly → ℝ}
    (U : Finset ℕ) (hc : ∀ T X, |c T X| ≤ 1) :
    (∑ u ∈ U, cell a n y v t u h b c T)^2 ≤
      ((Slice.support y (n-v)).card:ℝ) *
        ∑ w ∈ U, ∑ u ∈ U, |pair a y v w u (n-v) (n-t) h b T| := by
  let H (X : Poly) := ∑ u ∈ U, strand a y v u (n-t-u) h b T X
  have he : ∑ u ∈ U, cell a n y v t u h b c T =
      ∑ X ∈ Slice.support y (n-v), c T X * H X := by
    unfold cell
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  have hs : ∑ X ∈ Slice.support y (n-v), (c T X)^2 ≤
      ((Slice.support y (n-v)).card:ℝ) := by
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun X _ => ?_).trans_eq (by simp)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hc _ _)
  have hh : ∑ X ∈ Slice.support y (n-v), (H X)^2 =
      ∑ w ∈ U, ∑ u ∈ U, pair a y v w u (n-v) (n-t) h b T := by
    simp_rw [H,sq,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hs ?_ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  rw [hh]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_abs_self _

theorem square_fixed {n y v t : ℕ} {a : 𝓚} {h : Poly} {b c : Poly → Poly → ℝ}
    (U : Finset ℕ) (hc : ∀ T X, |c T X| ≤ 1) :
    (∑ T ∈ Slice.outer t h, ∑ u ∈ U, cell a n y v t u h b c T)^2 ≤
      (((Slice.outer t h).card:ℝ)/(𝓺:ℝ)^t) *
      (((Slice.support y (n-v)).card:ℝ) * ∑ w ∈ U, ∑ u ∈ U, corr a n y v t w u h b) := by
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul (Slice.outer t h)
    (fun _ _ => Nat.cast_nonneg (α := ℝ) (Slice.support y (n-v)).card)
    (fun T _ => sum_nonneg fun w (_ : w ∈ U) => sum_nonneg fun u (_ : u ∈ U) =>
      abs_nonneg (pair a y v w u (n-v) (n-t) h b T))
    (fun _ _ => square_inner U hc)
  refine hs.trans_eq ?_
  rw [sum_const,nsmul_eq_mul,sum_comm (s := Slice.outer t h)]
  simp_rw [sum_comm (s := Slice.outer t h) (t := U)]
  unfold corr
  simp_rw [← mul_sum]
  field_simp

theorem outer_ratio {d t : ℕ} (h : Poly) (ht : d < t) :
    ((Slice.outer t h).card:ℝ)/(𝓺:ℝ)^t ≤ 1/((d:ℝ)+1) := by
  have hs : ((Slice.outer t h).card:ℝ) ≤ (𝓺:ℝ)^t/(t:ℝ) :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (duo_primes (by omega))
  rw [div_le_iff₀ (by positivity),one_div,inv_mul_eq_div]
  refine hs.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact_mod_cast ht

end DswLeastPrime.Mark
end
end

/-! ## Cauchy -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


def indices (I : Finset ℕ) (U : ℕ → Finset ℕ) (w u : ℕ) : Finset ℕ :=
  I.filter fun t => w ∈ U t ∧ u ∈ U t

theorem indices_swap (I : Finset ℕ) (U : ℕ → Finset ℕ) (w u : ℕ) :
    indices I U w u = indices I U u w := by
  ext
  simp only [indices,mem_filter,and_comm]

theorem exchange {I J : Finset ℕ} {U : ℕ → Finset ℕ} (h : ∀ t ∈ I, U t ⊆ J)
    (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ t ∈ I, ∑ w ∈ U t, ∑ u ∈ U t, f t w u) =
      ∑ w ∈ J, ∑ u ∈ J, ∑ t ∈ indices I U w u, f t w u := by
  unfold indices
  simp_rw [sum_filter]
  simp_rw [sum_comm (s := J) (t := I)]
  refine sum_congr rfl fun t ht => ?_
  have he : J.filter (· ∈ U t) = U t := by
    ext x
    rw [mem_filter]
    exact ⟨fun hx => hx.2, fun hx => ⟨h t ht hx,hx⟩⟩
  calc
    _ = ∑ w ∈ J, if w ∈ U t then ∑ u ∈ U t, f t w u else 0 := by
      rw [← sum_filter,he]
    _ = _ := by
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : w ∈ U t
      · simp only [hw,true_and,ite_true]
        rw [← sum_filter,he]
      · simp [hw]

theorem size_ratio {n G t : ℕ} (hg : 0 < G) (hn : 0 < n)
    (h : Poly) (ht : n/G < t) :
    ((Slice.outer t h).card:ℝ)/(𝓺:ℝ)^t ≤ (G:ℝ)/(n:ℝ) := by
  refine (outer_ratio h ht).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (G:ℝ)]
  have hh := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self (n/G))
  exact_mod_cast hh.le

theorem square {n y v G : ℕ} {a : 𝓚} {h : Poly} {b c : Poly → Poly → ℝ}
    {I J : Finset ℕ} {U : ℕ → Finset ℕ} (hg : 0 < G) (hn : 0 < n)
    (hi : I.card ≤ n) (ht : ∀ t ∈ I, n/G < t) (hu : ∀ t ∈ I, U t ⊆ J)
    (hc : ∀ T X, |c T X| ≤ 1) :
    |∑ t ∈ I, ∑ T ∈ Slice.outer t h, ∑ u ∈ U t, cell a n y v t u h b c T|^2 ≤
      (G:ℝ) * (((Slice.support y (n-v)).card:ℝ) *
        ∑ w ∈ J, ∑ u ∈ J, ∑ t ∈ indices I U w u, corr a n y v t w u h b) := by
  let F (t : ℕ) := ((Slice.outer t h).card:ℝ)/(𝓺:ℝ)^t
  let H (t : ℕ) := ((Slice.support y (n-v)).card:ℝ) *
    ∑ w ∈ U t, ∑ u ∈ U t, corr a n y v t w u h b
  have hf : ∑ t ∈ I, F t ≤ (G:ℝ) := by
    refine (sum_le_sum fun t ht' => size_ratio hg hn h (ht t ht')).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)).trans_eq ?_
    field_simp
  have hh (t : ℕ) (_ : t ∈ I) : 0 ≤ H t := mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => corr_nonneg _ _ _ _ _ _ _ _ _)
  rw [sq_abs]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul I (f := F)
    (fun t _ => by unfold F; positivity) hh (fun t _ => square_fixed (U t) hc)).trans ?_
  refine (mul_le_mul_of_nonneg_right hf (sum_nonneg hh)).trans_eq ?_
  unfold H
  rw [← mul_sum,exchange hu]

end DswLeastPrime.Mark
end
end

/-! ## Scale -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


def pieces (G : ℕ) := 32*𝓹*G

theorem pieces_pos {G : ℕ} (hg : 0 < G) : 0 < pieces G := by
  have := char_pos
  unfold pieces
  positivity

structure Span (n G v t u : ℕ) : Prop where
  positive : 0 < u
  lower : n/G < t
  gap : t+n/G ≤ v
  order : v ≤ t+u
  upper : v+t+2*u+n/G ≤ n

def ValidScale (n G y : ℕ) (κ : ℝ) : Prop :=
  ∀ [τ : TagChoice baseChar], ∀ v u w m h₁ h₂ : ℕ,
    τ.len ≤ v ∧ v ≤ u+τ.len → u + Nat.sqrt n ≤ w → v + u + w + m + τ.len = n →
    (𝓹 - 1) * (w - u) + 30 * (𝓹 * (n / pieces G)) ≤ m →
    v + u + m ≤ h₁ → h₁ ≤ v + u + m + 1 →
    v + w + m ≤ h₂ → h₂ ≤ v + w + m + 1 →
    TaggedEstimate v u w m h₁ h₂ y y ((2:ℝ)^10*κ^10) (1/(n:ℝ)^10)

structure Scale (n G y Q : ℕ) (κ : ℝ) : Prop where
  pos : 0 < G
  npos : 1 ≤ n
  kpos : 0 < κ
  cutoff : 1 ≤ y
  frac : κ/2*(n:ℝ) ≤ y
  room : 3+8*y+𝓹*y ≤ n/G
  count : n/(y+1) ≤ Q
  rare : Slice.RareBudget n y Q
  absolute : ∀ h : Poly, (n:ℝ)*(1/(n:ℝ)^10) ≤ price y h * κ^10
  close : 2*(Nat.sqrt n:ℝ)*triFactor 0 ≤ (n:ℝ)*κ^10
  cancel : ValidScale n G y κ

variable {n G y v t w u Q : ℕ} {κ : ℝ}

theorem Scale.small (hs : Scale n G y Q κ) : y ≤ n/G := by
  have := hs.room
  omega

theorem Scale.sufficient (hs : Scale n G y Q κ) (hu : Span n G v t u)
    (hw : Span n G v t w) : Room n y v w u t := by
  obtain ⟨_,hlo,hgap,ho,hup⟩ := hu
  have := hw.upper
  have := hs.small
  constructor <;> omega

theorem narrow (hn : w ≤ u+n/pieces G) :
    (𝓹-1)*(w-u)+30*(𝓹*(n/pieces G)) ≤ n/G := by
  have ha : 32*(𝓹*(n/pieces G)) ≤ n/G := by
    unfold pieces
    rw [← mul_assoc, Nat.mul_comm (32*𝓹) G, ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have hb : (𝓹-1)*(w-u) ≤ 𝓹*(n/pieces G) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact hn))
  omega

def rate (n w u : ℕ) (κ : ℝ) : ℝ :=
  if Slice.Near n w u then triFactor 0 else (2:ℝ)^10*κ^10

theorem rate_nonneg (n w u : ℕ) (κ : ℝ) : 0 ≤ rate n w u κ := by
  unfold rate
  split
  · exact (triFactor_pos _).le
  · positivity

theorem Scale.est (hs : Scale n G y Q κ) (hu : Span n G v t u)
    (hw : Span n G v t w) (huw : u ≤ w) (hd : w ≤ u+n/pieces G) :
    Estimates n y v w u t (rate n w u κ) := by
  intro τ ht
  have hy := hs.small
  have hl := hw.upper
  obtain ⟨_,_,hgap,ho,_⟩ := hu
  have hm : n/G ≤ n-v-t-w-u := by omega
  unfold rate
  split
  · have h : TaggedEstimate v u w (n-v-t-w-u) (n-t-w) (n-t-u) y y (triFactor 0) 0 :=
      Slice.tag_near_estimate (v := v) (w := w) (u := u)
        (h₁ := n-t-w) (h₂ := n-t-u) hs.cutoff (hs.room.trans hm)
    intro F S X Y Z hv f
    have he := h hv f
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by positivity) (by positivity)))
  · rename_i hh
    unfold Slice.Near at hh
    have hn := hs.npos
    have hsq : 1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by simpa using hn)
    intro F S X Y Z hv f
    exact hs.cancel v u w (n-v-t-w-u) (n-t-w) (n-t-u) ⟨by omega,by omega⟩ (by omega) (by omega)
      ((narrow hd).trans hm) (by omega) (by omega) (by omega) (by omega) hv f

end DswLeastPrime.Mark
end
end

/-! ## Large -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


theorem abs_eventually {κ : ℝ} (hκ0 : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ {y : ℕ}, 1 ≤ y → y ≤ n → ∀ h : Poly,
      (n:ℝ)*(1/(n:ℝ)^10) ≤ price y h * κ^10 := by
  let C_tri : ℝ := 1001*Real.exp 9/euler 1
  have he := euler_pos 1
  have hC_tri : 0 < C_tri := by unfold C_tri; positivity
  let c₀ : ℝ := C_tri * (euler 1) ^ 4 / 16
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(c₀*κ^10))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro y hy1 hyn h
  have hy_pos : (0:ℝ)<y := by exact_mod_cast hy1
  have hn_pos : (0:ℝ)<n := by exact_mod_cast hy1.trans hyn
  have hav_low : c₀ * κ ^ 10 / (n : ℝ) ^ 7 ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 10 := by
    have hav := avoid_lower_n hy1 hyn h
    have hsq : ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 ≤ (OddGoldbach.avoid y h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hav 2
    have hy3 : (y : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ hy_pos.le (by exact_mod_cast hyn) 3
    calc
      c₀ * κ ^ 10 / (n : ℝ) ^ 7
          = C_tri * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 / (n : ℝ) ^ 3 * κ ^ 10 := by
            unfold c₀; field_simp; ring
      _ ≤ C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 10 := by
            have h1 : C_tri * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 / (n : ℝ) ^ 3 ≤
                C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 := by
              refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC_tri.le)
                (by positivity)).trans ?_
              exact div_le_div_of_nonneg_left (mul_nonneg hC_tri.le (sq_nonneg _)) (by positivity) hy3
            exact mul_le_mul_of_nonneg_right h1 (by positivity)

  refine le_trans ?_ hav_low
  have ha : 1/(c₀*κ^10) ≤ (n:ℝ)^2 :=
    hN.le.trans ((Nat.cast_le.mpr hn).trans (le_self_pow₀
      (by exact_mod_cast (hy1.trans hyn)) (by decide)))
  rw [div_le_iff₀ (by positivity)] at ha
  field_simp
  linarith

theorem near_eventually {κ : ℝ} (hκ0 : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, 2*(Nat.sqrt n:ℝ)*triFactor 0 ≤ (n:ℝ)*κ^10 := by
  obtain ⟨C_near,hC_near⟩ := exists_nat_gt (2*triFactor 0/κ^10)
  filter_upwards [eventually_ge_atTop (C_near^2)] with n hn_near
  have h1 : 2 * triFactor 0 / κ ^ 10 ≤ (Nat.sqrt n : ℝ) := by
    have hsq : C_near ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
    exact hC_near.le.trans (by exact_mod_cast hsq)
  have h2 : 2 * triFactor 0 ≤ (Nat.sqrt n : ℝ) * κ ^ 10 := by
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h3 : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt n), pow_nonneg hκ0.le 10]


theorem floor_bound {κ : ℝ} (hκ : 0 < κ) {n Q : ℕ} (hq : 0 < Q)
    (hq' : 1/κ ≤ (Q:ℝ)) :
    n/Q ≤ ⌊κ*(n:ℝ)⌋₊ ∧ n/(⌊κ*(n:ℝ)⌋₊+1) ≤ Q := by
  have h1 : n/Q ≤ ⌊κ*(n:ℝ)⌋₊ := by
    apply Nat.le_floor
    have hr : 1 ≤ (Q:ℝ)*κ := (div_le_iff₀ hκ).mp hq'
    have hn : (Q:ℝ)*((n/Q:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n Q
    exact le_of_mul_le_mul_left
      (hn.trans (by rw [← mul_assoc]; exact le_mul_of_one_le_left (by positivity) hr))
      (by positivity)
  refine ⟨h1,?_⟩
  have h2 := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_of_le h1)
  rw [Nat.mul_comm] at h2
  exact ((Nat.div_lt_iff_lt_mul (by omega : 0 < ⌊κ*(n:ℝ)⌋₊+1)).mpr h2).le

theorem room_bound {κ : ℝ} (hκ : 0 < κ) {n G : ℕ} (hg : 0 < G)
    (hl : κ < 1/(((11+𝓹)*G:ℕ):ℝ)) (hy : 1 ≤ ⌊κ*(n:ℝ)⌋₊) :
    3+8*⌊κ*(n:ℝ)⌋₊+𝓹*⌊κ*(n:ℝ)⌋₊ ≤ n/G := by
  set y := ⌊κ*(n:ℝ)⌋₊
  have hq : 0 < ((11+𝓹)*G:ℕ) := by positivity
  have h1 := (lt_div_iff₀ (by positivity)).mp hl
  have h2 : (y:ℝ) * (((11+𝓹)*G:ℕ):ℝ) ≤ (n:ℝ) := by
    have h3 : (y:ℝ) ≤ κ*(n:ℝ) := Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (by positivity) h1.le
  have h3 : y*((11+𝓹)*G) ≤ n := by exact_mod_cast h2
  rw [← Nat.mul_assoc,Nat.mul_comm y,Nat.add_mul] at h3
  exact (Nat.le_div_iff_mul_le hg).mpr ((Nat.mul_le_mul_right G (by omega :
    3+8*y+𝓹*y ≤ 11*y+𝓹*y)).trans h3)

theorem exists_scale {G : ℕ} (hg : 0 < G) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∀ᶠ n : ℕ in atTop, ∃ Q, Scale n G ⌊κ*(n:ℝ)⌋₊ Q κ := by
  obtain ⟨d,hd,he⟩ := tag_uniform (pieces G) 10 10 (pieces_pos hg)
  refine ⟨min d (1/(((11+𝓹)*G:ℕ):ℝ)),by positivity,fun κ hκ hk => ?_⟩
  obtain ⟨hd',hl⟩ := lt_min_iff.mp hk
  obtain ⟨N,hN⟩ := he κ hκ hd'
  let Q := ⌈1/κ⌉₊
  have hq : 0 < Q := by unfold Q; positivity
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop ⌈2/κ⌉₊,
    abs_eventually hκ,near_eventually hκ,Slice.rare_eventually hq] with n hn hn' ha hc hr
  have h1 : 2/κ ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn')
  have h2 : 2 ≤ κ*(n:ℝ) := by rwa [div_le_iff₀ hκ,mul_comm] at h1
  have hy : 1 ≤ ⌊κ*(n:ℝ)⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hs := room_bound hκ hg hl hy
  have hyn : ⌊κ*(n:ℝ)⌋₊ ≤ n := by
    have := Nat.div_le_self n G
    omega
  obtain ⟨hdv,hcount⟩ := floor_bound (n := n) hκ hq (Nat.le_ceil _)
  have hr' : Slice.RareBudget n ⌊κ*(n:ℝ)⌋₊ Q :=
    le_trans hr (pow_le_pow_right₀ order_gt_one_real.le hdv)
  exact ⟨Q,hg,hy.trans hyn,hκ,hy,half_kappa_n_le_y hκ h1,hs,hcount,
    hr',ha hy hyn,hc,hN n hn⟩

end DswLeastPrime.Mark
end
end

/-! ## Allow -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


def allowance (n w u : ℕ) (κ : ℝ) : ℝ :=
  1027*κ^10 + if Slice.Near n w u then triFactor 0 else 0

theorem allowance_swap (n w u : ℕ) (κ : ℝ) :
    allowance n w u κ = allowance n u w κ := by
  have he : Slice.Near n w u = Slice.Near n u w := propext and_comm
  unfold allowance
  simp only [he]

theorem allowance_nonneg (n w u : ℕ) (κ : ℝ) : 0 ≤ allowance n w u κ := by
  unfold allowance
  have := triFactor_pos 0
  split <;> positivity

variable {n G y v t w u Q : ℕ} {κ : ℝ}

theorem Scale.allow (hs : Scale n G y Q κ) (h : Poly) (w u : ℕ) :
    chargeSum G n y h (rate n w u κ) ≤
      (2:ℝ)^G * price y h * allowance n w u κ := by
  have hp := price_nonneg y h
  have hk : 0 ≤ price y h * κ^10 := by positivity
  have h1 := hs.absolute h
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2:ℝ)^G by positivity)
  have h3 := le_mul_of_one_le_left hk
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := G))
  have h4 : 0 ≤ (2:ℝ)^G * (price y h * κ^10) := by positivity
  unfold chargeSum allowance rate
  split <;> linarith only [h1,h2,h3,h4]

theorem index_count (hg : 0 < G) (hv : v ≤ n) : v/(n/G+1) ≤ G := by
  have ht := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self (n/G))
  rw [Nat.mul_comm] at ht
  exact ((Nat.div_lt_iff_lt_mul (Nat.succ_pos (n/G))).mpr (hv.trans_lt ht)).le

variable {a : 𝓚} {h : Poly} {L : Poly → Poly} {b : Poly → Poly → ℝ}
  {I J : Finset ℕ} {U : ℕ → Finset ℕ}

theorem Scale.ordered (hs : Scale n G y Q κ) (ha : a ≠ 0) (hc : Coeff L b)
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n)
    (hv : v ≤ n) (hi : I.card ≤ n)
    (hu : 0 < u) (hw : 0 < w) (huw : u ≤ w) (hd : w ≤ u+n/pieces G)
    (hsp : ∀ t ∈ I, ∀ j ∈ U t, Span n G v t j) :
    (∑ t ∈ indices I U w u, corr a n y v t w u h b) ≤
    (𝓺:ℝ)^(n+v) * ((2:ℝ)^G * price y h * allowance n w u κ) := by
  have hi' := (card_le_card (filter_subset (fun t => w ∈ U t ∧ u ∈ U t) I)).trans hi
  have ht (t : ℕ) (hT : t ∈ indices I U w u) :
      n/G < t ∧ Room n y v w u t ∧ Estimates n y v w u t (rate n w u κ) := by
    obtain ⟨ht',hw',hu'⟩ := mem_filter.mp hT
    have hl := hsp t ht' u hu'
    have hr := hsp t ht' w hw'
    exact ⟨hl.lower,hs.sufficient hl hr,hs.est hl hr huw hd⟩
  refine (aggregate ha hc hh0 hh_deg hs.cutoff hu hw (index_count hs.pos hv)
    hs.count hs.rare hi' (rate_nonneg n w u κ) ht).trans ?_
  exact mul_le_mul_of_nonneg_left (hs.allow h w u) (by positivity)

theorem Scale.both (hs : Scale n G y Q κ) (ha : a ≠ 0) (hc : Coeff L b)
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n)
    (hv : v ≤ n) (hi : I.card ≤ n)
    (hu : 0 < u) (hw : 0 < w) (hd : w ≤ u+n/pieces G) (hd' : u ≤ w+n/pieces G)
    (hsp : ∀ t ∈ I, ∀ j ∈ U t, Span n G v t j) :
    (∑ t ∈ indices I U w u, corr a n y v t w u h b) ≤
    (𝓺:ℝ)^(n+v) * ((2:ℝ)^G * price y h * allowance n w u κ) := by
  rcases le_total u w with hl|hr
  · exact hs.ordered ha hc hh0 hh_deg hv hi hu hw hl hd hsp
  rw [indices_swap,allowance_swap]
  simp_rw [corr_swap a n y v _ w u]
  exact hs.ordered ha hc hh0 hh_deg hv hi hw hu hr hd' hsp

end DswLeastPrime.Mark
end
end

/-! ## Band -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


variable {n G y v t w u Q : ℕ} {κ : ℝ} {a : 𝓚} {h : Poly}
  {L : Poly → Poly} {b c : Poly → Poly → ℝ}
  {I J : Finset ℕ} {U : ℕ → Finset ℕ}

theorem Scale.row_cost (hs : Scale n G y Q κ) (w : ℕ) (hj : J.card ≤ n) :
    (∑ u ∈ J, allowance n w u κ) ≤ 1028 * (n:ℝ)*κ^10 := by
  have hU_card : (J.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
  unfold allowance
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  have hnear_c : ((J.filter (Slice.Near n w)).card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
    have hsub : J.filter (Slice.Near n w) ⊆
        Ico (w - Nat.sqrt n) (w + Nat.sqrt n) := by
      intro u hu
      have hnr := (mem_filter.mp hu).2
      unfold Slice.Near at hnr
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have hnat : (J.filter (Slice.Near n w)).card ≤ 2 * Nat.sqrt n := by
      refine (card_le_card hsub).trans ?_
      rw [Nat.card_Ico]
      omega
    exact_mod_cast hnat
  have h1 : (J.card : ℝ) * (1027 * κ ^ 10) ≤ (n : ℝ) * (1027 * κ ^ 10) :=
    mul_le_mul_of_nonneg_right hU_card (by positivity)
  have h2 : ((J.filter (Slice.Near n w)).card : ℝ) * triFactor 0 ≤ (n : ℝ) * κ ^ 10 :=
    (mul_le_mul_of_nonneg_right hnear_c (triFactor_pos 0).le).trans hs.close
  linarith

theorem Scale.costs (hs : Scale n G y Q κ) (hj : J.card ≤ n) :
    (∑ w ∈ J, ∑ u ∈ J, allowance n w u κ) ≤ 1028 * (n:ℝ)^2*κ^10 := by
  refine (sum_le_sum fun w _ => hs.row_cost w hj).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)).trans_eq ?_
  ring

theorem Scale.double (hs : Scale n G y Q κ) (ha : a ≠ 0) (hc : Coeff L b)
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n) (hv : v ≤ n)
    (hi : I.card ≤ n) (hj : J.card ≤ n) (hp : ∀ u ∈ J, 0 < u)
    (hd : ∀ u ∈ J, ∀ w ∈ J, w ≤ u+n/pieces G)
    (hsp : ∀ t ∈ I, ∀ j ∈ U t, Span n G v t j) :
    (∑ w ∈ J, ∑ u ∈ J, ∑ t ∈ indices I U w u, corr a n y v t w u h b) ≤
      (𝓺:ℝ)^(n+v) * ((2:ℝ)^G * price y h * (1028 * (n:ℝ)^2 * κ^10)) := by
  refine (sum_le_sum fun w hw => sum_le_sum fun u hu =>
    hs.both ha hc hh0 hh_deg hv hi (hp u hu) (hp w hw) (hd u hu w hw) (hd w hw u hu) hsp).trans ?_
  simp_rw [← mul_sum]
  have := price_nonneg y h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs.costs hj)
    (by positivity)) (by positivity)

def major (G : ℕ) :=
  Real.sqrt ((G:ℝ)*(2:ℝ)^G*1028*(1001 * Real.exp 9 / euler 1))

theorem major_nonneg (G : ℕ) : 0 ≤ major G := Real.sqrt_nonneg _

theorem root (h : Poly) (hv : v ≤ n) :
    (G:ℝ) * (((𝓺:ℝ)^(n-v) / (y:ℝ)) *
      ((𝓺:ℝ)^(n+v) * ((2:ℝ)^G * price y h * (1028 * (n:ℝ)^2 * κ^10)))) =
    (major G * κ^5 * ((n:ℝ)/(y:ℝ)^2) * (𝓺:ℝ)^n * OddGoldbach.avoid y h)^2 := by
  have hpow : (𝓺:ℝ)^(n-v) * (𝓺:ℝ)^(n+v) = ((𝓺:ℝ)^n)^2 := by
    rw [← pow_add,sq,← pow_add,show n-v+(n+v)=n+n by omega]
  have he := euler_pos 1
  have hs : (major G)^2 = (G:ℝ)*(2:ℝ)^G*1028*(1001 * Real.exp 9 / euler 1) :=
    Real.sq_sqrt (by positivity)
  calc
    _ = (G:ℝ)*(2:ℝ)^G*1028*(1001 * Real.exp 9 / euler 1) * κ^10 *
        ((n:ℝ)^2/(y:ℝ)^4) * ((𝓺:ℝ)^(n-v)*(𝓺:ℝ)^(n+v)) * (OddGoldbach.avoid y h)^2 := by
          unfold price
          ring
    _ = _ := by rw [hpow,← hs]; ring

theorem Scale.single (hs : Scale n G y Q κ) (ha : a ≠ 0) (hb : Coeff L b)
    (hc : ∀ T X, |c T X| ≤ 1)
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n) (hv : v < n)
    (hi : I.card ≤ n) (hj : J.card ≤ n) (hp : ∀ u ∈ J, 0 < u)
    (hd : ∀ u ∈ J, ∀ w ∈ J, w ≤ u+n/pieces G)
    (ht : ∀ t ∈ I, n/G < t) (hu : ∀ t ∈ I, U t ⊆ J)
    (hsp : ∀ t ∈ I, ∀ j ∈ U t, Span n G v t j) :
    |∑ t ∈ I, ∑ T ∈ Slice.outer t h, ∑ u ∈ U t, cell a n y v t u h b c T| ≤
      major G * κ^5 * ((n:ℝ)/(y:ℝ)^2) * (𝓺:ℝ)^n * OddGoldbach.avoid y h := by
  have hk := hs.kpos
  have hm := major_nonneg G
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (avoid_positive y h).le)
  refine (square hs.pos hs.npos hi ht hu hc).trans ?_
  refine le_trans ?_ (root h hv.le).le
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (Slice.support_size hs.cutoff (by omega : 0 < n-v))
    (hs.double ha hb hh0 hh_deg hv.le hi hj hp hd hsp)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      corr_nonneg _ _ _ _ _ _ _ _ _) (by positivity)) (by positivity)

end DswLeastPrime.Mark
end
end

/-! ## Join -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


variable {n G y v Q : ℕ} {κ : ℝ} {a : 𝓚} {h : Poly}
  {L : Poly → Poly} {b c : Poly → Poly → ℝ}
  {I : Finset ℕ} {U : ℕ → Finset ℕ}

theorem Span.at_most {t u : ℕ} (hs : Span n G v t u) : u ≤ n := by
  have := hs.upper
  exact le_trans (by omega : u ≤ v+t+2*u) ((Nat.le_add_right _ _).trans hs.upper)

theorem Scale.all_bands (hs : Scale n G y Q κ) (ha : a ≠ 0) (hb : Coeff L b)
    (hc : ∀ T X, |c T X| ≤ 1)
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n) (hv : v < n)
    (hi : I.card ≤ n) (ht : ∀ t ∈ I, n/G < t)
    (hsp : ∀ t ∈ I, ∀ j ∈ U t, Span n G v t j) :
    |∑ t ∈ I, ∑ T ∈ Slice.outer t h, ∑ u ∈ U t, cell a n y v t u h b c T| ≤
      (pieces G:ℝ) * (major G * κ^5 * ((n:ℝ)/(y:ℝ)^2) *
        (𝓺:ℝ)^n * OddGoldbach.avoid y h) := by
  have hpieces := pieces_pos hs.pos
  let part_A (u' : ℕ) : ℕ := u' / (n / (pieces G) + 1)
  have hpart_range : ∀ u' ≤ n, part_A u' ∈ range (pieces G) := fun u' hu' =>
    mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (hu'.trans_lt (Nat.lt_mul_div_succ _ hpieces)))
  have hpart_diam : ∀ u' w', part_A u' = part_A w' → w' ≤ u' + n / (pieces G) := by
    intro u' w' hp
    let k_step := n / (pieces G) + 1
    have h₀ := Nat.mod_add_div u' k_step
    have h₁ := Nat.mod_add_div w' k_step
    have h₂ : w' % k_step < n / (pieces G) + 1 := Nat.mod_lt w' (Nat.succ_pos (n / (pieces G)))
    have heq : u' / k_step = w' / k_step := hp
    rw [heq] at h₀
    omega

  let R (i t : ℕ) := (U t).filter fun u => part_A u=i
  let J (i : ℕ) := (Icc 1 n).filter fun u => part_A u=i
  have hsingle (i : ℕ) (_ : i ∈ range (pieces G)) :
      |∑ t ∈ I, ∑ T ∈ Slice.outer t h, ∑ u ∈ R i t, cell a n y v t u h b c T| ≤
      major G * κ^5 * ((n:ℝ)/(y:ℝ)^2) * (𝓺:ℝ)^n * OddGoldbach.avoid y h := by
    have hj : (J i).card ≤ n := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [Nat.card_Icc]
      omega
    have hU (t : ℕ) (ht' : t ∈ I) : R i t ⊆ J i := by
      intro u hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      have hu' := hsp t ht' u hu
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hu'.positive,hu'.at_most⟩,he⟩
    exact hs.single ha hb hc hh0 hh_deg hv hi hj
      (fun _ hu => (mem_Icc.mp (mem_filter.mp hu).1).1)
      (fun u hu w hw => hpart_diam u w ((mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm))
      ht hU (fun t ht' u hu => hsp t ht' u (mem_filter.mp hu).1)
  have he : (∑ t ∈ I, ∑ T ∈ Slice.outer t h, ∑ u ∈ U t, cell a n y v t u h b c T) =
      ∑ i ∈ range (pieces G), ∑ t ∈ I, ∑ T ∈ Slice.outer t h,
        ∑ u ∈ R i t, cell a n y v t u h b c T := by
    rw [sum_comm (s := range (pieces G))]
    refine sum_congr rfl fun t ht' => ?_
    rw [sum_comm (s := range (pieces G))]
    exact sum_congr rfl fun T _ =>
      (sum_fiberwise_of_maps_to (fun u hu => hpart_range u (hsp t ht' u hu).at_most)
        (fun u => cell a n y v t u h b c T)).symm
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hsingle).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

def constant (G : ℕ) := 4*(pieces G:ℝ)*major G

theorem Scale.simplify (hs : Scale n G y Q κ) (h : Poly) (V : Finset ℕ) (hv : V ⊆ range n) :
    (V.card:ℝ) * ((pieces G:ℝ) * (major G * κ^5 * ((n:ℝ)/(y:ℝ)^2) *
        (𝓺:ℝ)^n * OddGoldbach.avoid y h)) ≤
    (constant G * κ) * κ^2 * ((𝓺:ℝ)^n * OddGoldbach.avoid y h) := by
  have hV_card : (V.card:ℝ) ≤ n := by exact_mod_cast (card_le_card hv).trans_eq (card_range n)
  have hκ0 := hs.kpos
  have hy_half := hs.frac
  have hy_pos : (0:ℝ)<y := by exact_mod_cast hs.cutoff
  have hm := major_nonneg G
  have hny : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by
    rw [div_le_div_iff₀ hy_pos hκ0]
    linarith [hy_half]
  have hn2y2 : (n : ℝ) ^ 2 / (y : ℝ) ^ 2 ≤ 4 / κ ^ 2 := by
    calc
      (n : ℝ) ^ 2 / (y : ℝ) ^ 2 = ((n : ℝ) / (y : ℝ)) ^ 2 := (div_pow _ _ 2).symm
      _ ≤ (2 / κ) ^ 2 := pow_le_pow_left₀ (by positivity) hny 2
      _ = 4 / κ ^ 2 := by ring

  have ha0 := (avoid_positive y h).le
  calc
    _ ≤ (n:ℝ) * ((pieces G:ℝ) * (major G * κ^5 * ((n:ℝ)/(y:ℝ)^2) *
        (𝓺:ℝ)^n * OddGoldbach.avoid y h)) :=
      mul_le_mul_of_nonneg_right hV_card (by positivity)
    _ = ((pieces G:ℝ)*major G * κ^5 * ((n:ℝ)^2/(y:ℝ)^2)) *
          ((𝓺:ℝ)^n * OddGoldbach.avoid y h) := by ring
    _ ≤ ((pieces G:ℝ)*major G * κ^5 * (4/κ^2)) *
          ((𝓺:ℝ)^n * OddGoldbach.avoid y h) := by gcongr
    _ = _ := by unfold constant; field_simp

def Group (G n : ℕ) (V : Finset ℕ) (I : ℕ → Finset ℕ) (U : ℕ → ℕ → Finset ℕ) : Prop :=
  V ⊆ range n ∧ ∀ v ∈ V, (I v).card ≤ n ∧
    ∀ t ∈ I v, n/G < t ∧ ∀ j ∈ U v t, Span n G v t j

def expression (a : 𝓚) (n y : ℕ) (h : Poly) (V : Finset ℕ) (I : ℕ → Finset ℕ)
    (U : ℕ → ℕ → Finset ℕ) (b c : ℕ → Poly → Poly → ℝ) :=
  ∑ v ∈ V, ∑ t ∈ I v, ∑ T ∈ Slice.outer t h, ∑ u ∈ U v t, cell a n y v t u h (b v) (c v) T

theorem Scale.full (hs : Scale n G y Q κ) (ha : a ≠ 0) (hh0 : h ≠ 0)
    (hh_deg : h.natDegree ≤ n) {V : Finset ℕ} {I : ℕ → Finset ℕ} {U : ℕ → ℕ → Finset ℕ}
    (hg : Group G n V I U) {b c : ℕ → Poly → Poly → ℝ}
    (hb : ∀ v ∈ V, ∃ L, Coeff L (b v)) (hc : ∀ v ∈ V, ∀ T X, |c v T X| ≤ 1) :
    |expression a n y h V I U b c| ≤
    (constant G * κ) * κ^2 * ((𝓺:ℝ)^n * OddGoldbach.avoid y h) := by
  have hpt (v : ℕ) (hv : v ∈ V) := by
    exact hs.all_bands ha (Classical.choose_spec (hb v hv)) (hc v hv) hh0 hh_deg
      (mem_range.mp (hg.1 hv)) (hg.2 v hv).1
      (fun t ht => ((hg.2 v hv).2 t ht).1) (fun t ht => ((hg.2 v hv).2 t ht).2)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact hs.simplify h V hg.1

end DswLeastPrime.Mark
end
end

/-! ## Result -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


/-- Cancellation with one shared marked prime.  No lower bound on the
characteristic beyond oddness is required.  U v t lists the allowed
degrees of the mark left after removing the common prime. -/
theorem small {G : ℕ} (hG : 0 < G) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∀ᶠ n : ℕ in atTop, let y := ⌊κ*(n:ℝ)⌋₊
    ∀ {a : 𝓚}, a ≠ 0 → ∀ {h : Poly}, h ≠ 0 → h.natDegree ≤ n →
    ∀ {V : Finset ℕ} {I : ℕ → Finset ℕ} {U : ℕ → ℕ → Finset ℕ},
    Group G n V I U → ∀ {b c : ℕ → Poly → Poly → ℝ},
      (∀ v ∈ V, ∃ L, Coeff L (b v)) → (∀ v ∈ V, ∀ T X, |c v T X| ≤ 1) →
    |expression a n y h V I U b c| ≤
      ε * (𝓺:ℝ)^n * (((y:ℝ)+1)^2 / (n:ℝ)^2) * OddGoldbach.avoid y h := by
  obtain ⟨k,hk,he⟩ := exists_scale hG
  have hm := major_nonneg G
  have hd : 0 ≤ constant G := by unfold constant; positivity
  refine ⟨min k (ε/(constant G+1)),by positivity,fun κ hκ hk' => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hk'
  have h3 : constant G * κ ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith
  filter_upwards [he κ hκ h1] with n hn
  obtain ⟨Q,hs⟩ := hn
  intro y a ha h hh0 hh V I U hg b c hb hc
  have h4 : κ^2 ≤ ((y:ℝ)+1)^2 / (n:ℝ)^2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ.le (kappa_le_y_succ_div hκ hs.npos) 2
  refine (hs.full ha hh0 hh hg hb hc).trans ?_
  have ha0 := (avoid_positive y h).le
  calc
    _ ≤ ε * (((y:ℝ)+1)^2 / (n:ℝ)^2) * ((𝓺:ℝ)^n * OddGoldbach.avoid y h) := by
      change constant G * κ * κ^2 * ((𝓺:ℝ)^n * OddGoldbach.avoid y h) ≤ _
      gcongr
    _ = _ := by ring

end DswLeastPrime.Mark
end
end
