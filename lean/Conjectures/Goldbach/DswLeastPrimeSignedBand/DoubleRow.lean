import Mathlib
import Conjectures.Goldbach.DswLeastPrimeSignedBand.Setup
import Conjectures.Goldbach.DswLeastPrimeSignedBand.FlexDuo

section

open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswLeastPrime

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

def strandA (a : 𝓚) (y v u' degY : ℕ) (h X : Poly) : ℝ :=
  Slice.strand y v u' degY h (fun _ => 1) (C (-a) * X)

def pairA (a : 𝓚) (y v w' u' e n : ℕ) (h : Poly) : ℝ :=
  ∑ X ∈ Slice.support y e, strandA a y v w' (n - w') h X * strandA a y v u' (n - u') h X

def lineA (a : 𝓚) (y h₁ h₂ e : ℕ) (h : Poly) (q : Duo) : ℝ :=
  |∑ X ∈ Slice.support y e, Slice.factor y h₁ h₂ h q (C (-a) * X)|

def usableA (a : 𝓚) (y v w' u' e h₁ h₂ : ℕ) (h : Poly) (q : Duo) : Prop :=
  ∃ X Y Z, monicAt e X ∧ q.Valid h (C (-a) * X) Y Z v u' w' h₁ h₂ y y

def hitsA (a : 𝓚) (y e : ℕ) (h E H : Poly) : Finset Poly :=
  (monics e).filter fun X => ∃ P ∈ factors H, y < P.natDegree ∧ P ∣ h - E * (C (-a) * X)

def troubleA (a : 𝓚) (y e : ℕ) (h E D : Poly) : Finset Poly :=
  if E = D then monics e else
    hitsA a y e h E (Slice.mask h E D) ∪ hitsA a y e h D (Slice.mask h E D)

theorem pairA_swap (a : 𝓚) (y v w' u' e n : ℕ) (h : Poly) :
    pairA a y v w' u' e n h = pairA a y v u' w' e n h :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem relaxedCell_eq_strandA {d : ℝ} {y n v u' : ℕ} {a : 𝓚} {h : Poly}
    (hv : y < v) (f : Multiset ℕ → ℝ) :
    relaxedCell d y n a h f v u' =
      ∑ X ∈ Slice.support y (n - v), shareW d n f v X * strandA a y v u' (n - u') h X := by
  have hfixed : ∀ E ∈ Slice.outer v h, ∀ D ∈ Slice.marks y u' h,
      (∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
        if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
        then shareW d n f v X * OddGoldbach.μ Y else 0) =
      ∑ X ∈ Slice.support y (n - v),
        shareW d n f v X * Slice.sign y (n - u') h E D (C (-a) * X) := by
    intro E hE D hD
    have hrE := Pick.prime_rough (mem_filter.mp hE).1 hv
    have hrD := Slice.marks_rough hD
    rw [Slice.support, sum_filter]
    refine sum_congr rfl fun X _ => ?_
    by_cases hx : OddGoldbach.rough y X
    · rw [ite_eq_left hx, Slice.sign, mul_sum]
      refine sum_congr rfl fun Y _ => ?_
      have heq_iff : C a * (E * X) + h = D * Y ↔ E * (C (-a) * X) + D * Y = h := by
        rw [C_neg]
        constructor <;> intro hh <;> linear_combination -hh
      simp [heq_iff, rough_mul, hrE, hrD, hx, mul_ite]
    · rw [ite_eq_right hx]
      exact sum_eq_zero fun Y _ => ite_eq_right fun hh => hx (rough_mul.mp hh.2.1).2
  unfold relaxedCell
  rw [sum_congr rfl fun E hE => sum_congr rfl fun D hD => hfixed E hE D hD]
  simp_rw [strandA, Slice.strand, one_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem square_bound_A {d : ℝ} {y n v : ℕ} {a : 𝓚} {h : Poly}
    (hv : y < v) (U_band : Finset ℕ) {f : Multiset ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1) :
    |∑ u' ∈ U_band, relaxedCell d y n a h f v u'| ^ 2 ≤
      ((Slice.support y (n - v)).card : ℝ) *
        ∑ w' ∈ U_band, ∑ u' ∈ U_band, |pairA a y v w' u' (n - v) n h| := by
  let H (X : Poly) := ∑ u' ∈ U_band, strandA a y v u' (n - u') h X
  have he : ∑ u' ∈ U_band, relaxedCell d y n a h f v u' =
      ∑ X ∈ Slice.support y (n - v), shareW d n f v X * H X := by
    simp_rw [relaxedCell_eq_strandA hv]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  have hs : ∑ X ∈ Slice.support y (n - v), (shareW d n f v X) ^ 2 ≤
      ((Slice.support y (n - v)).card : ℝ) := by
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun X _ => ?_).trans_eq (by simp)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (shareW_abs_le hf v X)
  have hh : ∑ X ∈ Slice.support y (n - v), (H X) ^ 2 =
      ∑ w' ∈ U_band, ∑ u' ∈ U_band, pairA a y v w' u' (n - v) n h := by
    simp_rw [H, sq, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he, sq_abs]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hs ?_ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  rw [hh]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_abs_self _

theorem pairA_bound (a : 𝓚) (y v w' u' e n : ℕ) (h : Poly) :
    |pairA a y v w' u' e n h| ≤
      ∑ q ∈ Slice.rows y v w' u' h, lineA a y (n - w') (n - u') e h q := by
  have hexp : pairA a y v w' u' e n h =
      ∑ q ∈ Slice.rows y v w' u' h, ∑ X ∈ Slice.support y e,
        Slice.factor y (n - w') (n - u') h q (C (-a) * X) := by
    rw [sum_comm]
    unfold pairA
    refine sum_congr rfl fun X _ => ?_
    rw [Slice.sum_rows, strandA, strandA, Slice.strand, Slice.strand]
    simp_rw [one_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun E _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun D _ => sum_congr rfl fun J _ => sum_congr rfl fun M _ => rfl
  rw [hexp]
  exact abs_sum_le_sum_abs _ _

theorem lineA_eq_duoRow {a : 𝓚} (ha : a ≠ 0) {y v w' u' e h₁ h₂ m : ℕ}
    {h X₀ Y Z : Poly} {q : Duo}
    (g : Slice.Size v w' u' e h₁ h₂ m)
    (hvld : q.Valid h (C (-a) * X₀) Y Z v u' w' h₁ h₂ y y)
    (hx0 : monicAt e X₀) :
    lineA a y h₁ h₂ e h q = duoRow q (C (-a) * X₀) Y Z m y y 0 := by
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hna_inv : -a⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  let A_map : Poly → Poly := fun t => X₀ + (q.J * q.M) * (C (-a⁻¹) * t)
  have hstep : monicAt (w' + u') (q.J * q.M) := Slice.step_degree hvld.clean
  have hinj : Function.Injective A_map := by
    intro t₁ t₂ he
    have h1 := mul_left_cancel₀ hstep.1.ne_zero (add_left_cancel he)
    exact mul_left_cancel₀ (C_ne_zero.mpr hna_inv) h1
  have hmaps : (vectors m).image A_map ⊆ monics e := by
    intro R hR
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hR
    exact mem_monics.mpr (Slice.window_monic g hvld.clean hx0 (scale_mem_vectors (-a⁻¹) ht))
  have hCA : ∀ t, C (-a) * A_map t = C (-a) * X₀ + (q.J * q.M) * t := by
    intro t
    dsimp only [A_map]
    have hinv : C (-a) * C (-a⁻¹) = (1 : Poly) := by
      rw [← C_mul, neg_mul_neg, mul_inv_cancel₀ ha, C_1]
    calc
      C (-a) * (X₀ + q.J * q.M * (C (-a⁻¹) * t))
          = C (-a) * X₀ + (C (-a) * C (-a⁻¹)) * ((q.J * q.M) * t) := by ring
      _ = C (-a) * X₀ + (q.J * q.M) * t := by rw [hinv, one_mul]
  have hsurj : ∀ R ∈ monics e,
      Slice.factor y h₁ h₂ h q (C (-a) * R) ≠ 0 → R ∈ (vectors m).image A_map := by
    intro R hR hn
    have hRm : monicAt e R := mem_monics.mp hR
    obtain ⟨Y', hy', h₁', _⟩ := Slice.sign_witness (left_ne_zero_of_mul hn)
    obtain ⟨Z', _, h₂', _⟩ := Slice.sign_witness (right_ne_zero_of_mul hn)
    obtain ⟨hd, hj⟩ := IsCoprime.mul_left_iff.mp hvld.clean.pair
    have hme := (IsCoprime.mul_right_iff.mp hd).2
    obtain ⟨hje, hjm⟩ := IsCoprime.mul_right_iff.mp hj
    obtain ⟨t, ht⟩ := hjm.mul_dvd
      (Slice.shift_divides hje hvld.first h₁')
      (Slice.shift_divides hme.symm hvld.second h₂')
    have ht_diff : C (-a) * (R - X₀) = (q.J * q.M) * t := by linear_combination ht
    have ht_mem : t ∈ vectors m := by
      rcases g.tight with h₀ | h₀
      · have hdeg_sub := diff_degree hRm hx0
        have hdeg_ca : (C (-a) * (R - X₀)).degree < (e : WithBot ℕ) := by
          by_cases hz : R - X₀ = 0
          · rw [hz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe e
          · rw [degree_C_mul hna]; exact hdeg_sub
        rw [ht_diff, ← h₀, ← hstep.2] at hdeg_ca
        exact (vector_mul hstep.1.ne_zero).mp (mem_vectors.mpr hdeg_ca)
      · apply Slice.diff_small hy' hvld.left hvld.clean.other h₀
        apply mul_left_cancel₀ (mem_monics.mp hvld.clean.long).1.ne_zero
        unfold Duo.A
        linear_combination hvld.first - h₁' + q.E * ht
    refine mem_image.mpr ⟨t, ht_mem, ?_⟩
    apply mul_left_cancel₀ (C_ne_zero.mpr hna)
    rw [hCA t]
    linear_combination -ht_diff
  have hsum :
      (∑ R ∈ Slice.support y e, Slice.factor y h₁ h₂ h q (C (-a) * R)) =
      ∑ t ∈ vectors m,
        if OddGoldbach.rough y (C (-a) * X₀ + (q.J * q.M) * t)
        then Slice.factor y h₁ h₂ h q (C (-a) * X₀ + (q.J * q.M) * t) else 0 := by
    rw [Slice.support, sum_filter]
    symm
    have hbij :
        (∑ t ∈ vectors m,
          if OddGoldbach.rough y (C (-a) * X₀ + (q.J * q.M) * t)
          then Slice.factor y h₁ h₂ h q (C (-a) * X₀ + (q.J * q.M) * t) else 0) =
        ∑ R ∈ (vectors m).image A_map,
          if OddGoldbach.rough y R then Slice.factor y h₁ h₂ h q (C (-a) * R) else 0 := by
      rw [sum_image (fun t₁ _ t₂ _ he => hinj he)]
      refine sum_congr rfl fun t _ => ?_
      rw [← hCA t, rough_C_mul hna]
    rw [hbij]
    refine sum_subset hmaps fun R hR hn => ?_
    have hz : Slice.factor y h₁ h₂ h q (C (-a) * R) = 0 :=
      Classical.byContradiction fun he => hn (hsurj R hR he)
    rw [hz]
    simp
  rw [lineA, hsum, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum, duoRow]
  refine congrArg norm (sum_congr rfl fun t ht => ?_)
  let fr := q.frame (C (-a) * X₀) Y Z t
  have h₁' := Slice.sign_eq (mem_monics.mp hvld.clean.long).1.ne_zero
    (hvld.frame_left g.left ht) (hvld.shift_first t) y
  have h₂' := Slice.sign_eq (mem_monics.mp hvld.clean.short).1.ne_zero
    (hvld.frame_right g.right ht) (hvld.shift_second t) y
  have hz : phase 0 t = 1 := phase_one _ _ rfl
  change ((if OddGoldbach.rough y fr.a then Slice.factor y h₁ h₂ h q fr.a else 0 : ℝ) : ℂ) = _
  rw [Slice.factor, h₁', h₂', hz]
  by_cases ha' : OddGoldbach.rough y fr.a <;>
    by_cases hb' : OddGoldbach.rough y fr.c₁ <;>
    by_cases hc' : OddGoldbach.rough y fr.c₂ <;>
    simp only [fr, C_neg, neg_mul] at ha' hb' hc' ⊢ <;>
    simp [ha', hb', hc']

theorem mass_total_avoid {v u' w' h₁ h₂ y : ℕ} {h : Poly} {X Y Z : Duo → Poly} {S : Finset Duo}
    (hy : 1 ≤ y) (hv : y < v) (hw : 0 < w') (hu : 0 < u')
    (hs : S ⊆ Slice.rows y v w' u' h)
    (hS : ∀ q ∈ S, q.Valid h (X q) (Y q) (Z q) v u' w' h₁ h₂ y y) :
    ∑ q ∈ S, triMass y (q.tests y (X q) (Y q) (Z q)) ≤
      (𝓺 : ℝ) ^ (2 * v + u' + w') *
        ((1001 * Real.exp 9 / euler 1) * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) := by
  have he_pos := euler_pos y
  have he1_pos := euler_pos 1
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hinv_e : 1 / euler y ≤ (y : ℝ) / euler 1 := by
    rw [div_le_div_iff₀ he_pos he1_pos, one_mul]
    exact euler_floor hy
  have hpt : ∀ q ∈ S,
      triMass y (q.tests y (X q) (Y q) (Z q)) ≤
        ((OddGoldbach.avoid y h) ^ 2 * (y : ℝ) / euler 1) * Slice.correction y q := by
    intro q hq
    have hvq := hS q hq
    rw [Slice.correction, ite_eq_right hvq.clean.distinct.symm]
    have htri := hvq.tri_product
    have hav_eq : euler y ^ 3 * singular y h ^ 2 = (OddGoldbach.avoid y h) ^ 2 / euler y := by
      rw [avoid_eq y h]
      field_simp
    rw [hav_eq] at htri
    refine htri.trans (mul_le_mul_of_nonneg_right ?_ (duoExtra_nonneg _ _ _))
    calc
      (OddGoldbach.avoid y h) ^ 2 / euler y
          = (OddGoldbach.avoid y h) ^ 2 * (1 / euler y) := by ring
      _ ≤ (OddGoldbach.avoid y h) ^ 2 * ((y : ℝ) / euler 1) :=
            mul_le_mul_of_nonneg_left hinv_e (sq_nonneg _)
      _ = (OddGoldbach.avoid y h) ^ 2 * (y : ℝ) / euler 1 := by ring
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum]
  have hb := (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => Slice.correction_nonneg y q)).trans
    (Slice.rows_extra h (by omega : 0 < y) hv hw hu)
  have hnn : 0 ≤ (OddGoldbach.avoid y h) ^ 2 * (y : ℝ) / euler 1 := by positivity
  refine (mul_le_mul_of_nonneg_left hb hnn).trans_eq ?_
  field_simp

theorem retained_total_A {a : 𝓚} (ha : a ≠ 0) {v u' w' m e h₁ h₂ y : ℕ} {h : Poly}
    {η τ : ℝ} (g : Slice.Size v w' u' e h₁ h₂ m)
    (hy : 1 ≤ y) (hv : y < v) (hw : 0 < w') (hu : 0 < u')
    (est : DuoEstimate v u' w' m h₁ h₂ y y η τ) (hη : 0 ≤ η) :
    ∑ q ∈ (Slice.rows y v w' u' h).filter (usableA a y v w' u' e h₁ h₂ h),
      lineA a y h₁ h₂ e h q ≤
      (𝓺 : ℝ) ^ (m + 2 * v + u' + w') *
        (((1001 * Real.exp 9 / euler 1) * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) * η + τ) := by
  let T := (Slice.rows y v w' u' h).filter (usableA a y v w' u' e h₁ h₂ h)
  have ht : ∀ q ∈ T, ∃ X Y Z, monicAt e X ∧ q.Valid h (C (-a) * X) Y Z v u' w' h₁ h₂ y y :=
    fun q hq => (mem_filter.mp hq).2
  choose! X Y Z hXYZ using ht
  have hh : ∀ q ∈ T, q.Valid h (C (-a) * X q) (Y q) (Z q) v u' w' h₁ h₂ y y :=
    fun q hq => (hXYZ q hq).2
  have hb := est (X := fun q => C (-a) * X q) (Y := Y) (Z := Z) hh (fun _ => 0)
  rw [sum_congr rfl fun q hq => (lineA_eq_duoRow ha g (hh q hq) (hXYZ q hq).1).symm] at hb
  have hm := mass_total_avoid hy hv hw hu (filter_subset _ _) hh
  refine hb.trans ((add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity)) hη) le_rfl).trans_eq ?_)
  rw [show m + 2 * v + u' + w' = m + (2 * v + u' + w') by omega, pow_add]
  ring

theorem residual_ne_A {v : ℕ} {a : 𝓚} {h E X : Poly} (hE : E ∈ Slice.outer v h) :
    h - E * (C (-a) * X) ≠ 0 := by
  have hi := (mem_primes.mp (mem_filter.mp hE).1).2.1
  intro hz
  exact hi.not_isUnit ((mem_filter.mp hE).2.isUnit_of_dvd' (dvd_refl E)
    ⟨C (-a) * X, (sub_eq_zero.mp hz)⟩)

theorem marked_sum_A {n y e v u' degY Q : ℕ} {a : 𝓚} {h E X : Poly}
    (hh_deg : h.natDegree ≤ n) (hE : E ∈ Slice.outer v h)
    (hx : X ∈ Slice.support y e) (hl : v + e ≤ n) (hQ : n / (y + 1) ≤ Q) :
    ∑ J ∈ Slice.marks y u' h, |Slice.sign y degY h E J (C (-a) * X)| ≤ (2 : ℝ) ^ Q := by
  let S := (Slice.marks y u' h).filter fun J => Slice.sign y degY h E J (C (-a) * X) ≠ 0
  have hd : (h - E * (C (-a) * X)).natDegree ≤ n := by
    have h1 : (E * (C (-a) * X)).natDegree ≤ n := by
      refine natDegree_mul_le.trans ?_
      have h2 : (C (-a) * X).natDegree ≤ e :=
        natDegree_C_mul_le (-a) X |>.trans (mem_monics.mp (mem_filter.mp hx).1).2.le
      have h3 : E.natDegree = v := (Slice.outer_monic hE).2
      omega
    exact (natDegree_sub_le _ _).trans (max_le hh_deg h1)
  have hc : S.card ≤ 2 ^ Q := by
    refine (rough_divisors (a := y) (residual_ne_A hE) ?_).trans
      (Nat.pow_le_pow_right (by decide) ((Nat.div_le_div_right hd).trans hQ))
    intro J hj
    obtain ⟨hj, hs⟩ := mem_filter.mp hj
    obtain ⟨Y, _, he, _⟩ := Slice.sign_witness hs
    exact ⟨(Slice.marks_monic hj).1, ⟨Y, by linear_combination -he⟩, Slice.marks_rough hj⟩
  calc
    _ = ∑ J ∈ S, |Slice.sign y degY h E J (C (-a) * X)| := by
      symm
      refine sum_subset (filter_subset _ _) fun J hj hn => ?_
      have hz : Slice.sign y degY h E J (C (-a) * X) = 0 :=
        Classical.byContradiction fun he => hn (mem_filter.mpr ⟨hj, he⟩)
      exact abs_eq_zero.mpr hz
    _ ≤ ∑ _J ∈ S, (1 : ℝ) := sum_le_sum fun J hj =>
      Slice.sign_bound y degY h E (C (-a) * X) (Slice.marks_monic (mem_filter.mp hj).1).1.ne_zero
    _ ≤ (2 : ℝ) ^ Q := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc

theorem marked_pair_A {n y e v w' u' h₁ h₂ Q : ℕ} {a : 𝓚} {h E D X : Poly}
    (hh_deg : h.natDegree ≤ n) (hE : E ∈ Slice.outer v h) (hD : D ∈ Slice.outer v h)
    (hx : X ∈ Slice.support y e) (hl : v + e ≤ n) (hQ : n / (y + 1) ≤ Q) :
    ∑ J ∈ Slice.marks y w' h, ∑ M ∈ Slice.marks y u' h,
      |Slice.factor y h₁ h₂ h ⟨D, J, E, M⟩ (C (-a) * X)| ≤ ((2 : ℝ) ^ Q) ^ 2 := by
  simp only [Slice.factor, abs_mul, ← mul_sum, ← sum_mul, sq]
  exact mul_le_mul (marked_sum_A hh_deg hE hx hl hQ) (marked_sum_A hh_deg hD hx hl hQ)
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

theorem hit_count_A {a : 𝓚} (ha : a ≠ 0) {h E P : Poly} (he : IsCoprime E h) (e y : ℕ)
    (hi : Irreducible P) (hy : y < P.natDegree) :
    ((monics e).filter fun X => P ∣ h - E * (C (-a) * X)).card ≤ 𝓺 ^ (e - y) := by
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  let T := (monics e).filter fun X => P ∣ h - E * (C (-a) * X)
  by_cases hn : T.Nonempty
  · obtain ⟨A, hA⟩ := hn
    obtain ⟨hm, hd⟩ := mem_filter.mp hA
    have hcE : IsCoprime P E := hi.coprime_iff_not_dvd.mpr fun hPE =>
      hi.not_isUnit (he.isUnit_of_dvd' hPE
        ((dvd_sub_left (dvd_mul_of_dvd_left hPE (C (-a) * A))).mp hd))
    have hcu : IsCoprime P (C (-a)) := ⟨0, C (-a)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hna, C_1]⟩
    have hc : IsCoprime P (E * C (-a)) := hcE.mul_right hcu
    have hs : T ⊆ (vectors (e - y)).image (fun t => A + P * t) := by
      intro X hx
      obtain ⟨hx, hp⟩ := mem_filter.mp hx
      have hq : P ∣ (E * C (-a)) * (X - A) := by
        rw [show (E * C (-a)) * (X - A) = (h - E * (C (-a) * A)) - (h - E * (C (-a) * X)) by ring]
        exact dvd_sub hd hp
      obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_left hq
      refine mem_image.mpr ⟨t, ?_, by rw [← ht]; ring⟩
      have hl := diff_degree (N := e) (mem_monics.mp hx) (mem_monics.mp hm)
      rw [ht] at hl
      exact (vector_mul hi.ne_zero).mp (vector_raise (mem_vectors.mpr hl) (by omega))
    exact (card_le_card hs).trans (card_image_le.trans_eq (card_vectors _))
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

theorem hitsA_count {a : 𝓚} (ha : a ≠ 0) {h E H : Poly} (he : IsCoprime E h) (hh : H ≠ 0)
    (e y : ℕ) : (hitsA a y e h E H).card ≤ H.natDegree * 𝓺 ^ (e - y) := by
  let S := (factors H).filter fun P => y < P.natDegree
  have ht : hitsA a y e h E H ⊆ S.biUnion (fun P => (monics e).filter fun X => P ∣ h - E * (C (-a) * X)) := by
    intro X hx
    obtain ⟨hx, P, hp, hy, hd⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨P, mem_filter.mpr ⟨hp, hy⟩, mem_filter.mpr ⟨hx, hd⟩⟩
  refine (card_le_card ht).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => 𝓺 ^ (e - y)) fun P hp => ?_).trans ?_
  · obtain ⟨hP, hy⟩ := mem_filter.mp hp
    exact hit_count_A ha he e y ((mem_factors hh).mp hP).2.1 hy
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans (factors_card hh))

theorem hitA_of_sign {y e u' degY : ℕ} {a : 𝓚} {h E H X J : Poly}
    (hj : J ∈ Slice.marks y u' h) (hx : X ∈ Slice.support y e)
    (hh : H ≠ 0) (hs : Slice.sign y degY h E J (C (-a) * X) ≠ 0)
    (hc : ¬ IsCoprime (h - E * (C (-a) * X)) H) :
    X ∈ hitsA a y e h E H := by
  obtain ⟨Y, hy, he, hr⟩ := Slice.sign_witness hs
  have he' : h - E * (C (-a) * X) = J * Y := by linear_combination -he
  rw [he'] at hc
  have hm := (Slice.marks_monic hj).1.mul hy.1
  obtain ⟨P, hp, hd⟩ := shared_factor hm hc
  obtain ⟨hpm, hpi, hpd⟩ := (mem_factors hm.ne_zero).mp hp
  have hl : y < P.natDegree := lt_of_not_ge fun hle =>
    ((Slice.marks_rough hj).mul hr) P (mem_primeSet.mpr ⟨hpm, hpi, hle⟩) hpd
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, P, (mem_factors hh).mpr ⟨hpm, hpi, hd⟩, hl,
    he'.symm ▸ hpd⟩

theorem mask_degree_general {n v : ℕ} {h E D : Poly}
    (hh_deg : h.natDegree ≤ n) (he : E ∈ Slice.outer v h) (hd : D ∈ Slice.outer v h)
    (hv : v ≤ n) : (Slice.mask h E D).natDegree ≤ 4 * n := by
  have hE := (Slice.outer_monic he).2
  have hD := (Slice.outer_monic hd).2
  unfold Slice.mask
  refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le
    (natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_sub_le E D) h.natDegree))).trans ?_)
  omega

theorem usableA_of_factor {y v w' u' e h₁ h₂ : ℕ} {a : 𝓚} {h X : Poly} {q : Duo}
    (hq : q ∈ Slice.rows y v w' u' h) (hv : y < v) (hne : q.E ≠ q.D)
    (hx : X ∈ Slice.support y e) (ht : Slice.clearAt h q.E q.D (C (-a) * X))
    (hg : Slice.factor y h₁ h₂ h q (C (-a) * X) ≠ 0) :
    usableA a y v w' u' e h₁ h₂ h q := by
  obtain ⟨Y, hy, hl, _⟩ := Slice.sign_witness (left_ne_zero_of_mul hg)
  obtain ⟨Z, hz, hr, _⟩ := Slice.sign_witness (right_ne_zero_of_mul hg)
  exact ⟨X, Y, Z, mem_monics.mp (mem_filter.mp hx).1,
    Slice.make_valid hq hv hne ht hy hz hl hr⟩

theorem troubleA_of_unusable {y v w' u' e h₁ h₂ : ℕ} {a : 𝓚} {h X : Poly} {q : Duo}
    (hh0 : h ≠ 0) (hq : q ∈ Slice.rows y v w' u' h) (hv : y < v)
    (hx : X ∈ Slice.support y e) (hg : Slice.factor y h₁ h₂ h q (C (-a) * X) ≠ 0)
    (hb : ¬ usableA a y v w' u' e h₁ h₂ h q) :
    X ∈ troubleA a y e h q.E q.D := by
  unfold troubleA
  split
  · exact (mem_filter.mp hx).1
  · rename_i hn
    obtain ⟨he, hd, hj, hm⟩ := Slice.mem_rows.mp hq
    have hne := Slice.mask_ne hh0 he hd hn
    have hc : ¬ Slice.clearAt h q.E q.D (C (-a) * X) :=
      fun ht => hb (usableA_of_factor hq hv hn hx ht hg)
    by_cases hl : IsCoprime (h - q.E * (C (-a) * X)) (Slice.mask h q.E q.D)
    · exact mem_union_right _ (hitA_of_sign hm hx hne (right_ne_zero_of_mul hg)
        (fun hr => hc ⟨hl, hr⟩))
    · exact mem_union_left _ (hitA_of_sign hj hx hne (left_ne_zero_of_mul hg) hl)

theorem troubleA_count {n v : ℕ} {a : 𝓚} (ha : a ≠ 0) {h E D : Poly}
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n) (he : E ∈ Slice.outer v h) (hd : D ∈ Slice.outer v h)
    (hv : v ≤ n) (e y : ℕ) :
    (troubleA a y e h E D).card ≤ (if D = E then 𝓺 ^ e else 0) + 8 * n * 𝓺 ^ (e - y) := by
  unfold troubleA
  split
  · rename_i hn
    rw [ite_eq_left hn.symm, card_monics]
    exact Nat.le_add_right _ _
  · rename_i hn
    have hh := Slice.mask_ne hh0 he hd hn
    have ht := Nat.mul_le_mul_right (𝓺 ^ (e - y)) (mask_degree_general hh_deg he hd hv)
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((hitsA_count ha (mem_filter.mp he).2 hh e y).trans ht)
      ((hitsA_count ha (mem_filter.mp hd).2 hh e y).trans ht)).trans ?_)
    rw [← add_mul, show 4 * n + 4 * n = 8 * n by omega]
    exact Nat.le_add_left _ _

theorem troubleA_total {n y e v : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n) (hv : y < v) (hl : v + e ≤ n) (he : y ≤ e) :
    ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.outer v h, (troubleA a y e h E D).card ≤
      (1 + 8 * n) * 𝓺 ^ (2 * v + e - y) := by
  have hs := Slice.outer_size v h
  have h₁ : ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.outer v h, (troubleA a y e h E D).card ≤
      ∑ _E ∈ Slice.outer v h, (𝓺 ^ e + 𝓺 ^ v * (8 * n * 𝓺 ^ (e - y))) := by
    refine sum_le_sum fun E he' => ?_
    refine (sum_le_sum fun D hd' => troubleA_count ha hh0 hh_deg he' hd' (by omega) e y).trans ?_
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left he', sum_const, smul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
  rw [sum_const, smul_eq_mul] at h₁
  refine h₁.trans ((Nat.mul_le_mul_right _ hs).trans ?_)
  rw [mul_add, ← pow_add, add_mul, one_mul]
  refine Nat.add_le_add (Nat.pow_le_pow_right order_pos (by omega)) ?_
  rw [show 2 * v + e - y = v + v + (e - y) by omega, pow_add, pow_add]
  exact le_of_eq (by ring)

theorem reject_total_A {n y e v w' u' h₁ h₂ Q : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n) (hv : y < v) (hl : v + e ≤ n) (he : y ≤ e)
    (hQ : n / (y + 1) ≤ Q) :
    ∑ q ∈ (Slice.rows y v w' u' h).filter (fun q => ¬ usableA a y v w' u' e h₁ h₂ h q),
      lineA a y h₁ h₂ e h q ≤
      (1 + 8 * (n : ℝ)) * (𝓺 : ℝ) ^ (2 * v + e - y) * ((2 : ℝ) ^ Q) ^ 2 := by
  have hrej_one : ∀ q ∈ Slice.rows y v w' u' h,
      (if ¬ usableA a y v w' u' e h₁ h₂ h q then lineA a y h₁ h₂ e h q else 0) ≤
      ∑ X ∈ Slice.support y e ∩ troubleA a y e h q.E q.D,
        |Slice.factor y h₁ h₂ h q (C (-a) * X)| := by
    intro q hq
    split
    · rename_i hb
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      symm
      refine sum_subset inter_subset_left fun X hx hn => ?_
      exact abs_eq_zero.mpr (Classical.byContradiction fun hh =>
        hn (mem_inter.mpr ⟨hx, troubleA_of_unusable hh0 hq hv hx hh hb⟩))
    · exact sum_nonneg fun _ _ => abs_nonneg _
  rw [sum_filter, Slice.sum_rows]
  have hfixed : ∀ E ∈ Slice.outer v h, ∀ D ∈ Slice.outer v h,
      (∑ J ∈ Slice.marks y w' h, ∑ M ∈ Slice.marks y u' h,
        if ¬ usableA a y v w' u' e h₁ h₂ h ⟨D, J, E, M⟩
        then lineA a y h₁ h₂ e h ⟨D, J, E, M⟩ else 0) ≤
      ((troubleA a y e h E D).card : ℝ) * ((2 : ℝ) ^ Q) ^ 2 := by
    intro E hE D hD
    refine (sum_le_sum fun J hJ => sum_le_sum fun M hM =>
      hrej_one ⟨D, J, E, M⟩ (Slice.mem_rows.mpr ⟨hE, hD, hJ, hM⟩)).trans ?_
    let S := Slice.support y e ∩ troubleA a y e h E D
    change ∑ J ∈ Slice.marks y w' h, ∑ M ∈ Slice.marks y u' h, ∑ X ∈ S,
      |Slice.factor y h₁ h₂ h ⟨D, J, E, M⟩ (C (-a) * X)| ≤ _
    have ht := sum_le_sum (s := S) (fun X hx =>
      marked_pair_A (a := a) (w' := w') (u' := u') (h₁ := h₁) (h₂ := h₂)
        hh_deg hE hD (mem_inter.mp hx).1 hl hQ)
    rw [sum_comm, sum_const, nsmul_eq_mul] at ht
    refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by positivity)))
    exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)
  refine (sum_le_sum fun E hE => sum_le_sum fun D hD => hfixed E hE D hD).trans ?_
  simp_rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast troubleA_total ha hh0 hh_deg hv hl he

set_option maxHeartbeats 2000000 in
theorem double_row_total_bound (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    |∑ v ∈ primeDegRange d y n,
      ∑ u' ∈ (degRange u U n).filter (fun u' => v < u'),
        relaxedCell d y n a h f v u'| ≤
      ε * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  let gap : ℝ := 1 - d - 2 * U
  have hgap : 0 < gap := by unfold gap; linarith
  let A₀ : ℕ := max 1 ⌈2 / gap⌉₊
  have hA₀ : 0 < A₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hA₀_gap : 2 ≤ gap * (A₀ : ℝ) := by
    have h1 : 2 / gap ≤ (A₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rwa [div_le_iff₀ hgap, mul_comm (A₀ : ℝ) gap] at h1
  let pieces : ℕ := 100 * 𝓹 * A₀
  have hpieces : 0 < pieces := by
    have := char_pos
    unfold pieces
    positivity
  let A_duo : ℕ := 400 * 𝓹 * A₀
  have hA_duo : 0 < A_duo := by
    have := char_pos
    unfold A_duo
    positivity
  obtain ⟨k_duo, hk_duo, hduo_main⟩ := flex_duo_uniform A_duo 10 12 hA_duo
  let C_tri : ℝ := 1001 * Real.exp 9 / euler 1
  have hC_tri : 0 < C_tri := by
    have he1 := euler_pos 1
    unfold C_tri
    positivity
  let C_root : ℝ := 4 * (pieces : ℝ) * Real.sqrt (1027 * C_tri)
  have hC_root_nn : 0 ≤ C_root := by unfold C_root; positivity
  let k : ℝ := min (min k_duo (gap / (4 * (8 + (𝓹 : ℝ)))))
    (min (min (1 / 4) (1 - d)) (ε / (C_root + 1)))
  have hp_pos : (0 : ℝ) < (𝓹 : ℝ) := by exact_mod_cast char_pos
  have hd1 : 0 < 1 - d := by linarith
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_duo : κ < k_duo := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_gap : κ < gap / (4 * (8 + (𝓹 : ℝ))) :=
    hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_4 : κ < 1 / 4 := hκk.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hκ_d : κ < 1 - d := hκk.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hκ_ε : κ < ε / (C_root + 1) := hκk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N_duo, hN_duo⟩ := hduo_main κ hκ0 hκ_duo
  set Q : ℕ := ⌊1 / κ⌋₊
  have hQ_pos : 1 ≤ Q := by
    apply Nat.le_floor
    have h1 : (1 : ℝ) < 1 / κ := by rw [one_lt_div hκ0]; linarith
    linarith
  let c₀ : ℝ := C_tri * (euler 1) ^ 4 / 16
  have hc₀ : 0 < c₀ := by
    have he1 := euler_pos 1
    unfold c₀
    positivity
  obtain ⟨C_pow5, hC_pow5⟩ := exists_nat_gt (1 / (c₀ * κ ^ 10))
  obtain ⟨C_near, hC_near⟩ := exists_nat_gt (2 * triFactor 0 / κ ^ 10)
  obtain ⟨C_exp_nat, hC_exp_nat⟩ := exists_nat_gt (9 * ((2 : ℝ) ^ Q) ^ 2 / (c₀ * κ ^ 10))
  let M_Q : ℕ := 2 * (Q + 1)
  have hM_Q : 0 < M_Q := by unfold M_Q; positivity
  obtain ⟨Y_exp, hY_exp⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_exp_nat + 1) 8)
  let N_exp_y : ℕ := ⌈((Y_exp : ℝ) + 1) / κ⌉₊ + 1
  let N_gap : ℕ := ⌈16 / gap⌉₊ + 1
  let N_y : ℕ := max (⌈2 / κ⌉₊ + 1) (max N_exp_y N_gap)
  let N_all : ℕ := max (max N_duo (max (C_pow5 + 1) (C_near ^ 2 + 1))) (max N_y 100)
  refine ⟨N_all, fun n hn => ?_⟩
  have hn_duo : N_duo ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_pow5 : C_pow5 + 1 ≤ n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
  have hn_near : C_near ^ 2 + 1 ≤ n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn100 : 100 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by omega
  intro y a ha h hh0 hh_top f hf
  have hh_deg : h.natDegree ≤ n := h_natDegree_le hh_top
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    apply half_kappa_n_le_y hκ0
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    exact hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
  have hy1 : 1 ≤ y := by
    have h1 : 2 / κ ≤ (n : ℝ) := by
      have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
      have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
      exact hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ_div : n / (y + 1) ≤ Q := floor_div_le_Q hκ0 hn1
  have hy_ge_Y : Y_exp ≤ y := by
    have hc : ((Y_exp : ℝ) + 1) / κ ≤ (⌈((Y_exp : ℝ) + 1) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : N_exp_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
    have h1 : ((Y_exp : ℝ) + 1) / κ ≤ (n : ℝ) :=
      hc.trans (by exact_mod_cast (show ⌈((Y_exp : ℝ) + 1) / κ⌉₊ ≤ n by dsimp only [N_exp_y] at hle; omega))
    have h2 : (Y_exp : ℝ) + 1 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by linarith)
  have hn_le_MQ : n ≤ M_Q * y := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have h2 : (n : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (κ * (n : ℝ))
      have hprod := mul_lt_mul'' h1 hlt (by positivity) (by positivity)
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by
        rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    have h4 : (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) := by
      unfold M_Q
      push_cast
      nlinarith
    exact_mod_cast h4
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
  have htau_absorb : 1 / (n : ℝ) ^ 12 ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 10 := by
    refine le_trans ?_ hav_low
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 / (c₀ * κ ^ 10) ≤ (n : ℝ) :=
      hC_pow5.le.trans (by exact_mod_cast (show C_pow5 ≤ n by omega))
    have h2 : (1 : ℝ) ≤ c₀ * κ ^ 10 * (n : ℝ) := by
      rwa [div_le_iff₀ (by positivity), mul_comm (n : ℝ)] at h1
    have h3 : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 11 :=
      pow_le_pow_right₀ (by exact_mod_cast hn1) (by decide)
    have h4 : (n : ℝ) ^ 12 = (n : ℝ) ^ 11 * (n : ℝ) := by ring
    rw [h4]
    nlinarith [pow_nonneg hn_pos.le 7, pow_nonneg hn_pos.le 11]
  have hrej_absorb : (1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 / (𝓺 : ℝ) ^ y ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 10 := by
    refine le_trans ?_ hav_low
    have hexp_n : ((C_exp_nat + 1 : ℕ) : ℝ) * (n : ℝ) ^ 8 ≤ (𝓺 : ℝ) ^ y := by
      exact_mod_cast hY_exp y hy_ge_Y n hn_le_MQ
    have h1 : 1 + 8 * (n : ℝ) ≤ 9 * (n : ℝ) := by
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have h2 : 9 * ((2 : ℝ) ^ Q) ^ 2 ≤ ((C_exp_nat + 1 : ℕ) : ℝ) * (c₀ * κ ^ 10) := by
      have hc := (div_lt_iff₀ (by positivity : 0 < c₀ * κ ^ 10)).mp hC_exp_nat
      push_cast
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 * (n : ℝ) ^ 7
          ≤ (9 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 * (n : ℝ) ^ 7 := by gcongr
      _ = (9 * ((2 : ℝ) ^ Q) ^ 2) * (n : ℝ) ^ 8 := by ring
      _ ≤ (((C_exp_nat + 1 : ℕ) : ℝ) * (c₀ * κ ^ 10)) * (n : ℝ) ^ 8 := by gcongr
      _ = c₀ * κ ^ 10 * (((C_exp_nat + 1 : ℕ) : ℝ) * (n : ℝ) ^ 8) := by ring
      _ ≤ c₀ * κ ^ 10 * (𝓺 : ℝ) ^ y := by gcongr
  have hnear_absorb : 2 * (Nat.sqrt n : ℝ) * triFactor 0 ≤ (n : ℝ) * κ ^ 10 := by
    have h1 : 2 * triFactor 0 / κ ^ 10 ≤ (Nat.sqrt n : ℝ) := by
      have hsq : C_near ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
      exact hC_near.le.trans (by exact_mod_cast hsq)
    have h2 : 2 * triFactor 0 ≤ (Nat.sqrt n : ℝ) * κ ^ 10 := by
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    have h3 : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt n), pow_nonneg hκ0.le 10]
  let part_A (u' : ℕ) : ℕ := u' / (n / pieces + 1)
  have hpart_range : ∀ u' ≤ n, part_A u' ∈ range pieces := fun u' hu' =>
    mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (hu'.trans_lt (Nat.lt_mul_div_succ _ hpieces)))
  have hpart_diam : ∀ u' w', part_A u' = part_A w' → w' ≤ u' + n / pieces := by
    intro u' w' hp
    let k_step := n / pieces + 1
    have h₀ := Nat.mod_add_div u' k_step
    have h₁ := Nat.mod_add_div w' k_step
    have h₂ : w' % k_step < n / pieces + 1 := Nat.mod_lt w' (Nat.succ_pos (n / pieces))
    have heq : u' / k_step = w' / k_step := hp
    rw [heq] at h₀
    omega
  have hband_bound : ∀ v ∈ primeDegRange d y n, ∀ i ∈ range pieces,
      let U_band := ((degRange u U n).filter fun u' => v < u').filter fun u' => part_A u' = i
      |∑ u' ∈ U_band, relaxedCell d y n a h f v u'| ≤
        Real.sqrt (1027 * C_tri) * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h := by
    intro v hv i _
    set U_band := ((degRange u U n).filter fun u' => v < u').filter fun u' => part_A u' = i
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hvn : v < n := (mem_Ioo.mp (mem_filter.mp hv).1).2
    have hy_le_nv : y ≤ n - v := by
      have h1 : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
      have h2 : (y : ℝ) + (v : ℝ) ≤ (n : ℝ) := by nlinarith
      have h3 : y + v ≤ n := by exact_mod_cast h2
      omega
    have hU_card : (U_band.card : ℝ) ≤ (n : ℝ) := by
      have hsub : U_band ⊆ Icc 1 n := by
        intro u' hu'
        have h1 := mem_filter.mp (mem_filter.mp hu').1
        have hu'lt : u' < n + 1 := mem_range.mp (mem_filter.mp h1.1).1
        have hvu' : v < u' := h1.2
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      exact_mod_cast (card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
    have hpair_ordered : ∀ w' ∈ U_band, ∀ u' ∈ U_band, u' ≤ w' →
        |pairA a y v w' u' (n - v) n h| ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            ((1026 * κ ^ 10) + if w' < u' + Nat.sqrt n then triFactor 0 else 0) := by
      intro w' hw' u' hu' huw
      have hw'_info := mem_filter.mp (mem_filter.mp hw').1
      have hu'_info := mem_filter.mp (mem_filter.mp hu').1
      have hvu' : v < u' := hu'_info.2
      have hvw' : v < w' := hw'_info.2
      have hw'U : (w' : ℝ) ≤ U * (n : ℝ) := (mem_filter.mp hw'_info.1).2.2
      have hu'U : (u' : ℝ) ≤ U * (n : ℝ) := (mem_filter.mp hu'_info.1).2.2
      have hdiam : w' ≤ u' + n / pieces :=
        hpart_diam u' w' ((mem_filter.mp hu').2.trans (mem_filter.mp hw').2.symm)
      have hsum_lt : v + u' + w' < n := by
        have h1 : (v : ℝ) + (u' : ℝ) + (w' : ℝ) < (n : ℝ) := by
          have : (v : ℝ) + (u' : ℝ) + (w' : ℝ) < (d + 2 * U) * (n : ℝ) := by linarith
          nlinarith
        exact_mod_cast h1
      set m : ℕ := n - v - u' - w'
      have hm_eq : v + u' + w' + m = n := by omega
      have hm_gap_real : gap * (n : ℝ) ≤ (m : ℝ) := by
        have h1 : (v : ℝ) + (u' : ℝ) + (w' : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hm_eq
        unfold gap
        linarith
      have hm_room : n / A₀ ≤ m := by
        have hdiv : (A₀ : ℝ) * ((n / A₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.mul_div_le n A₀
        have h1 : ((n / A₀ : ℕ) : ℝ) ≤ (m : ℝ) := by
          have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := by exact_mod_cast hA₀
          nlinarith [hA₀_gap, hm_gap_real, hdiv]
        exact_mod_cast h1
      have hm_duo : (𝓹 - 1) * (w' - u') + 30 * (𝓹 * (n / A_duo)) ≤ m := by
        have hgen : ∀ c : ℕ, c * (𝓹 * (n / (c * 𝓹 * A₀))) ≤ n / A₀ := by
          intro c
          rw [← mul_assoc, Nat.mul_comm (c * 𝓹) A₀, ← Nat.div_div_eq_div_mul]
          exact Nat.mul_div_le _ _
        have h1 := hgen 100
        have h2 := hgen 400
        have hdiam' : w' - u' ≤ n / (100 * 𝓹 * A₀) := by
          dsimp only [pieces] at hdiam
          omega
        have h3 : (𝓹 - 1) * (w' - u') ≤ 𝓹 * (n / (100 * 𝓹 * A₀)) :=
          Nat.mul_le_mul (Nat.sub_le 𝓹 1) hdiam'
        have h4 : 30 * (𝓹 * (n / A_duo)) = 30 * (𝓹 * (n / (400 * 𝓹 * A₀))) := rfl
        omega
      have g_size : Slice.Size v w' u' (n - v) (n - w') (n - u') m :=
        ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
      have hrej := reject_total_A (h₁ := n - w') (h₂ := n - u') (w' := w') (u' := u')
        ha hh0 hh_deg hvy (by omega : v + (n - v) ≤ n) hy_le_nv hQ_div
      have hrej_norm :
          (1 + 8 * (n : ℝ)) * (𝓺 : ℝ) ^ (2 * v + (n - v) - y) * ((2 : ℝ) ^ Q) ^ 2 ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 10) := by
        have hpow : (𝓺 : ℝ) ^ (2 * v + (n - v) - y) * (𝓺 : ℝ) ^ y = (𝓺 : ℝ) ^ (n + v) := by
          rw [← pow_add, show 2 * v + (n - v) - y + y = n + v by omega]
        have hqpos : (0 : ℝ) < (𝓺 : ℝ) ^ y := by positivity
        have heq : (1 + 8 * (n : ℝ)) * (𝓺 : ℝ) ^ (2 * v + (n - v) - y) * ((2 : ℝ) ^ Q) ^ 2 =
            (𝓺 : ℝ) ^ (n + v) * ((1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 / (𝓺 : ℝ) ^ y) := by
          rw [← hpow]
          field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left hrej_absorb (by positivity)
      have hbase_le : |pairA a y v w' u' (n - v) n h| ≤
          (∑ q ∈ (Slice.rows y v w' u' h).filter (usableA a y v w' u' (n - v) (n - w') (n - u') h),
            lineA a y (n - w') (n - u') (n - v) h q) +
          (∑ q ∈ (Slice.rows y v w' u' h).filter (fun q => ¬ usableA a y v w' u' (n - v) (n - w') (n - u') h q),
            lineA a y (n - w') (n - u') (n - v) h q) := by
        refine (pairA_bound a y v w' u' (n - v) n h).trans ?_
        rw [← sum_filter_add_sum_filter_not (Slice.rows y v w' u' h)
          (usableA a y v w' u' (n - v) (n - w') (n - u') h)]
      have hm_pow : m + 2 * v + u' + w' = n + v := by omega
      by_cases hfar : u' + Nat.sqrt n ≤ w'
      · have hnotnear : ¬ w' < u' + Nat.sqrt n := by omega
        rw [ite_eq_right hnotnear, add_zero]
        have hest : DuoEstimate v u' w' m (n - w') (n - u') y y ((2 : ℝ) ^ 10 * κ ^ 10) (1 / (n : ℝ) ^ 12) :=
          hN_duo n hn_duo v u' w' m (n - w') (n - u')
            (by omega) hfar hm_eq hm_duo (by omega) (by omega) (by omega) (by omega)
        have hret := retained_total_A (h := h) ha g_size hy1 hvy (by omega) (by omega) hest (by positivity)
        rw [hm_pow] at hret
        have htot :
            |pairA a y v w' u' (n - v) n h| ≤
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * ((2 : ℝ) ^ 10 * κ ^ 10) +
              1 / (n : ℝ) ^ 12) +
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 10) := by
          linarith [hbase_le, hret, hrej, hrej_norm]
        refine htot.trans ?_
        have h1 : (2 : ℝ) ^ 10 = 1024 := by norm_num
        have hqnn : (0 : ℝ) ≤ (𝓺 : ℝ) ^ (n + v) := by positivity
        nlinarith [htau_absorb, h1]
      · have hnear : w' < u' + Nat.sqrt n := by omega
        rw [ite_eq_left hnear]
        have hm_near : 3 + 8 * y + 𝓹 * y ≤ m := by
          have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
          have h1 : (16 : ℝ) / gap ≤ (n : ℝ) := by
            have hc : 16 / gap ≤ (⌈16 / gap⌉₊ : ℝ) := Nat.le_ceil _
            have hle : N_gap ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_y
            exact hc.trans (by exact_mod_cast (show ⌈16 / gap⌉₊ ≤ n by dsimp only [N_gap] at hle; omega))
          have h3 : (3 : ℝ) ≤ (gap / 4) * (n : ℝ) := by
            have h1' : (16 : ℝ) ≤ gap * (n : ℝ) := by rwa [div_le_iff₀ hgap, mul_comm] at h1
            linarith
          have h4 : (8 + (𝓹 : ℝ)) * (y : ℝ) ≤ (gap / 4) * (n : ℝ) := by
            have hk' : (8 + (𝓹 : ℝ)) * κ ≤ gap / 4 := by
              have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (8 + (𝓹 : ℝ)))).mp hκ_gap
              linarith
            nlinarith
          have h5 : (3 : ℝ) + 8 * (y : ℝ) + (𝓹 : ℝ) * (y : ℝ) ≤ (m : ℝ) := by nlinarith [hm_gap_real]
          exact_mod_cast h5
        have hest : DuoEstimate v u' w' m (n - w') (n - u') y y (triFactor 0) 0 :=
          Slice.near_estimate (v := v) (u := u') (w := w') (h₁ := n - w') (h₂ := n - u') hy1 hm_near
        have hret := retained_total_A (h := h) ha g_size hy1 hvy (by omega) (by omega) hest (triFactor_pos 0).le
        rw [hm_pow, add_zero] at hret
        have htot :
            |pairA a y v w' u' (n - v) n h| ≤
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * triFactor 0) +
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 10) := by
          linarith [hbase_le, hret, hrej, hrej_norm]
        refine htot.trans ?_
        have hnn : (0 : ℝ) ≤ (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) := by positivity
        nlinarith [pow_nonneg hκ0.le 10]
    have hpair_both : ∀ w' ∈ U_band, ∀ u' ∈ U_band,
        |pairA a y v w' u' (n - v) n h| ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            ((1026 * κ ^ 10) + if Slice.Near n w' u' then triFactor 0 else 0) := by
      intro w' hw' u' hu'
      rcases le_total u' w' with hle | hle
      · refine (hpair_ordered w' hw' u' hu' hle).trans ?_
        have hiff : w' < u' + Nat.sqrt n ↔ Slice.Near n w' u' := by
          unfold Slice.Near
          omega
        simp only [hiff, le_refl]
      · rw [pairA_swap]
        refine (hpair_ordered u' hu' w' hw' hle).trans ?_
        have hiff : u' < w' + Nat.sqrt n ↔ Slice.Near n w' u' := by
          unfold Slice.Near
          omega
        simp only [hiff, le_refl]
    have hrow_sum : ∀ w' ∈ U_band,
        (∑ u' ∈ U_band, |pairA a y v w' u' (n - v) n h|) ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            (1027 * (n : ℝ) * κ ^ 10) := by
      intro w' hw'
      refine (sum_le_sum fun u' hu' => hpair_both w' hw' u' hu').trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
      have hnear_c : ((U_band.filter (Slice.Near n w')).card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
        have hsub : U_band.filter (Slice.Near n w') ⊆
            Ico (w' - Nat.sqrt n) (w' + Nat.sqrt n) := by
          intro u' hu'
          have hnr := (mem_filter.mp hu').2
          unfold Slice.Near at hnr
          exact mem_Ico.mpr ⟨by omega, by omega⟩
        have hnat : (U_band.filter (Slice.Near n w')).card ≤ 2 * Nat.sqrt n := by
          refine (card_le_card hsub).trans ?_
          rw [Nat.card_Ico]
          omega
        exact_mod_cast hnat
      have h1 : (U_band.card : ℝ) * (1026 * κ ^ 10) ≤ (n : ℝ) * (1026 * κ ^ 10) :=
        mul_le_mul_of_nonneg_right hU_card (by positivity)
      have h2 : ((U_band.filter (Slice.Near n w')).card : ℝ) * triFactor 0 ≤ (n : ℝ) * κ ^ 10 :=
        (mul_le_mul_of_nonneg_right hnear_c (triFactor_pos 0).le).trans hnear_absorb
      linarith
    have hdouble_sum :
        (∑ w' ∈ U_band, ∑ u' ∈ U_band, |pairA a y v w' u' (n - v) n h|) ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            (1027 * (n : ℝ) ^ 2 * κ ^ 10) := by
      refine (sum_le_sum hrow_sum).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hnn : 0 ≤ (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
          (1027 * (n : ℝ) * κ ^ 10) := by positivity
      exact (mul_le_mul_of_nonneg_right hU_card hnn).trans_eq (by ring)
    have hsupp := Slice.support_size (e := n - v) (by omega : 0 < y) (by omega : 0 < n - v)
    have hsq_le :
        |∑ u' ∈ U_band, relaxedCell d y n a h f v u'| ^ 2 ≤
          (Real.sqrt (1027 * C_tri) * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
            (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) ^ 2 := by
      refine (square_bound_A hvy U_band hf).trans ?_
      have hpow : (𝓺 : ℝ) ^ (n - v) * (𝓺 : ℝ) ^ (n + v) = ((𝓺 : ℝ) ^ n) ^ 2 := by
        rw [← pow_add, sq, ← pow_add, show n - v + (n + v) = n + n by omega]
      refine (mul_le_mul hsupp hdouble_sum
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
      have hsqrt_sq : (Real.sqrt (1027 * C_tri)) ^ 2 = 1027 * C_tri :=
        Real.sq_sqrt (by positivity)
      apply le_of_eq
      calc
        (𝓺 : ℝ) ^ (n - v) / (y : ℝ) *
            ((𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
              (1027 * (n : ℝ) ^ 2 * κ ^ 10))
            = (1027 * C_tri) * κ ^ 10 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 4) *
                ((𝓺 : ℝ) ^ (n - v) * (𝓺 : ℝ) ^ (n + v)) * (OddGoldbach.avoid y h) ^ 2 := by ring
        _ = (Real.sqrt (1027 * C_tri)) ^ 2 * κ ^ 10 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 4) *
                ((𝓺 : ℝ) ^ n) ^ 2 * (OddGoldbach.avoid y h) ^ 2 := by rw [hsqrt_sq, hpow]
        _ = (Real.sqrt (1027 * C_tri) * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
                (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (by positivity)) (by positivity)) (by positivity)) (avoid_positive y h).le)
  have hV_sum : ∀ v ∈ primeDegRange d y n,
      |∑ u' ∈ (degRange u U n).filter (fun u' => v < u'), relaxedCell d y n a h f v u'| ≤
        (pieces : ℝ) * (Real.sqrt (1027 * C_tri) * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
    intro v hv
    have hmaps : ∀ u' ∈ (degRange u U n).filter (fun u' => v < u'), part_A u' ∈ range pieces :=
      fun u' hu' => hpart_range u' (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hu').1).1))
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i hi => hband_bound v hv i hi).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have hV_card : ((primeDegRange d y n).card : ℝ) ≤ (n : ℝ) := by
    have hsub : primeDegRange d y n ⊆ range n := fun v hv =>
      mem_range.mpr (mem_Ioo.mp (mem_filter.mp hv).1).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range n)
  have hny : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by
    rw [div_le_div_iff₀ hy_pos hκ0]
    linarith [hy_half]
  have hn2y2 : (n : ℝ) ^ 2 / (y : ℝ) ^ 2 ≤ 4 / κ ^ 2 := by
    calc
      (n : ℝ) ^ 2 / (y : ℝ) ^ 2 = ((n : ℝ) / (y : ℝ)) ^ 2 := (div_pow _ _ 2).symm
      _ ≤ (2 / κ) ^ 2 := pow_le_pow_left₀ (by positivity) hny 2
      _ = 4 / κ ^ 2 := by ring
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hV_sum).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ (pieces : ℝ) * (Real.sqrt (1027 * C_tri) * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
      (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (by positivity)) (by positivity)) (by positivity)) (avoid_positive y h).le)
  have hCκ : C_root * κ ≤ ε := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < C_root + 1)).mp hκ_ε
    nlinarith
  calc
    ((primeDegRange d y n).card : ℝ) *
        ((pieces : ℝ) * (Real.sqrt (1027 * C_tri) * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h))
        ≤ (n : ℝ) * ((pieces : ℝ) * (Real.sqrt (1027 * C_tri) * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h)) := mul_le_mul_of_nonneg_right hV_card hnn
    _ = ((pieces : ℝ) * Real.sqrt (1027 * C_tri) * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)) *
          ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
    _ ≤ ((pieces : ℝ) * Real.sqrt (1027 * C_tri) * κ ^ 5 * (4 / κ ^ 2)) *
          ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
    _ = (C_root * κ) * κ ^ 2 * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            unfold C_root; field_simp
    _ ≤ ε * κ ^ 2 * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
    _ ≤ ε * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
    _ = ε * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring

end

end DswLeastPrime

end
