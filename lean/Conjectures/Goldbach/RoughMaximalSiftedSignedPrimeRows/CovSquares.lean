import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovRaw

-- Adapted from allezgavin, RoughAsymmetricMaximalSiftedCovariance.Squares (Codex, GPT-6.3-Astra and GPT-6.2-Sol).
open Finset
open scoped Classical
open ReflectedTail (tau)
noncomputable section
namespace QCov

-- The covering and moment estimates use carl-joseph-lee's ReflectedTail.
variable {N n d q U V : ℕ} {η : ℝ}

private def sqCut (N : ℕ) (η : ℝ) := max 1 ⌊z N η / 2⌋₊
private def sqPrimes (N : ℕ) (η : ℝ) := (Ioc (sqCut N η) N).filter Nat.Prime
private def sqBad (N : ℕ) (η : ℝ) :=
  (Icc 1 N).filter fun n => ∃ p ∈ sqPrimes N η, p^2 ∣ n
private def sqBoth (N : ℕ) (η : ℝ) :=
  (Ico 1 N).filter fun n => n ∈ sqBad N η ∨ N-n ∈ sqBad N η

private lemma sqTail (h : B N η) :
    (∑ p ∈ sqPrimes N η, ((p^2:ℕ):ℝ)⁻¹) ≤ 4 / z N η := by
  have hc : 1 ≤ sqCut N η := le_max_left _ _
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans
    ((ReflectedTail.tail_sq N _ hc).trans ?_)
  have hc' : (1:ℝ) ≤ sqCut N η := by exact_mod_cast hc
  have hf : (⌊z N η / 2⌋₊:ℝ) ≤ sqCut N η := Nat.cast_le.mpr (le_max_right _ _)
  rw [div_le_div_iff₀ (by linarith) (zp h)]
  linarith [Nat.lt_floor_add_one (z N η / 2)]

private lemma sqPos (p : ℕ) (hp : p ∈ sqPrimes N η) : 1 ≤ p^2 :=
  Nat.one_le_pow _ _ (mem_filter.mp hp).2.pos

private lemma sqOk (h : B N η) (hn : n ∈ Icc 1 N) (hc : n.Coprime N)
    (hm : n.Coprime (m N η)) (he : n ∉ sqBad N η) : ok N η n := by
  have hr := rough h hc hm
  refine ⟨hc, Nat.squarefree_iff_prime_squarefree.mpr ?_, hr⟩
  intro p hp hd
  obtain ⟨hn1,hnN⟩ := mem_Icc.mp hn
  have hpn := (dvd_mul_right p p).trans hd
  have hzp := hr p (Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩)
  have hlt : sqCut N η < p := by
    apply max_lt hp.one_lt
    have hf := Nat.floor_le (show 0 ≤ z N η / 2 by have := zp h; positivity)
    have hz := zp h
    exact_mod_cast (show (⌊z N η / 2⌋₊:ℝ) < p by linarith)
  apply he
  exact mem_filter.mpr ⟨hn,p,mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hlt,(Nat.le_of_dvd hn1 hpn).trans hnN⟩,hp⟩,by rwa [sq]⟩

private lemma sqMoment (h : B N η) (r R : ℕ) (hR : R ≤ N) :
    (∑ i ∈ Icc 1 R, tau i ^ r) ≤ (R:ℝ) * A N ^ (2^r:ℕ) := by
  have hb : (∑ i ∈ Icc 1 R, tau i ^ r / (i:ℝ)) ≤ A N ^ (2^r:ℕ) :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hR)
      (by intros; unfold tau; positivity)).trans (ReflectedTail.allMoments N (np h) r)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg R))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi0 : (0:ℝ) < i := Nat.cast_pos.mpr (mem_Icc.mp hi).1
  rw [← mul_div_assoc, le_div_iff₀ hi0, mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hi).2)
    (by unfold tau; positivity)

private lemma sqWeight (h : B N η) :
    (∑ n ∈ sqBad N η, tau n) ≤ 3 * N * A N^2 * (4 / z N η) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqTail h) (by positivity))
  apply ReflectedTail.cover (N := N) (sqBad N η) (sqPrimes N η) (fun p => p^2) (3 * N * A N^2) tau (by intros; unfold tau; positivity)
    (fun n hn => mem_filter.mp hn) sqPos
  intro p hp
  have ht : tau (p^2) = 3 := by
    rw [tau, Nat.divisors_prime_pow (mem_filter.mp hp).2, card_map, card_range]
    norm_num
  have hm : (∑ j ∈ Icc 1 (N / p^2), tau j) ≤ ((N / p^2:ℕ):ℝ) * A N^2 := by
    simpa using sqMoment h 1 (N / p^2) (Nat.div_le_self ..)
  calc
    (∑ j ∈ Icc 1 (N / p^2), tau (p^2*j)) ≤ ∑ j ∈ Icc 1 (N / p^2), 3 * tau j := by
      refine sum_le_sum fun j _ => ?_
      exact (ReflectedTail.tmul (p^2) j).trans_eq (congrArg (· * tau j) ht)
    _ ≤ 3 * (((N / p^2:ℕ):ℝ) * A N^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ 3 * (((N:ℝ) / (p^2:ℕ)) * A N^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right Nat.cast_div_le (sq_nonneg _)) (by norm_num)
    _ = _ := by rw [div_eq_mul_inv]; ring

private lemma sqCount (h : B N η) :
    ((sqBoth N η).card:ℝ) ≤ (N:ℝ) * (4 / z N η + 4 / z N η) := by
  have hs : ReflectedTail.Light N (sqBad N η) (4 / z N η) :=
    ReflectedTail.light (np h) (ReflectedTail.allMoments N (np h))
      _ _ (fun p => p^2) (fun n hn => mem_filter.mp hn) sqPos (sqTail h)
  exact ReflectedTail.badSet hs hs

private lemma sqFourth (h : B N η) (f : ℕ → ℕ) (hi : Set.InjOn f ↑(sqBoth N η))
    (hf : ∀ n ∈ sqBoth N η, f n ∈ Icc 1 N) :
    (∑ n ∈ sqBoth N η, tau (f n)^4) ≤ (N:ℝ) * A N^16 := by
  refine le_trans (sum_le_sum_of_injOn f hi (image_subset_iff.mpr hf)
    (fun i _ => le_rfl) ?_) (sqMoment h 4 N le_rfl)
  intros
  positivity

private lemma sqJoint (h : B N η) :
    (∑ n ∈ sqBoth N η, tau n * tau (N-n)) ≤ 12 * N * A N^8 / Real.sqrt (z N η) := by
  have hn (n : ℕ) (hn : n ∈ sqBoth N η) := mem_Ico.mp (mem_filter.mp hn).1
  have hf := sqFourth h (fun n => n) (fun _ _ _ _ e => e)
    (fun n e => mem_Icc.mpr ⟨(hn n e).1,(hn n e).2.le⟩)
  have hg := sqFourth h (fun n => N-n) (fun i a j b e => by
    have := hn i a
    have := hn j b
    dsimp at e
    omega) (fun n e => mem_Icc.mpr (by have := hn n e; omega))
  have hs : (∑ n ∈ sqBoth N η, (tau n * tau (N-n))^2) ≤ (N:ℝ)*A N^16 := by
    have he : 2 * (∑ n ∈ sqBoth N η, (tau n * tau (N-n))^2) ≤
        (∑ n ∈ sqBoth N η, tau n^4) + ∑ n ∈ sqBoth N η, tau (N-n)^4 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (tau i ^ 2 - tau (N-i) ^ 2)]
    linarith only [he,hf,hg]
  have hc := sum_mul_sq_le_sq_mul_sq (sqBoth N η) (fun _ => (1:ℝ))
    (fun n => tau n * tau (N-n))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  have hz := zp h
  apply le_of_sq_le_sq _ (by positivity)
  refine hc.trans ((mul_le_mul (sqCount h) hs (by positivity) (by positivity)).trans ?_)
  rw [div_pow, Real.sq_sqrt hz.le]
  field_simp
  nlinarith [show 0 ≤ (N:ℝ)^2 * A N^16 by positivity]

private def sqDiv (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private lemma sqDivNonneg (d n : ℕ) : 0 ≤ sqDiv d n := by
  unfold sqDiv
  split <;> norm_num

private lemma sqDivSum (t : Finset ℕ) (hn : 0 < n) : (∑ d ∈ t, sqDiv d n) ≤ tau n := by
  rw [tau]
  simp only [sqDiv, sum_boole]
  exact Nat.cast_le.mpr (card_le_card fun d hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩)

private lemma sqDiff {s t u : Finset ℕ} (hs : s ⊆ t) (hu : t \ s ⊆ u) :
    |(s.card:ℝ) - t.card| ≤ u.card := by
  have ha := card_le_card hs
  have hb := card_le_card hu
  rw [card_sdiff_of_subset hs] at hb
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ha))]
  rw [← Nat.cast_sub ha]
  exact Nat.cast_le.mpr hb

private lemma sqJ (N d : ℕ) (η : ℝ) :
    J N η d = (((TS.I N 0 N).filter fun n => d ∣ n ∧ n.Coprime (m N η)).card:ℝ) := by
  simp only [J, TS.H, ← ite_and, sum_boole]

private lemma sqK (N l r d q : ℕ) (η : ℝ) :
    K N η l r d q = (((TS.I N l r).filter fun n => (d ∣ n ∧ q ∣ N-n) ∧
      n.Coprime (m N η) ∧ (N-n).Coprime (m N η)).card:ℝ) := by
  simp only [K, TS.K, TS.H, ite_mul, zero_mul, one_mul, ← ite_and, sum_boole]

private lemma sqOnePoint (h : B N η) (d : ℕ) :
    |M N η d - L N / N * J N η d| ≤ L N / N * ∑ n ∈ sqBad N η, sqDiv d n := by
  have hl : 0 ≤ L N / N := div_nonneg (lp h).le (nr h).le
  rw [M, ← mul_sub, abs_mul, abs_of_nonneg hl, sqJ]
  apply mul_le_mul_of_nonneg_left _ hl
  simp only [sqDiv, sum_boole]
  apply sqDiff
  · intro n hn
    obtain ⟨hi,ho,hd⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,h2⟩,ho.1⟩,
      hd,cop_m h1 ho⟩
  · intro n hn
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hn
    obtain ⟨hi,hd,hm⟩ := mem_filter.mp ht
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    have hnN := (mem_Ico.mp hi).2
    have h1 : 1 ≤ n := by
      by_contra! he
      have hz : n = 0 := by omega
      rw [hz, Nat.coprime_zero_left] at hc
      have := h.1
      omega
    refine mem_filter.mpr ⟨?_,hd⟩
    by_contra he
    exact hs (mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, hnN⟩,
      sqOk h (mem_Icc.mpr ⟨h1,hnN.le⟩) hc hm he,hd⟩)

private lemma sqPairPoint (h : B N η) {l r : ℕ} (hl : 1 ≤ l) (hr : r ≤ N) (d q : ℕ) :
    |H N η l r d q - K N η l r d q| ≤
      ∑ n ∈ sqBoth N η, sqDiv d n * sqDiv q (N-n) := by
  rw [H, sqK]
  simp only [sqDiv, ite_mul, zero_mul, one_mul, ← ite_and, sum_boole]
  apply sqDiff
  · intro n hn
    obtain ⟨hi,ho,ho',hd,hq⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,ho.1⟩,⟨hd,hq⟩,
      cop_m (hl.trans h1) ho,cop_m (by omega) ho'⟩
  · intro n hn
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hn
    obtain ⟨hi,⟨hd,hq⟩,hm,hm'⟩ := mem_filter.mp ht
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hl.trans h1, h2.trans_le hr⟩,?_⟩,hd,hq⟩
    by_contra! he
    have hc' := (Nat.coprime_self_sub_left (show n ≤ N by omega)).mpr hc
    exact hs (mem_filter.mpr ⟨hi,sqOk h (mem_Icc.mpr (by omega)) hc hm he.1,
      sqOk h (mem_Icc.mpr (by omega)) hc' hm' he.2,hd,hq⟩)

theorem square_errors : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (η : ℝ), B N η →
    (∀ R : ℕ, (∑ d ∈ D N η R, |M N η d - L N / N * J N η d|) ≤ C * A N^3 / z N η) ∧
    ∀ (U V : ℕ) (l r : ℕ → ℕ → ℕ),
    (∀ d ∈ D N η U, ∀ q ∈ D N η V, 1 ≤ l d q ∧ l d q ≤ r d q ∧ r d q ≤ N) →
    (∑ d ∈ D N η U, ∑ q ∈ D N η V,
      |H N η (l d q) (r d q) d q - K N η (l d q) (r d q) d q|) ≤
      C * N * A N^8 / Real.sqrt (z N η) := by
  refine ⟨12,by norm_num,?_⟩
  intro N η h
  constructor
  · intro R
    have hn := nr h
    have hz := zp h
    have hl : 0 ≤ L N / N := div_nonneg (lp h).le hn.le
    refine le_trans (sum_le_sum fun d _ => sqOnePoint h d) ?_
    rw [← mul_sum, sum_comm]
    calc
      _ ≤ L N / N * (∑ n ∈ sqBad N η, tau n) := mul_le_mul_of_nonneg_left
        (sum_le_sum fun n hn => sqDivSum _ (mem_Icc.mp (mem_filter.mp hn).1).1) hl
      _ ≤ L N / N * (3 * N * A N^2 * (4 / z N η)) :=
        mul_le_mul_of_nonneg_left (sqWeight h) hl
      _ = L N * (12 * A N^2 / z N η) := by field_simp; ring
      _ ≤ A N * (12 * A N^2 / z N η) :=
        mul_le_mul_of_nonneg_right (by unfold A; linarith) (by positivity)
      _ = _ := by ring
  · intro U V l r hi
    refine le_trans (sum_le_sum fun d hd => sum_le_sum fun q hq =>
      sqPairPoint h (hi d hd q hq).1 (hi d hd q hq).2.2 d q) ?_
    simp_rw [show ∀ d, (∑ q ∈ D N η V, ∑ n ∈ sqBoth N η, sqDiv d n * sqDiv q (N-n)) =
      ∑ n ∈ sqBoth N η, ∑ q ∈ D N η V, sqDiv d n * sqDiv q (N-n) from fun _ => sum_comm]
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) (sqJoint h)
    intro n hn
    have h1 := mem_Ico.mp (mem_filter.mp hn).1
    simp_rw [← mul_sum, ← sum_mul]
    exact mul_le_mul (sqDivSum _ h1.1) (sqDivSum _ (by omega : 0 < N-n))
      (sum_nonneg fun q _ => sqDivNonneg q _) (by unfold tau; positivity)

end QCov
