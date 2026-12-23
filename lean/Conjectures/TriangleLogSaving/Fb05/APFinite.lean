import Conjectures.TriangleLogSaving.Fb05.Model

noncomputable section
namespace Band
open Finset
open scoped Classical

private def apUpto (f : ℕ → ℝ) (N d : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 (N/d), f (k*d)

private theorem apUpto_eq (f : ℕ → ℝ) (N : ℕ) {d : ℕ} (hd : 0 < d) :
    apUpto f N d = ∑ x ∈ (Icc 1 N).filter (d ∣ ·), f x := by
  refine sum_bij (fun k _ => k*d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk1 hd, (Nat.le_div_iff_mul_le hd).mp hk2⟩,
      dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.mul_right_cancel hd h
  · intro x hx
    obtain ⟨hx1, ⟨k, rfl⟩⟩ := mem_filter.mp hx
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hx1
    have hk : 1 ≤ k := Nat.pos_of_mul_pos_left hpos
    exact ⟨k, mem_Icc.mpr ⟨hk, (Nat.le_div_iff_mul_le hd).mpr
      (by rwa [mul_comm])⟩, mul_comm _ _⟩

private theorem apBoxSum (f : ℕ → ℝ) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ x ∈ (box n).filter (d ∣ ·), f x) =
      apUpto f ((n-1)/2) d - apUpto f ((n-1)/4) d := by
  rw [apUpto_eq f _ hd, apUpto_eq f _ hd]
  have he : (box n).filter (d ∣ ·) =
      (Icc 1 ((n-1)/2)).filter (d ∣ ·) \ (Icc 1 ((n-1)/4)).filter (d ∣ ·) := by
    ext x
    simp only [box, mem_filter, mem_sdiff, mem_Icc, mem_Ioc]
    by_cases h : d ∣ x
    · simp [h]
      omega
    · simp [h]
  rw [he]
  apply eq_sub_of_add_eq
  apply sum_sdiff
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
  obtain ⟨hx3, hx4⟩ := mem_Icc.mp hx1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hx3, by omega⟩, hx2⟩

private theorem apSplit (f : ℕ → ℝ) (n : ℕ) {d : ℕ} (hd : Odd d) :
    (∑ x ∈ AP n d, f x) =
      (apUpto f ((n-1)/2) d - apUpto f ((n-1)/4) d) -
      (apUpto f ((n-1)/2) (2*d) - apUpto f ((n-1)/4) (2*d)) := by
  rw [← apBoxSum f n hd.pos, ← apBoxSum f n (Nat.mul_pos Nat.zero_lt_two hd.pos)]
  have he : AP n d = (box n).filter (d ∣ ·) \ (box n).filter (2*d ∣ ·) := by
    ext x
    simp only [AP, pool, mem_filter, mem_sdiff, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    constructor
    · rintro ⟨⟨hx, hx2⟩, hxd⟩
      exact ⟨⟨hx, hxd⟩, fun h => hx2 (dvd_trans (dvd_mul_right _ _) h.2)⟩
    · rintro ⟨⟨hx, hxd⟩, h⟩
      exact ⟨⟨hx, fun hx2 => h ⟨hx, hd.coprime_two_left.mul_dvd_of_dvd_of_dvd hx2 hxd⟩⟩, hxd⟩
  rw [he]
  apply eq_sub_of_add_eq
  apply sum_sdiff
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx1, dvd_trans (dvd_mul_left _ _) hx2⟩

private theorem apUpto_lam (N : ℕ) {d : ℕ} (hd : 0 < d) :
    |apUpto lam N d| = |L (N/d)| := by
  have e : apUpto lam N d = L (N/d) * lam d := by
    unfold apUpto L acc
    rw [sum_mul]
    exact sum_congr rfl fun k hk => lam_mul (mem_Icc.mp hk).1 hd
  rw [e, abs_mul, lam_abs, mul_one]

theorem ap_lam {n d : ℕ} (hd : Odd d) :
    |∑ x ∈ AP n d, lam x| ≤ |L (((n-1)/2)/d)| + |L (((n-1)/4)/d)| +
      |L (((n-1)/2)/(2*d))| + |L (((n-1)/4)/(2*d))| := by
  rw [apSplit lam n hd]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
  rw [apUpto_lam _ hd.pos, apUpto_lam _ hd.pos,
      apUpto_lam _ (Nat.mul_pos Nat.zero_lt_two hd.pos),
      apUpto_lam _ (Nat.mul_pos Nat.zero_lt_two hd.pos), ← add_assoc]

private theorem apUpto_one (N d : ℕ) :
    apUpto (fun _ => 1) N d = ((N / d : ℕ) : ℝ) := by
  rw [apUpto, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one]

private theorem apEndpoint (n : ℕ) {a : ℕ} (ha : 0 < a) :
    |(((n-1)/a : ℕ) : ℝ) - (n:ℝ) / a| ≤ 1 := by
  have hle : (n-1)/a*a ≤ n := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hge : n ≤ ((n-1)/a + 1)*a := by
    have hlt : n-1 < ((n-1)/a + 1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self ((n-1)/a))
    omega
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have h1 : (((n-1)/a : ℕ) : ℝ) ≤ (n:ℝ)/a := by
    rw [le_div_iff₀ ha']
    exact_mod_cast hle
  have h2 : (n:ℝ)/a ≤ (((n-1)/a : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ ha']
    exact_mod_cast hge
  rw [abs_sub_le_iff]
  constructor <;> linarith

private theorem apFour {a b c d u v w z : ℝ}
    (ha : |a-u| ≤ 1) (hb : |b-v| ≤ 1) (hc : |c-w| ≤ 1) (hd : |d-z| ≤ 1) :
    |(a-b) - (c-d) - ((u-v) - (w-z))| ≤ 8 := by
  rw [abs_sub_le_iff] at *
  constructor <;> linarith

theorem ap_count {n d : ℕ} (hd : Odd d) :
    |((AP n d).card:ℝ) - (n:ℝ)/(8*d)| ≤ 8 := by
  have h : ((AP n d).card : ℝ) = ∑ _x ∈ AP n d, (1:ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_one]
  have he : (n:ℝ)/(8*d) =
      ((n:ℝ)/((2*d:ℕ):ℝ) - (n:ℝ)/((4*d:ℕ):ℝ)) -
      ((n:ℝ)/((2*(2*d):ℕ):ℝ) - (n:ℝ)/((4*(2*d):ℕ):ℝ)) := by
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd.pos
    push_cast
    field_simp
    ring
  rw [h, apSplit (fun _ => 1) n hd, he]
  simp only [apUpto_one, Nat.div_div_eq_div_mul]
  have hd0 := hd.pos
  exact apFour (apEndpoint n (by positivity)) (apEndpoint n (by positivity))
    (apEndpoint n (by positivity)) (apEndpoint n (by positivity))

end Band
end
