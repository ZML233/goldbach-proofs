import Mathlib.NumberTheory.Chebyshev

/- Adapted from rousong010, goldbach-proofs PR 8253, revision 02aeabcce67d. -/

namespace GoldbachRousongNumerics

structure Row where
  x : ℕ
  mLo : ℤ
  mHi : ℤ
  deriving DecidableEq, Repr

def rows : List Row :=
  [⟨10000000000, -77, 85⟩,
   ⟨20000000000, -75, 64⟩,
   ⟨40000000000, -73, 80⟩,
   ⟨80000000000, -80, 86⟩,
   ⟨160000000000, -88, 68⟩,
   ⟨320000000000, -88, 78⟩,
   ⟨640000000000, -66, 74⟩,
   ⟨1000000000000, -80, 81⟩,
   ⟨2000000000000, -79, 76⟩,
   ⟨4000000000000, -73, 73⟩,
   ⟨8000000000000, -80, 76⟩,
   ⟨16000000000000, -80, 68⟩,
   ⟨32000000000000, -67, 93⟩,
   ⟨64000000000000, -78, 77⟩,
   ⟨100000000000000, -79, 72⟩,
   ⟨200000000000000, -60, 76⟩,
   ⟨400000000000000, -65, 73⟩,
   ⟨800000000000000, -81, 88⟩,
   ⟨1600000000000000, -66, 86⟩,
   ⟨3200000000000000, -74, 86⟩,
   ⟨6400000000000000, -73, 66⟩,
   ⟨10000000000000000, -88, 74⟩,
   ⟨20000000000000000, -87, 70⟩,
   ⟨40000000000000000, -65, 73⟩,
   ⟨80000000000000000, -82, 77⟩,
   ⟨160000000000000000, -71, 92⟩,
   ⟨320000000000000000, -78, 71⟩,
   ⟨640000000000000000, -94, 82⟩,
   ⟨1280000000000000000, -94, 75⟩,
   ⟨2560000000000000000, -82, 86⟩,
   ⟨5120000000000000000, -83, 94⟩]

def checkRow (r : Row) : Bool :=
  decide (0 < r.x) && decide (r.mLo ≤ r.mHi) && decide (-94 ≤ r.mLo) && decide (r.mHi ≤ 94)

def check : Bool :=
  rows.all checkRow
    && rows.head?.map (fun r => r.x) == some 10000000000
    && rows.getLast?.map (fun r => r.x) == some 5120000000000000000
    && (rows.zip (rows.drop 1)).all (fun p =>
         decide (p.1.x < p.2.x) && decide (p.2.x ≤ 2 * p.1.x))
    && decide ((10 : ℕ) ^ (19 : ℕ) ≤ 2 * 5120000000000000000)

theorem check_ok : check = true := by decide

def Table1Bounds : Prop :=
  ∀ r ∈ rows, ∀ t : ℝ, (r.x : ℝ) ≤ t → t ≤ 2 * (r.x : ℝ) →
    (r.mLo : ℝ) / 100 ≤ (t - Chebyshev.psi t) / Real.sqrt t ∧
      (t - Chebyshev.psi t) / Real.sqrt t ≤ (r.mHi : ℝ) / 100

theorem row_bound (htable : Table1Bounds) (r : Row) (t : ℝ) (hmem : r ∈ rows)
    (hxpos : (0 : ℝ) < (r.x : ℝ)) (hlo : (-94 : ℤ) ≤ r.mLo) (hhi : r.mHi ≤ 94)
    (hx : (r.x : ℝ) ≤ t) (hx2 : t ≤ 2 * (r.x : ℝ)) :
    |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t := by
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le hxpos hx
  have hs : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr htpos
  obtain ⟨h1, h2⟩ := htable r hmem t hx hx2
  have h1' : ((r.mLo : ℝ) / 100) * Real.sqrt t ≤ t - Chebyshev.psi t := by
    rw [le_div_iff₀ hs] at h1; linarith
  have h2' : t - Chebyshev.psi t ≤ ((r.mHi : ℝ) / 100) * Real.sqrt t := by
    rw [div_le_iff₀ hs] at h2; linarith
  have hlo' : (-0.94 : ℝ) ≤ (r.mLo : ℝ) / 100 := by
    have : (-94 : ℝ) ≤ (r.mLo : ℝ) := by exact_mod_cast hlo
    linarith
  have hhi' : (r.mHi : ℝ) / 100 ≤ 0.94 := by
    have : (r.mHi : ℝ) ≤ 94 := by exact_mod_cast hhi
    linarith
  have hleft : -(0.94 * Real.sqrt t) ≤ t - Chebyshev.psi t := by
    have : (-0.94 : ℝ) * Real.sqrt t ≤ ((r.mLo : ℝ) / 100) * Real.sqrt t := by
      exact mul_le_mul_of_nonneg_right hlo' hs.le
    linarith
  have hright : t - Chebyshev.psi t ≤ 0.94 * Real.sqrt t := by
    have : ((r.mHi : ℝ) / 100) * Real.sqrt t ≤ 0.94 * Real.sqrt t := by
      exact mul_le_mul_of_nonneg_right hhi' hs.le
    linarith
  have h := abs_le.mpr ⟨hleft, hright⟩
  rwa [abs_sub_comm] at h

theorem psi_error_bound_094_table (htable : Table1Bounds) (t : ℝ) (h10 : (10 : ℝ) ^ (10 : ℕ) ≤ t)
    (h19 : t ≤ (10 : ℝ) ^ (19 : ℕ)) :
    |Chebyshev.psi t - t| ≤ 0.94 * Real.sqrt t := by
  by_cases hb0 : t ≤ 2 * (10000000000 : ℝ)
  · exact row_bound htable ⟨10000000000, -77, 85⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (10000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (10000000000 : ℝ); linarith [hb0])
  · have hc0 : 2 * (10000000000 : ℝ) < t := lt_of_not_ge hb0
    have hx0 : (20000000000 : ℝ) ≤ t := by
      have hgap : (20000000000 : ℝ) ≤ 2 * (10000000000 : ℝ) := by norm_num
      linarith
    by_cases hb1 : t ≤ 2 * (20000000000 : ℝ)
    · exact row_bound htable ⟨20000000000, -75, 64⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (20000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (20000000000 : ℝ); linarith [hb1])
    · have hc1 : 2 * (20000000000 : ℝ) < t := lt_of_not_ge hb1
      have hx1 : (40000000000 : ℝ) ≤ t := by
        have hgap : (40000000000 : ℝ) ≤ 2 * (20000000000 : ℝ) := by norm_num
        linarith
      by_cases hb2 : t ≤ 2 * (40000000000 : ℝ)
      · exact row_bound htable ⟨40000000000, -73, 80⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (40000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (40000000000 : ℝ); linarith [hb2])
      · have hc2 : 2 * (40000000000 : ℝ) < t := lt_of_not_ge hb2
        have hx2 : (80000000000 : ℝ) ≤ t := by
          have hgap : (80000000000 : ℝ) ≤ 2 * (40000000000 : ℝ) := by norm_num
          linarith
        by_cases hb3 : t ≤ 2 * (80000000000 : ℝ)
        · exact row_bound htable ⟨80000000000, -80, 86⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (80000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (80000000000 : ℝ); linarith [hb3])
        · have hc3 : 2 * (80000000000 : ℝ) < t := lt_of_not_ge hb3
          have hx3 : (160000000000 : ℝ) ≤ t := by
            have hgap : (160000000000 : ℝ) ≤ 2 * (80000000000 : ℝ) := by norm_num
            linarith
          by_cases hb4 : t ≤ 2 * (160000000000 : ℝ)
          · exact row_bound htable ⟨160000000000, -88, 68⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (160000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (160000000000 : ℝ); linarith [hb4])
          · have hc4 : 2 * (160000000000 : ℝ) < t := lt_of_not_ge hb4
            have hx4 : (320000000000 : ℝ) ≤ t := by
              have hgap : (320000000000 : ℝ) ≤ 2 * (160000000000 : ℝ) := by norm_num
              linarith
            by_cases hb5 : t ≤ 2 * (320000000000 : ℝ)
            · exact row_bound htable ⟨320000000000, -88, 78⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (320000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (320000000000 : ℝ); linarith [hb5])
            · have hc5 : 2 * (320000000000 : ℝ) < t := lt_of_not_ge hb5
              have hx5 : (640000000000 : ℝ) ≤ t := by
                have hgap : (640000000000 : ℝ) ≤ 2 * (320000000000 : ℝ) := by norm_num
                linarith
              by_cases hb6 : t ≤ 2 * (640000000000 : ℝ)
              · exact row_bound htable ⟨640000000000, -66, 74⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (640000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (640000000000 : ℝ); linarith [hb6])
              · have hc6 : 2 * (640000000000 : ℝ) < t := lt_of_not_ge hb6
                have hx6 : (1000000000000 : ℝ) ≤ t := by
                  have hgap : (1000000000000 : ℝ) ≤ 2 * (640000000000 : ℝ) := by norm_num
                  linarith
                by_cases hb7 : t ≤ 2 * (1000000000000 : ℝ)
                · exact row_bound htable ⟨1000000000000, -80, 81⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (1000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (1000000000000 : ℝ); linarith [hb7])
                · have hc7 : 2 * (1000000000000 : ℝ) < t := lt_of_not_ge hb7
                  have hx7 : (2000000000000 : ℝ) ≤ t := by
                    have hgap : (2000000000000 : ℝ) ≤ 2 * (1000000000000 : ℝ) := by norm_num
                    linarith
                  by_cases hb8 : t ≤ 2 * (2000000000000 : ℝ)
                  · exact row_bound htable ⟨2000000000000, -79, 76⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (2000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (2000000000000 : ℝ); linarith [hb8])
                  · have hc8 : 2 * (2000000000000 : ℝ) < t := lt_of_not_ge hb8
                    have hx8 : (4000000000000 : ℝ) ≤ t := by
                      have hgap : (4000000000000 : ℝ) ≤ 2 * (2000000000000 : ℝ) := by norm_num
                      linarith
                    by_cases hb9 : t ≤ 2 * (4000000000000 : ℝ)
                    · exact row_bound htable ⟨4000000000000, -73, 73⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (4000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (4000000000000 : ℝ); linarith [hb9])
                    · have hc9 : 2 * (4000000000000 : ℝ) < t := lt_of_not_ge hb9
                      have hx9 : (8000000000000 : ℝ) ≤ t := by
                        have hgap : (8000000000000 : ℝ) ≤ 2 * (4000000000000 : ℝ) := by norm_num
                        linarith
                      by_cases hb10 : t ≤ 2 * (8000000000000 : ℝ)
                      · exact row_bound htable ⟨8000000000000, -80, 76⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (8000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (8000000000000 : ℝ); linarith [hb10])
                      · have hc10 : 2 * (8000000000000 : ℝ) < t := lt_of_not_ge hb10
                        have hx10 : (16000000000000 : ℝ) ≤ t := by
                          have hgap : (16000000000000 : ℝ) ≤ 2 * (8000000000000 : ℝ) := by norm_num
                          linarith
                        by_cases hb11 : t ≤ 2 * (16000000000000 : ℝ)
                        · exact row_bound htable ⟨16000000000000, -80, 68⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (16000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (16000000000000 : ℝ); linarith [hb11])
                        · have hc11 : 2 * (16000000000000 : ℝ) < t := lt_of_not_ge hb11
                          have hx11 : (32000000000000 : ℝ) ≤ t := by
                            have hgap : (32000000000000 : ℝ) ≤ 2 * (16000000000000 : ℝ) := by norm_num
                            linarith
                          by_cases hb12 : t ≤ 2 * (32000000000000 : ℝ)
                          · exact row_bound htable ⟨32000000000000, -67, 93⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (32000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (32000000000000 : ℝ); linarith [hb12])
                          · have hc12 : 2 * (32000000000000 : ℝ) < t := lt_of_not_ge hb12
                            have hx12 : (64000000000000 : ℝ) ≤ t := by
                              have hgap : (64000000000000 : ℝ) ≤ 2 * (32000000000000 : ℝ) := by norm_num
                              linarith
                            by_cases hb13 : t ≤ 2 * (64000000000000 : ℝ)
                            · exact row_bound htable ⟨64000000000000, -78, 77⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (64000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (64000000000000 : ℝ); linarith [hb13])
                            · have hc13 : 2 * (64000000000000 : ℝ) < t := lt_of_not_ge hb13
                              have hx13 : (100000000000000 : ℝ) ≤ t := by
                                have hgap : (100000000000000 : ℝ) ≤ 2 * (64000000000000 : ℝ) := by norm_num
                                linarith
                              by_cases hb14 : t ≤ 2 * (100000000000000 : ℝ)
                              · exact row_bound htable ⟨100000000000000, -79, 72⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (100000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (100000000000000 : ℝ); linarith [hb14])
                              · have hc14 : 2 * (100000000000000 : ℝ) < t := lt_of_not_ge hb14
                                have hx14 : (200000000000000 : ℝ) ≤ t := by
                                  have hgap : (200000000000000 : ℝ) ≤ 2 * (100000000000000 : ℝ) := by norm_num
                                  linarith
                                by_cases hb15 : t ≤ 2 * (200000000000000 : ℝ)
                                · exact row_bound htable ⟨200000000000000, -60, 76⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (200000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (200000000000000 : ℝ); linarith [hb15])
                                · have hc15 : 2 * (200000000000000 : ℝ) < t := lt_of_not_ge hb15
                                  have hx15 : (400000000000000 : ℝ) ≤ t := by
                                    have hgap : (400000000000000 : ℝ) ≤ 2 * (200000000000000 : ℝ) := by norm_num
                                    linarith
                                  by_cases hb16 : t ≤ 2 * (400000000000000 : ℝ)
                                  · exact row_bound htable ⟨400000000000000, -65, 73⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (400000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (400000000000000 : ℝ); linarith [hb16])
                                  · have hc16 : 2 * (400000000000000 : ℝ) < t := lt_of_not_ge hb16
                                    have hx16 : (800000000000000 : ℝ) ≤ t := by
                                      have hgap : (800000000000000 : ℝ) ≤ 2 * (400000000000000 : ℝ) := by norm_num
                                      linarith
                                    by_cases hb17 : t ≤ 2 * (800000000000000 : ℝ)
                                    · exact row_bound htable ⟨800000000000000, -81, 88⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (800000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (800000000000000 : ℝ); linarith [hb17])
                                    · have hc17 : 2 * (800000000000000 : ℝ) < t := lt_of_not_ge hb17
                                      have hx17 : (1600000000000000 : ℝ) ≤ t := by
                                        have hgap : (1600000000000000 : ℝ) ≤ 2 * (800000000000000 : ℝ) := by norm_num
                                        linarith
                                      by_cases hb18 : t ≤ 2 * (1600000000000000 : ℝ)
                                      · exact row_bound htable ⟨1600000000000000, -66, 86⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (1600000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (1600000000000000 : ℝ); linarith [hb18])
                                      · have hc18 : 2 * (1600000000000000 : ℝ) < t := lt_of_not_ge hb18
                                        have hx18 : (3200000000000000 : ℝ) ≤ t := by
                                          have hgap : (3200000000000000 : ℝ) ≤ 2 * (1600000000000000 : ℝ) := by norm_num
                                          linarith
                                        by_cases hb19 : t ≤ 2 * (3200000000000000 : ℝ)
                                        · exact row_bound htable ⟨3200000000000000, -74, 86⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (3200000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (3200000000000000 : ℝ); linarith [hb19])
                                        · have hc19 : 2 * (3200000000000000 : ℝ) < t := lt_of_not_ge hb19
                                          have hx19 : (6400000000000000 : ℝ) ≤ t := by
                                            have hgap : (6400000000000000 : ℝ) ≤ 2 * (3200000000000000 : ℝ) := by norm_num
                                            linarith
                                          by_cases hb20 : t ≤ 2 * (6400000000000000 : ℝ)
                                          · exact row_bound htable ⟨6400000000000000, -73, 66⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (6400000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (6400000000000000 : ℝ); linarith [hb20])
                                          · have hc20 : 2 * (6400000000000000 : ℝ) < t := lt_of_not_ge hb20
                                            have hx20 : (10000000000000000 : ℝ) ≤ t := by
                                              have hgap : (10000000000000000 : ℝ) ≤ 2 * (6400000000000000 : ℝ) := by norm_num
                                              linarith
                                            by_cases hb21 : t ≤ 2 * (10000000000000000 : ℝ)
                                            · exact row_bound htable ⟨10000000000000000, -88, 74⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (10000000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (10000000000000000 : ℝ); linarith [hb21])
                                            · have hc21 : 2 * (10000000000000000 : ℝ) < t := lt_of_not_ge hb21
                                              have hx21 : (20000000000000000 : ℝ) ≤ t := by
                                                have hgap : (20000000000000000 : ℝ) ≤ 2 * (10000000000000000 : ℝ) := by norm_num
                                                linarith
                                              by_cases hb22 : t ≤ 2 * (20000000000000000 : ℝ)
                                              · exact row_bound htable ⟨20000000000000000, -87, 70⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (20000000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (20000000000000000 : ℝ); linarith [hb22])
                                              · have hc22 : 2 * (20000000000000000 : ℝ) < t := lt_of_not_ge hb22
                                                have hx22 : (40000000000000000 : ℝ) ≤ t := by
                                                  have hgap : (40000000000000000 : ℝ) ≤ 2 * (20000000000000000 : ℝ) := by norm_num
                                                  linarith
                                                by_cases hb23 : t ≤ 2 * (40000000000000000 : ℝ)
                                                · exact row_bound htable ⟨40000000000000000, -65, 73⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (40000000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (40000000000000000 : ℝ); linarith [hb23])
                                                · have hc23 : 2 * (40000000000000000 : ℝ) < t := lt_of_not_ge hb23
                                                  have hx23 : (80000000000000000 : ℝ) ≤ t := by
                                                    have hgap : (80000000000000000 : ℝ) ≤ 2 * (40000000000000000 : ℝ) := by norm_num
                                                    linarith
                                                  by_cases hb24 : t ≤ 2 * (80000000000000000 : ℝ)
                                                  · exact row_bound htable ⟨80000000000000000, -82, 77⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (80000000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (80000000000000000 : ℝ); linarith [hb24])
                                                  · have hc24 : 2 * (80000000000000000 : ℝ) < t := lt_of_not_ge hb24
                                                    have hx24 : (160000000000000000 : ℝ) ≤ t := by
                                                      have hgap : (160000000000000000 : ℝ) ≤ 2 * (80000000000000000 : ℝ) := by norm_num
                                                      linarith
                                                    by_cases hb25 : t ≤ 2 * (160000000000000000 : ℝ)
                                                    · exact row_bound htable ⟨160000000000000000, -71, 92⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (160000000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (160000000000000000 : ℝ); linarith [hb25])
                                                    · have hc25 : 2 * (160000000000000000 : ℝ) < t := lt_of_not_ge hb25
                                                      have hx25 : (320000000000000000 : ℝ) ≤ t := by
                                                        have hgap : (320000000000000000 : ℝ) ≤ 2 * (160000000000000000 : ℝ) := by norm_num
                                                        linarith
                                                      by_cases hb26 : t ≤ 2 * (320000000000000000 : ℝ)
                                                      · exact row_bound htable ⟨320000000000000000, -78, 71⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (320000000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (320000000000000000 : ℝ); linarith [hb26])
                                                      · have hc26 : 2 * (320000000000000000 : ℝ) < t := lt_of_not_ge hb26
                                                        have hx26 : (640000000000000000 : ℝ) ≤ t := by
                                                          have hgap : (640000000000000000 : ℝ) ≤ 2 * (320000000000000000 : ℝ) := by norm_num
                                                          linarith
                                                        by_cases hb27 : t ≤ 2 * (640000000000000000 : ℝ)
                                                        · exact row_bound htable ⟨640000000000000000, -94, 82⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (640000000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (640000000000000000 : ℝ); linarith [hb27])
                                                        · have hc27 : 2 * (640000000000000000 : ℝ) < t := lt_of_not_ge hb27
                                                          have hx27 : (1280000000000000000 : ℝ) ≤ t := by
                                                            have hgap : (1280000000000000000 : ℝ) ≤ 2 * (640000000000000000 : ℝ) := by norm_num
                                                            linarith
                                                          by_cases hb28 : t ≤ 2 * (1280000000000000000 : ℝ)
                                                          · exact row_bound htable ⟨1280000000000000000, -94, 75⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (1280000000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (1280000000000000000 : ℝ); linarith [hb28])
                                                          · have hc28 : 2 * (1280000000000000000 : ℝ) < t := lt_of_not_ge hb28
                                                            have hx28 : (2560000000000000000 : ℝ) ≤ t := by
                                                              have hgap : (2560000000000000000 : ℝ) ≤ 2 * (1280000000000000000 : ℝ) := by norm_num
                                                              linarith
                                                            by_cases hb29 : t ≤ 2 * (2560000000000000000 : ℝ)
                                                            · exact row_bound htable ⟨2560000000000000000, -82, 86⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (2560000000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (2560000000000000000 : ℝ); linarith [hb29])
                                                            · have hc29 : 2 * (2560000000000000000 : ℝ) < t := lt_of_not_ge hb29
                                                              have hx29 : (5120000000000000000 : ℝ) ≤ t := by
                                                                have hgap : (5120000000000000000 : ℝ) ≤ 2 * (2560000000000000000 : ℝ) := by norm_num
                                                                linarith
                                                              exact row_bound htable ⟨5120000000000000000, -83, 94⟩ t (by decide) (by norm_num) (by norm_num) (by norm_num) (by show (5120000000000000000 : ℝ) ≤ t; linarith) (by show t ≤ 2 * (5120000000000000000 : ℝ); linarith [h19, (by norm_num : (10 : ℝ) ^ (19 : ℕ) ≤ 2 * (5120000000000000000 : ℝ))])

end GoldbachRousongNumerics
