import Mathlib.NumberTheory.Chebyshev

/- Adapted from rousong010, goldbach-proofs PR 8253, revision 02aeabcce67d. -/

namespace GoldbachRousongNumerics

structure BklnwRow where
  b : ℕ
  bNext : ℕ
  mant : ℕ
  k : ℕ
  deriving DecidableEq, Repr

def bklnwRows : List BklnwRow :=
  [⟨40, 45, 193378, 13⟩,
   ⟨45, 50, 109073, 13⟩,
   ⟨50, 100, 111990, 14⟩,
   ⟨100, 200, 245299, 17⟩,
   ⟨200, 300, 218154, 17⟩,
   ⟨300, 400, 209022, 17⟩,
   ⟨400, 500, 203981, 17⟩,
   ⟨500, 600, 199986, 17⟩,
   ⟨600, 700, 198894, 17⟩,
   ⟨700, 800, 197643, 17⟩,
   ⟨800, 900, 196710, 17⟩,
   ⟨900, 1000, 195987, 17⟩,
   ⟨1000, 1500, 194751, 17⟩,
   ⟨1500, 2000, 193677, 17⟩,
   ⟨2000, 2500, 192279, 17⟩,
   ⟨2500, 3000, 906304, 18⟩,
   ⟨3000, 3500, 459972, 19⟩,
   ⟨3500, 4000, 248641, 20⟩,
   ⟨4000, 4500, 142633, 21⟩,
   ⟨4500, 5000, 868295, 23⟩,
   ⟨5000, 5500, 563030, 24⟩,
   ⟨5500, 6000, 391348, 25⟩,
   ⟨6000, 6500, 294288, 26⟩,
   ⟨6500, 7000, 238493, 27⟩,
   ⟨7000, 7500, 207655, 28⟩,
   ⟨7500, 8000, 196150, 29⟩,
   ⟨8000, 8500, 197611, 30⟩,
   ⟨8500, 9000, 212970, 31⟩,
   ⟨9000, 9500, 244532, 32⟩,
   ⟨9500, 10000, 297001, 33⟩,
   ⟨10000, 10500, 378493, 34⟩,
   ⟨10500, 11000, 510153, 35⟩,
   ⟨11000, 11500, 714264, 36⟩,
   ⟨11500, 12000, 104329, 36⟩,
   ⟨12000, 12500, 159755, 37⟩,
   ⟨12500, 13000, 253362, 38⟩,
   ⟨13000, 13500, 413554, 39⟩,
   ⟨13500, 14000, 721538, 40⟩,
   ⟨14000, 15000, 122655, 40⟩,
   ⟨15000, 16000, 410696, 42⟩,
   ⟨16000, 17000, 151402, 43⟩,
   ⟨17000, 18000, 620397, 45⟩,
   ⟨18000, 19000, 282833, 46⟩,
   ⟨19000, 20000, 136785, 47⟩,
   ⟨20000, 21000, 716209, 49⟩,
   ⟨21000, 22000, 411842, 50⟩,
   ⟨22000, 23000, 243916, 51⟩,
   ⟨23000, 24000, 156474, 52⟩,
   ⟨24000, 25000, 107022, 53⟩,
   ⟨25000, 26000, 757240, 55⟩]

noncomputable def epsR (r : BklnwRow) : ℝ :=
  (r.mant : ℝ) / 10 ^ r.k

def epsLE (r s : BklnwRow) : Bool :=
  decide (r.mant * 10 ^ s.k ≤ s.mant * 10 ^ r.k)

def bklnwCheck : Bool :=
  bklnwRows.all (fun r => decide (0 < r.b) && decide (r.b < r.bNext) && decide (0 < r.mant))
    && (bklnwRows.zip (bklnwRows.drop 1)).all (fun p =>
         decide (p.1.bNext = p.2.b) && epsLE p.2 p.1)

theorem bklnwCheck_ok : bklnwCheck = true := by decide

def BklnwTable8Bounds : Prop :=
  ∀ r ∈ bklnwRows, ∀ x : ℝ,
    Real.exp (r.b : ℝ) ≤ x → x ≤ Real.exp (r.bNext : ℝ) → |Chebyshev.psi x - x| < epsR r * x

theorem row_abs (htable8 : BklnwTable8Bounds) (r : BklnwRow) (x : ℝ) (hmem : r ∈ bklnwRows)
    (hlo : Real.exp (r.b : ℝ) ≤ x) (hhi : x ≤ Real.exp (r.bNext : ℝ)) :
    |Chebyshev.psi x - x| < epsR r * x :=
  htable8 r hmem x hlo hhi

theorem band40_abs (htable8 : BklnwTable8Bounds) (x : ℝ) (hlo : Real.exp (40 : ℝ) ≤ x) (hhi : x ≤ Real.exp (45 : ℝ)) :
    |Chebyshev.psi x - x| < (193378 : ℝ) / 10 ^ (13 : ℕ) * x := by
  have h := row_abs htable8 ⟨40, 45, 193378, 13⟩ x (by decide) hlo hhi
  have heq : epsR ⟨40, 45, 193378, 13⟩ = (193378 : ℝ) / 10 ^ (13 : ℕ) := by norm_num [epsR]
  rwa [heq] at h

theorem band45_abs (htable8 : BklnwTable8Bounds) (x : ℝ) (hlo : Real.exp (45 : ℝ) ≤ x) (hhi : x ≤ Real.exp (50 : ℝ)) :
    |Chebyshev.psi x - x| < (109073 : ℝ) / 10 ^ (13 : ℕ) * x := by
  have h := row_abs htable8 ⟨45, 50, 109073, 13⟩ x (by decide) hlo hhi
  have heq : epsR ⟨45, 50, 109073, 13⟩ = (109073 : ℝ) / 10 ^ (13 : ℕ) := by norm_num [epsR]
  rwa [heq] at h

theorem band50_abs (htable8 : BklnwTable8Bounds) (x : ℝ) (hlo : Real.exp (50 : ℝ) ≤ x) (hhi : x ≤ Real.exp (100 : ℝ)) :
    |Chebyshev.psi x - x| < (111990 : ℝ) / 10 ^ (14 : ℕ) * x := by
  have h := row_abs htable8 ⟨50, 100, 111990, 14⟩ x (by decide) hlo hhi
  have heq : epsR ⟨50, 100, 111990, 14⟩ = (111990 : ℝ) / 10 ^ (14 : ℕ) := by norm_num [epsR]
  rwa [heq] at h

theorem band100_abs (htable8 : BklnwTable8Bounds) (x : ℝ) (hlo : Real.exp (100 : ℝ) ≤ x) (hhi : x ≤ Real.exp (2500 : ℝ)) :
    |Chebyshev.psi x - x| < (245299 : ℝ) / 10 ^ (17 : ℕ) * x := by
  have hx : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 100) hlo
  by_cases h0 : x ≤ Real.exp (200 : ℝ)
  · have h := row_abs htable8 ⟨100, 200, 245299, 17⟩ x (by decide) hlo h0
    have heq : epsR ⟨100, 200, 245299, 17⟩ = (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
    rw [heq] at h
    have he : (245299 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
    have hm := mul_le_mul_of_nonneg_right he hx.le
    linarith
  · have hnew : Real.exp (200 : ℝ) ≤ x := by linarith [not_le.mp h0]
    have hlo := hnew
    by_cases h1 : x ≤ Real.exp (300 : ℝ)
    · have h := row_abs htable8 ⟨200, 300, 218154, 17⟩ x (by decide) hlo h1
      have heq : epsR ⟨200, 300, 218154, 17⟩ = (218154 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
      rw [heq] at h
      have he : (218154 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
      have hm := mul_le_mul_of_nonneg_right he hx.le
      linarith
    · have hnew : Real.exp (300 : ℝ) ≤ x := by linarith [not_le.mp h1]
      have hlo := hnew
      by_cases h2 : x ≤ Real.exp (400 : ℝ)
      · have h := row_abs htable8 ⟨300, 400, 209022, 17⟩ x (by decide) hlo h2
        have heq : epsR ⟨300, 400, 209022, 17⟩ = (209022 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
        rw [heq] at h
        have he : (209022 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
        have hm := mul_le_mul_of_nonneg_right he hx.le
        linarith
      · have hnew : Real.exp (400 : ℝ) ≤ x := by linarith [not_le.mp h2]
        have hlo := hnew
        by_cases h3 : x ≤ Real.exp (500 : ℝ)
        · have h := row_abs htable8 ⟨400, 500, 203981, 17⟩ x (by decide) hlo h3
          have heq : epsR ⟨400, 500, 203981, 17⟩ = (203981 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
          rw [heq] at h
          have he : (203981 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
          have hm := mul_le_mul_of_nonneg_right he hx.le
          linarith
        · have hnew : Real.exp (500 : ℝ) ≤ x := by linarith [not_le.mp h3]
          have hlo := hnew
          by_cases h4 : x ≤ Real.exp (600 : ℝ)
          · have h := row_abs htable8 ⟨500, 600, 199986, 17⟩ x (by decide) hlo h4
            have heq : epsR ⟨500, 600, 199986, 17⟩ = (199986 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
            rw [heq] at h
            have he : (199986 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
            have hm := mul_le_mul_of_nonneg_right he hx.le
            linarith
          · have hnew : Real.exp (600 : ℝ) ≤ x := by linarith [not_le.mp h4]
            have hlo := hnew
            by_cases h5 : x ≤ Real.exp (700 : ℝ)
            · have h := row_abs htable8 ⟨600, 700, 198894, 17⟩ x (by decide) hlo h5
              have heq : epsR ⟨600, 700, 198894, 17⟩ = (198894 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
              rw [heq] at h
              have he : (198894 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
              have hm := mul_le_mul_of_nonneg_right he hx.le
              linarith
            · have hnew : Real.exp (700 : ℝ) ≤ x := by linarith [not_le.mp h5]
              have hlo := hnew
              by_cases h6 : x ≤ Real.exp (800 : ℝ)
              · have h := row_abs htable8 ⟨700, 800, 197643, 17⟩ x (by decide) hlo h6
                have heq : epsR ⟨700, 800, 197643, 17⟩ = (197643 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
                rw [heq] at h
                have he : (197643 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
                have hm := mul_le_mul_of_nonneg_right he hx.le
                linarith
              · have hnew : Real.exp (800 : ℝ) ≤ x := by linarith [not_le.mp h6]
                have hlo := hnew
                by_cases h7 : x ≤ Real.exp (900 : ℝ)
                · have h := row_abs htable8 ⟨800, 900, 196710, 17⟩ x (by decide) hlo h7
                  have heq : epsR ⟨800, 900, 196710, 17⟩ = (196710 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
                  rw [heq] at h
                  have he : (196710 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
                  have hm := mul_le_mul_of_nonneg_right he hx.le
                  linarith
                · have hnew : Real.exp (900 : ℝ) ≤ x := by linarith [not_le.mp h7]
                  have hlo := hnew
                  by_cases h8 : x ≤ Real.exp (1000 : ℝ)
                  · have h := row_abs htable8 ⟨900, 1000, 195987, 17⟩ x (by decide) hlo h8
                    have heq : epsR ⟨900, 1000, 195987, 17⟩ = (195987 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
                    rw [heq] at h
                    have he : (195987 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
                    have hm := mul_le_mul_of_nonneg_right he hx.le
                    linarith
                  · have hnew : Real.exp (1000 : ℝ) ≤ x := by linarith [not_le.mp h8]
                    have hlo := hnew
                    by_cases h9 : x ≤ Real.exp (1500 : ℝ)
                    · have h := row_abs htable8 ⟨1000, 1500, 194751, 17⟩ x (by decide) hlo h9
                      have heq : epsR ⟨1000, 1500, 194751, 17⟩ = (194751 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
                      rw [heq] at h
                      have he : (194751 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
                      have hm := mul_le_mul_of_nonneg_right he hx.le
                      linarith
                    · have hnew : Real.exp (1500 : ℝ) ≤ x := by linarith [not_le.mp h9]
                      have hlo := hnew
                      by_cases h10 : x ≤ Real.exp (2000 : ℝ)
                      · have h := row_abs htable8 ⟨1500, 2000, 193677, 17⟩ x (by decide) hlo h10
                        have heq : epsR ⟨1500, 2000, 193677, 17⟩ = (193677 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
                        rw [heq] at h
                        have he : (193677 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
                        have hm := mul_le_mul_of_nonneg_right he hx.le
                        linarith
                      · have hnew : Real.exp (2000 : ℝ) ≤ x := by linarith [not_le.mp h10]
                        have hlo := hnew
                        have h := row_abs htable8 ⟨2000, 2500, 192279, 17⟩ x (by decide) hlo hhi
                        have heq : epsR ⟨2000, 2500, 192279, 17⟩ = (192279 : ℝ) / 10 ^ (17 : ℕ) := by norm_num [epsR]
                        rw [heq] at h
                        have he : (192279 : ℝ) / 10 ^ (17 : ℕ) ≤ (245299 : ℝ) / 10 ^ (17 : ℕ) := by norm_num
                        have hm := mul_le_mul_of_nonneg_right he hx.le
                        linarith

theorem band2500_abs (htable8 : BklnwTable8Bounds) (x : ℝ) (hlo : Real.exp (2500 : ℝ) ≤ x) (hhi : x ≤ Real.exp (3000 : ℝ)) :
    |Chebyshev.psi x - x| < (906304 : ℝ) / 10 ^ (18 : ℕ) * x := by
  have h := row_abs htable8 ⟨2500, 3000, 906304, 18⟩ x (by decide) hlo hhi
  have heq : epsR ⟨2500, 3000, 906304, 18⟩ = (906304 : ℝ) / 10 ^ (18 : ℕ) := by norm_num [epsR]
  rwa [heq] at h

end GoldbachRousongNumerics
