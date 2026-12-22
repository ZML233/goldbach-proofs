import Conjectures.Goldbach.FerrLagBalancedClass.QuarticReduction
import Conjectures.Goldbach.FerrLagBalancedClass.ParityCheck

/- The two registers give the cyclic difference counts. This argument
   uses the digit lemmas of LiuCore and the Fourier inversion argument
   of Goldbach Proofs ROrbitHead. -/
namespace LagBalanced.Cert
open Finset GoldbachLiLiuPackedHead GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuFourier GoldbachLiLiuResidueLimits
open GBLin.AliasPack LagBalanced.Quartic
open scoped ComplexConjugate

theorem E_eq {q : ℕ} (hg : good q = true) : E q = period q := by
  have h4 : (4:ZMod q) = (2:ZMod q)^2 := by norm_num
  rw [E, h4, orderOf_pow' _ (by decide : (2 : ℕ) ≠ 0), ord_eq hg, period]

theorem period_positive {q : ℕ} (hg : good q = true) : 0 < period q :=
  (period_pos ((good_iff q).mp hg).2.1).trans_eq (E_eq hg)

theorem period_divides {q d : ℕ} (hg : good q = true) (hd : d ∣ q) :
    period d ∣ period q := by
  rw [← E_eq hg, ← E_eq (good_dvd hg hd).1]
  exact period_dvd hd

theorem values_length (q r : ℕ) : (values q r).length = period q := by simp [values]

def delta (q r : ℕ) := diffs q (values q r)
def xlist (q : ℕ) := words q (delta q 0) (delta q 1)
def ylist (q : ℕ) := words q (delta q 0) (words q (delta q 0) (delta q 0))

theorem delta_length (q r : ℕ) : (delta q r).length = period q ^ 2 := by
  rw [delta, diffs_length, values_length]

theorem packed {q : ℕ} (hq : 0 < q) (he : period q ≤ 80) :
    combine q = ((xlist q).count 0, (ylist q).count 0) := by
  have hb : 1 < base := by decide
  have h₂ : period q ^ 2 < base - 1 := (Nat.pow_le_pow_left he 2).trans_lt (by decide)
  have h₄ : period q ^ 4 < base - 1 := (Nat.pow_le_pow_left he 4).trans_lt (by decide)
  have h₆ : period q ^ 6 < base - 1 := (Nat.pow_le_pow_left he 6).trans_lt (by decide)
  have hv (r : ℕ) : bits q (values q r) = pack base (delta q r) := by
    exact (pack_cyclicProduct hb hq (values q r) ((values q r).map (negativeResidue q))
      (by rw [List.length_map, values_length, ← pow_two]; exact h₂)).symm
  let a := delta q 0
  let b := delta q 1
  let c := words q a a
  have ha : a.length = period q ^ 2 := delta_length _ _
  have hB : b.length = period q ^ 2 := delta_length _ _
  have hc : c.length = period q ^ 4 := by rw [show c = words q a a from rfl, words_length, ha, ← pow_add]
  have hx : times q (pack base a) (pack base b) = pack base (xlist q) :=
    (pack_cyclicProduct hb hq a b (by rw [ha,hB,← pow_add]; exact h₄)).symm
  have hs : times q (pack base a) (pack base a) = pack base c :=
    (pack_cyclicProduct hb hq a a (by rw [ha,← pow_add]; exact h₄)).symm
  have hy : times q (pack base a) (pack base c) = pack base (ylist q) :=
    (pack_cyclicProduct hb hq a c (by rw [ha,hc,← pow_add]; exact h₆)).symm
  have low (ys : List ℕ) (ht : ∀ i ∈ ys, i < q) (hl : ys.length < base - 1) :
      pack base ys % base = ys.count 0 := by
    simpa only [digit, pow_zero, Nat.div_one] using digit_pack hb hq ys ht (by omega)
  unfold combine
  dsimp only
  rw [hv, hv]
  change (times q (pack base a) (pack base b) % base,
    times q (pack base a) (times q (pack base a) (pack base a)) % base) = _
  rw [hx, hs, hy, low (xlist q) (word_lt hq a b)
    (by rw [xlist, words_length, delta_length, delta_length, ← pow_add]; exact h₄),
    low (ylist q) (word_lt hq a c)
    (by change (words q a c).length < _; rw [words_length, ha, hc, ← pow_add]; exact h₆)]

private theorem mode_sum {q j : ℕ} (hj : j < q) :
    (∑ a ∈ range q, headCharacter q a (j : ℤ)) = if j = 0 then (q : ℂ) else 0 := by
  let : NeZero q := ⟨by omega⟩
  have hph (a : ℕ) : headCharacter q a (j : ℤ) =
      ZMod.stdAddChar ((a : ZMod q) * (j : ZMod q)) := by
    rw [show (a : ZMod q) * (j : ZMod q) = (((a : ℤ) * j : ℤ) : ZMod q) by
      push_cast; rfl, ZMod.stdAddChar_coe]
    unfold headCharacter crossPhase
    push_cast
    congr 1
    ring
  have hz : (j : ZMod q) = 0 ↔ j = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hj, fun h => h ▸ dvd_zero _⟩
  simp_rw [hph]
  calc
    _ = ∑ a : ZMod q, ZMod.stdAddChar (a * (j : ZMod q)) := by
      apply sum_bij (s := range q) (t := univ) (fun a _ => (a : ZMod q))
      · simp
      · intro a ha b hb hab
        have h := congrArg ZMod.val hab
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha),
          Nat.mod_eq_of_lt (mem_range.mp hb)] using h
      · intro a _
        exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
      · intro a _
        rfl
    _ = _ := by
      rw [AddChar.sum_mulShift (j : ZMod q) (ZMod.isPrimitive_stdAddChar q), ZMod.card]
      simp [hz]

theorem spectrum_sum {q : ℕ} (hq : 0 < q) (xs : List ℕ) (hx : ∀ j ∈ xs, j < q) :
    (∑ a ∈ range q, orbitSpectrum q a xs) = (q : ℂ) * xs.count 0 := by
  simp_rw [← count_spectrum_eq _ xs hx]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range q, (xs.count j : ℂ) * (if j = 0 then (q : ℂ) else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [← mul_sum, mode_sum (mem_range.mp hj)]
    _ = _ := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hq)]
      · rw [ite_eq_left rfl, mul_comm]
      · intro j _ hj
        rw [ite_eq_right hj, mul_zero]


theorem values_spectrum {q : ℕ} (hg : good q = true) (a r : ℕ) :
    orbitSpectrum q a (values q r) = (period q : ℂ) * avg q (2^r*a) := by
  have hq := ((good_iff q).mp hg).2.1.pos
  have hp : (period q : ℂ) ≠ 0 := by exact_mod_cast (period_positive hg).ne'
  unfold orbitSpectrum values avg
  rw [E_eq hg, mul_div_cancel₀ _ hp, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  apply sum_congr rfl
  intro i _
  dsimp only [Function.comp_apply]
  rw [character_residue hq]
  unfold headCharacter
  congr 1
  push_cast
  ring

theorem delta_spectrum {q : ℕ} (hg : good q = true) (a r : ℕ) :
    orbitSpectrum q a (delta q r) =
      ((‖avg q (2^r*a)‖ ^ 2 * (period q : ℝ)^2 : ℝ) : ℂ) := by
  have hq := ((good_iff q).mp hg).2.1.pos
  have ht : ∀ i ∈ values q r, i < q := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
    exact Nat.mod_lt _ hq
  unfold delta GBLin.AliasPack.diffs
  rw [orbit_spectrum_convolve hq, orbit_spectrum_conj hq _ _ ht, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, values_spectrum hg, norm_mul, Complex.norm_natCast, mul_pow,
    mul_comm]

end LagBalanced.Cert
