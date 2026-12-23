import Conjectures.TriangleLogSaving.By12.Layout

noncomputable section
namespace BY
open scoped Classical
open Finset

variable {r : ℕ}

private def geomQ (u : Lab r) : Bit :=
  ∑ t : Fin r, (u.2.1 t * u.1.1 t + u.2.2 t * u.1.2 t)

private def geomB (u z : Lab r) : Bit :=
  ∑ t : Fin r, (u.2.1 t * z.1.1 t + u.2.2 t * z.1.2 t +
    z.2.1 t * u.1.1 t + z.2.2 t * u.1.2 t)

private theorem geom_touch (u z : Lab r) :
    touch u z = geomQ u + geomQ z + geomB u z := by
  simp only [touch, arc, geomQ, geomB, mul_add, sum_add_distrib]
  abel

private theorem geom_add (u z d : Lab r) :
    geomB u (z + d) = geomB u z + geomB u d := by
  simp only [geomB, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    mul_add, add_mul, sum_add_distrib]
  abel

private theorem geom_cancel (u v z : Lab r) :
    touch u z + touch v z = geomQ u + geomQ v + geomB u z + geomB v z := by
  have hz : ∀ x : Bit, x + x = 0 := by decide
  rw [geom_touch, geom_touch]
  calc
    _ = geomQ u + geomQ v + geomB u z + geomB v z + (geomQ z + geomQ z) := by abel
    _ = _ := by rw [hz, add_zero]

private theorem geom_sep {u v : Lab r} (h : u ≠ v) :
    ∃ d : Lab r, geomB u d + geomB v d ≠ 0 := by
  by_contra! hh
  have hz : ∀ x : Bit, x + x = 0 := by decide
  have he (d : Lab r) : geomB u d = geomB v d :=
    (add_right_cancel ((hh d).trans (hz _).symm))
  apply h
  refine Prod.ext (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
    (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
  · simpa [geomB, Pi.single_apply] using he ((0,0), (Pi.single t 1,0))
  · simpa [geomB, Pi.single_apply] using he ((0,0), (0,Pi.single t 1))
  · simpa [geomB, Pi.single_apply] using he ((Pi.single t 1,0), (0,0))
  · simpa [geomB, Pi.single_apply] using he ((0,Pi.single t 1), (0,0))

private theorem geom_orth (u v : Lab r) :
    (∑ z : Lab r, ch (touch u z) * ch (touch v z)) =
      if u = v then (sizeD r : ℝ)^2 else 0 := by
  simp only [← ch_add]
  by_cases huv : u = v
  · subst v
    have hz : ∀ x : Bit, x + x = 0 := by decide
    have hc : Fintype.card (Lab r) = (sizeD r)^2 := by
      simp only [Lab, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Bit,
        ZMod.card, sizeD, show (4:ℕ) = 2*2 by decide, mul_pow, sq]
    simp [hz, ch, hc]
  · rw [ite_eq_right huv]
    -- Translating the column index flips the sign of the product.
    obtain ⟨d, hd⟩ := geom_sep huv
    let f (z : Lab r) := ch (touch u z + touch v z)
    have ha (z : Lab r) : f (z+d) = -f z := by
      have ht : touch u (z+d) + touch v (z+d) =
          (touch u z + touch v z) + (geomB u d + geomB v d) := by
        rw [geom_cancel, geom_cancel, geom_add, geom_add]
        abel
      unfold f
      rw [ht, ch_add, show ch (geomB u d + geomB v d) = -1 from ite_eq_right hd, mul_neg_one]
    have he : ∑ z, -f z = ∑ z, f z := by
      simpa only [Equiv.coe_addRight, ha] using Equiv.sum_comp (Equiv.addRight d) f
    rw [sum_neg_distrib] at he
    change ∑ z, f z = 0
    linarith

private def geomRow (H : Finset (Lab r)) (z : Lab r) : ℝ :=
  ∑ u ∈ H, ch (touch u z)

private theorem geom_energy (H : Finset (Lab r)) :
    ∑ z : Lab r, (geomRow H z)^2 = (H.card:ℝ) * (sizeD r:ℝ)^2 := by
  calc
    _ = ∑ u ∈ H, (sizeD r:ℝ)^2 := by
      simp only [geomRow, pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u hu => ?_
      rw [sum_comm]
      simp only [geom_orth, sum_ite_eq', ite_eq_left hu, pow_two]
    _ = _ := by simp

private theorem geom_count (H : Finset (Lab r)) (z : Lab r) :
    geomRow H z = (H.card:ℝ) - 2 * (H.filter (fun w => touch w z ≠ 0)).card := by
  calc
    _ = ∑ w ∈ H, ((1:ℝ) - 2 * (if touch w z ≠ 0 then 1 else 0)) := by
      refine sum_congr rfl fun w _ => ?_
      by_cases h : touch w z = 0 <;> norm_num [ch, h]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp

theorem geom_bound {H : Finset (Lab r)} (hf : freeSet H) :
    H.card ≤ sizeD r ∧ (H.card = sizeD r → ∀ u : Lab r, u ∉ H →
      2 * (H.filter (fun w => touch w u ≠ 0)).card = sizeD r) := by
  have hin : ∑ z ∈ H, (geomRow H z)^2 = (H.card:ℝ) * (H.card:ℝ)^2 := by
    calc
      _ = ∑ _z ∈ H, (H.card:ℝ)^2 := by
        refine sum_congr rfl fun z hz => ?_
        have he : geomRow H z = H.card := by
          calc
            _ = ∑ _w ∈ H, (1:ℝ) := by
              refine sum_congr rfl fun w hw => ?_
              exact ite_eq_left (hf w hw z hz)
            _ = _ := by simp
        rw [he]
      _ = _ := by simp
  -- At equality all the squares outside H must vanish.
  have he := sum_sdiff (f := fun z => (geomRow H z)^2) (subset_univ H)
  rw [hin, geom_energy] at he
  constructor
  · by_cases h0 : H.card = 0
    · rw [h0]; exact Nat.zero_le _
    have hp : 0 < (H.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hi : (H.card:ℝ) * (H.card:ℝ)^2 ≤ (H.card:ℝ) * (sizeD r:ℝ)^2 := by
      rw [← he]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
    exact_mod_cast (sq_le_sq₀ hp.le (Nat.cast_nonneg _)).mp
      ((mul_le_mul_iff_right₀ hp).mp hi)
  · intro h u hu
    rw [h] at he
    have hs : ∑ z ∈ univ \ H, (geomRow H z)^2 = 0 := by linarith
    have hr := sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs u
        (mem_sdiff.mpr ⟨mem_univ _, hu⟩))
    rw [geom_count, h] at hr
    exact_mod_cast (sub_eq_zero.mp hr).symm

end BY
end
