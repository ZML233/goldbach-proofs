import Mathlib

-- The round indexed by i uses reflection in i with its fixed point paired to infinity.
namespace RingRounds
private theorem relabel {I A : Type} {n m : ℕ} (f : Fin m ≃ I) (e : Fin n ≃ A)
    (r : I → A → A) (hinv : ∀ i, Function.Involutive (r i) ∧ ∀ x, r i x ≠ x)
    (hone : ∀ x y, x ≠ y → ∃! i, r i x = y)
    (hconn : ∀ i j, i ≠ j → ∀ c : A → Bool, (∀ v, c (r i v) = c v) →
      (∀ v, c (r j v) = c v) → ∀ u v, c u = c v) :
    ∃ a : Fin m → Fin n → Fin n,
    (∀ i, Function.Involutive (a i) ∧ ∀ v, a i v ≠ v) ∧
    (∀ u v, u ≠ v → ∃! i, a i u = v) ∧
    (∀ i j, i ≠ j → ∀ c : Fin n → Bool, (∀ v, c (a i v) = c v) →
      (∀ v, c (a j v) = c v) → ∀ u v, c u = c v) := by
  refine ⟨fun i v => e.symm (r (f i) (e v)), ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro v
      simp [(hinv (f i)).1 (e v)]
    · exact fun v h => (hinv _).2 _ (e.symm_apply_eq.mp h)
  · intro u v huv
    obtain ⟨i, hi, hu⟩ := hone _ _ (e.injective.ne huv)
    refine ⟨f.symm i, e.symm_apply_eq.mpr (by simpa using hi), fun j hj => ?_⟩
    exact f.eq_symm_apply.mpr (hu _ (e.symm_apply_eq.mp hj))
  · intro i j hij c hi hj u v
    have hh := hconn _ _ (f.injective.ne hij) (c ∘ e.symm)
      (fun a => by simpa using hi (e.symm a)) (fun a => by simpa using hj (e.symm a)) (e u) (e v)
    simpa using hh

variable {p : ℕ} [Fact p.Prime]
private def r (i : ZMod p) : Option (ZMod p) → Option (ZMod p)
  | none => some i
  | some x => if x = i then none else some (2*i-x)

private theorem periodic (c : ZMod p → Bool) (d : ZMod p) (hd : d ≠ 0)
    (h : ∀ x, c (x+d) = c x) (x y : ZMod p) : c x = c y := by
  have aux (t : ℕ) : c (y+t*d) = c y := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih]
  have hh := aux ((x-y)/d).val
  rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd, add_sub_cancel] at hh

end RingRounds
open RingRounds

theorem Conjectures.PerfectFactorsSixtyFour.KotzigPrimeRotation : (∀ n : ℕ, 1 ≤ n → Nat.Prime (2 * n - 1) →
  ∃ m : Fin (2 * n - 1) → Fin (2 * n) → Fin (2 * n),
    (∀ i, Function.Involutive (m i) ∧ ∀ v, m i v ≠ v) ∧
    (∀ u v : Fin (2 * n), u ≠ v → ∃! i, m i u = v) ∧
    (∀ i j : Fin (2 * n - 1), i ≠ j →
      ∀ c : Fin (2 * n) → Bool,
        (∀ v, c (m i v) = c v) →
        (∀ v, c (m j v) = c v) →
        ∀ u v, c u = c v)) := by
  intro n hn hp
  let p := 2*n-1
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hp' : 2 ≤ p := hp.two_le
    have hlt : 2 < p := by dsimp [p] at *; omega
    change (2 : ZMod p) ≠ 0
    simpa using (show ((2:ℕ) : ZMod p) ≠ 0 from
      fun h => (Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h)).not_gt hlt)
  refine relabel (Fintype.equivOfCardEq (show Fintype.card (Fin (2*n-1)) =
    Fintype.card (ZMod p) by rw [Fintype.card_fin, ZMod.card]))
    (Fintype.equivOfCardEq (show Fintype.card (Fin (2*n)) =
      Fintype.card (Option (ZMod p)) by rw [Fintype.card_fin, Fintype.card_option, ZMod.card]; dsimp [p]; omega)) r ?_ ?_ ?_
  · intro i
    constructor
    · rintro (_|x)
      · simp [r]
      · by_cases h : x = i
        · simp [h,r]
        have hh : 2*i-x ≠ i := fun he => h (by linear_combination -he)
        simp [r,h,hh]
    · rintro (_|x)
      · simp [r]
      · by_cases h : x = i
        · simp [r,h]
        intro he
        simp [r,h] at he
        exact h (mul_left_cancel₀ h2 (by linear_combination -he))
  · rintro (_|x) (_|y) h
    · exact False.elim (h rfl)
    · exact ⟨y,rfl,fun _ a => Option.some.inj a⟩
    · refine ⟨x,by simp [r],fun i hi => ?_⟩
      by_contra hx
      simp [r, Ne.symm hx] at hi
    · have hn : x ≠ y := fun hh => h (congrArg some hh)
      let i := (y+x)/2
      have hi : 2*i = y+x := mul_div_cancel₀ _ h2
      have hx : x ≠ i := fun h => hn (by linear_combination hi + 2*h)
      refine ⟨i,by simp [r,hx,hi],fun j hj => ?_⟩
      have hne : x ≠ j := by intro hh; simp [r,hh] at hj
      simp [r,hne] at hj
      exact mul_left_cancel₀ h2 (by linear_combination hj - hi)
  · intro i j hij c hi hj
    have ref (a : ZMod p) (ha : ∀ v, c (r a v) = c v) (x : ZMod p) :
        c (some (2*a-x)) = c (some x) := by
      by_cases h : x = a
      · rw [h, two_mul, add_sub_cancel_right]
      · simpa [r,h] using ha (some x)
    have hh := periodic (fun x => c (some x)) (2*(i-j)) (mul_ne_zero h2 (sub_ne_zero.mpr hij))
      (fun x => by
        rw [show x+2*(i-j) = 2*i-(2*j-x) by ring, ref i hi, ref j hj])
    have hc : ∀ u, c u = c none := by
      rintro (_|x)
      · rfl
      · exact (hh x i).trans (hi none)
    exact fun u v => (hc u).trans (hc v).symm
