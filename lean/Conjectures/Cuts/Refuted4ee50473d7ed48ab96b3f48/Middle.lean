import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MiddleBounds

namespace Drift.Middle
open Finset GN06.Translate.Bounded Filter
open scoped Classical
noncomputable section

variable {t a y p q : ℕ} {P : Finset ℕ} {T : ℕ → Finset ℕ}

theorem local_factor (ht : 105 ≤ t) (hq : q ∈ primes t) (hc : (T p).card ≤ 7) :
    (1 - 7/(q:ℝ)) * ((range q).card : ℝ) ≤ ((sheet P T).factor range p q).card := by
  have h : (105:ℝ) ≤ q := by exact_mod_cast prime_large ht hq
  rw [card_range,sub_mul,one_mul,div_mul_cancel₀ _ (by linarith : (q:ℝ) ≠ 0)]
  have hr : (q:ℝ) ≤ (((sheet P T).factor range p q).card:ℝ) + 7 := by
    exact_mod_cast factor_loss (P:=P) (q:=q) hc
  linarith

theorem list_budget (ht : 105 ≤ t) (hP : P ⊆ Ioc a (a + 2^(t^2)))
    (hs : 2^(t^2) / t^6 ≤ P.card)
    (hy : ∀ p ∈ P, p + 20 ≤ y) (hc : ∀ p ∈ P, (T p).card ≤ 7)
    (hz : ∀ p ∈ P, ∀ z ∈ T p, ∃ u ∈ Icc 2 20,
      z = y + p - 11 + u ∨ z = y - p - 11 + u) :
    (sheet P T).Budget (primes t) range (aim t) (1 + (t^2 + t^2)) := by
  apply Sheet.Budget.of_factors (a := fun q => 1 - 7/(q:ℝ)) (c := impact t)
  · have h : 0 < t := by omega
    unfold aim
    positivity
  · intro q hq
    have h : (105:ℝ) ≤ q := by exact_mod_cast prime_large ht hq
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (q:ℝ))).mpr (by linarith))
  · exact fun p hp q hq => local_factor ht hq (hc p hp)
  · exact mean_enough ht hs
  · intro q hq v _
    exact (Nat.cast_le.mpr (affected hP hy hz q v)).trans (impact_enough ht hq)
  · exact variance_enough ht

theorem likely_exists {E : (ℕ → ℕ) → Prop}
    (h : Likely (primes t) range (fun _ => 0) E 1) : ∃ v, E v := by
  by_contra! hn
  have he : missed (primes t) range (fun _ => 0) E = cube (primes t) range := by
    ext θ
    rw [mem_missed]
    exact ⟨And.left,fun h => ⟨h,hn _⟩⟩
  have hp : 0 < (cube (primes t) range).card :=
    card_pos.mpr (pi_nonempty.mpr (fun q hq => ⟨0,mem_range.mpr (mem_primes.mp hq).1.pos⟩))
  unfold Likely at h
  rw [he] at h
  omega

theorem aim_floor (ht : 105 ≤ t) :
    ((2^(t^2) / t^40 : ℕ):ℝ) ≤ aim t := by
  have h : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  apply Nat.cast_div_le.trans
  rw [aim]
  push_cast
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_right₀ h (by decide)

theorem pass_kept (t : ℕ) (v : ℕ → ℕ) :
    (sheet P T).pass (primes t) v ⊆ kept t v P T := by
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  exact mem_kept.mpr ⟨hp, fun z hz q hq hl hu => h q (mem_primes.mpr ⟨hq,hl,hu⟩) z hz⟩

theorem supply (ht : 105 ≤ t) : Supply t := by
  intro S a P T hs hp hc hy ht' hz
  have hi : S.card ≤ 2^(t^2+t^2) := by
    apply hs.trans
    rw [pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega : 0<t)
      (by decide : 5 ≤ 10)).trans (ten_power ht))
  have hl := lists (D := fun _ : ℕ => ℕ) (L := fun y => sheet (P y) (T y))
    (aim := fun _ => aim t) (r := 1) hi (fun y h =>
      list_budget ht (hp y h) (hc y h) (hy y h) (ht' y h) (hz y h)) (fun _ => 0)
  obtain ⟨v,hv⟩ := likely_exists hl
  refine ⟨v, fun y h => ?_⟩
  exact (Nat.cast_le.mp ((aim_floor ht).trans (hv y h))).trans (card_le_card (pass_kept t v))

theorem eventually_supply : ∀ᶠ t : ℕ in atTop, Supply t :=
  (eventually_ge_atTop 105).mono fun _ h => supply h

end
end Drift.Middle
