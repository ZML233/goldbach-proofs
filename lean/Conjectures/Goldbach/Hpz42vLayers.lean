import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Hpz42vLayers : (by
  classical
  exact
    ∀ (B d U V L : ℕ), 0 < B → 0 < d →
      let g := Nat.gcd (2*B) d
      let S := (Finset.range (U+1)).filter (fun s => ∃ q ≤ V, 2*B*s + d*q = L)
      S.card ≤ 1 + min (U / (d / g)) (V / (2*B / g))) := by
  classical
  intro B d U V L hB hd
  let a := 2 * B
  have ha : 0 < a := by dsimp [a]; omega
  let g := Nat.gcd a d
  let S := (Finset.range (U+1)).filter (fun s => ∃ q ≤ V, a*s + d*q = L)
  change S.card ≤ 1 + min (U / (d / g)) (V / (a / g))
  have hmem : ∀ s ∈ S, s ≤ U ∧ ∃ q ≤ V, a*s + d*q = L := by
    intro s hs
    simpa [S, Nat.lt_succ_iff] using hs
  let q := fun s : ℕ => if h : ∃ t ≤ V, a*s + d*t = L then Classical.choose h else 0
  have hq : ∀ s ∈ S, q s ≤ V ∧ a*s + d*q s = L := by
    intro s hs
    have h := (hmem s hs).2
    simpa only [q, dif_pos h] using Classical.choose_spec h
  have hmod (s t : ℕ) (hs : s ∈ S) (ht : t ∈ S) :
      s ≡ t [MOD d / g] := by
    have h1 := (hq s hs).2
    have h2 := (hq t ht).2
    have hh : a*s ≡ a*t [MOD d] := by
      change (a*s) % d = (a*t) % d
      have h1' := congrArg (fun n : ℕ => n % d) h1
      have h2' := congrArg (fun n : ℕ => n % d) h2
      simpa [Nat.add_mod] using h1'.trans h2'.symm
    simpa only [g, Nat.gcd_comm d a] using Nat.ModEq.cancel_left_div_gcd hd hh
  have hmodq (s t : ℕ) (hs : s ∈ S) (ht : t ∈ S) :
      q s ≡ q t [MOD a / g] := by
    have h1 := (hq s hs).2
    have h2 := (hq t ht).2
    have hh : d*q s ≡ d*q t [MOD a] := by
      change (d*q s) % a = (d*q t) % a
      have h1' := congrArg (fun n : ℕ => n % a) h1
      have h2' := congrArg (fun n : ℕ => n % a) h2
      simpa [Nat.add_mod] using h1'.trans h2'.symm
    exact Nat.ModEq.cancel_left_div_gcd ha hh
  have hfirst : S.card ≤ U / (d / g) + 1 := by
    rw [← Finset.card_range (U / (d / g) + 1)]
    apply Finset.card_le_card_of_injOn (fun s => s / (d / g))
    · intro s hs
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((hmem s hs).1)))
    · intro s hs t ht he
      exact Nat.ext_div_modEq he (hmod s t hs ht)
  have hsecond : S.card ≤ V / (a / g) + 1 := by
    rw [← Finset.card_range (V / (a / g) + 1)]
    apply Finset.card_le_card_of_injOn (fun s => q s / (a / g))
    · intro s hs
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((hq s hs).1)))
    · intro s hs t ht he
      have hqt := Nat.ext_div_modEq he (hmodq s t hs ht)
      have h1 := (hq s hs).2
      have h2 := (hq t ht).2
      rw [hqt] at h1
      have heq : a*s = a*t := by omega
      exact Nat.eq_of_mul_eq_mul_left ha heq
  omega
