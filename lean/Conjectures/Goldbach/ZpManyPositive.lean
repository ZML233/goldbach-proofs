import Conjectures.Goldbach.ZpManyPositive.Concentration
import Conjectures.Goldbach.ZpManyPositive.Compare
import Conjectures.Goldbach.ZpManyPositive.Second
import Conjectures.Goldbach.ZpManyPositive.Loss

/-!
The contribution of distinct primes in (X/2,X] gives a lower bound on
the main term. Its second moment is controlled by the verified central
Goldbach estimate. The loss is summed independently over prime triples.
-/
namespace ZpMass
open Finset Filter

lemma surplus : ∀ᶠ X : ℕ in atTop, (1/100:ℝ) * X ≤
    ∑ n ∈ block X, (raw X n / (2*(X:ℝ)) - loss n) := by
  filter_upwards [raw_bound, loss_bound, eventually_ge_atTop (8:ℕ)] with X hfirst hl hx
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hmass : (1/10:ℝ) * X ≤ (∑ n ∈ block X, raw X n) / (2*(X:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    change (1/5:ℝ) * (X:ℝ)^2 ≤ ∑ n ∈ block X, raw X n at hfirst
    linarith only [hfirst]
  rw [sum_sub_distrib, ← sum_div]
  linarith only [hmass, hl]

end ZpMass

open ZpMass Finset Filter in
theorem Conjectures.Goldbach.ZpManyPositive : (by
  classical
  exact
    let gap := fun (N : ℕ) (hN : NeZero N) =>
      letI : NeZero N := hN
      let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
      let ok := fun m : ℕ => m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b
      let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m:ℝ)
      let D := fun m : ℕ => if m.Prime then (1:ℝ) else 0
      let J := fun (k m : ℕ) => if ok m then (x m)^k else (0:ℝ)
      let W := fun (g : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ I, (g m : ℂ) * star (χ m)
      let C := fun k : ℕ => (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re / (N.totient : ℝ)
      let A := I.filter (fun m => ok m ∧ (N-m).Prime)
      let B := A.filter (fun m => m.Prime)
      let Q := A.filter (fun m => ¬ m.Prime)
      2*C 5 - C 4
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 8 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      c*(X:ℝ) ≤ (((Finset.Ioc X (2*X)).filter (fun N : ℕ => Even N ∧ ∃ hN : NeZero N,
        c*(N:ℝ) ≤ (Real.log (N:ℝ))^2 * gap N hN)).card : ℝ)) := by
  classical
  have hc' : ∀ {X n : ℕ}, 8 ≤ X → n ∈ Ioc X (2*X) →
      0 ≤ raw X n ∧ raw X n ≤ GoldbachFiniteSieve.centralMass n := by
    intro X n hx hn
    exact ⟨(compare_raw hx hn).1, (compare_raw hx hn).2.1⟩
  obtain ⟨d, hd, hsecond⟩ := raw_second hc'
  obtain ⟨X₀, hest⟩ := eventually_atTop.1 (surplus.and hsecond)
  let a : ℝ := 1/100
  have ha : 0 < a := by norm_num [a]
  let c := min (a/2) (a^2/(4*d))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, max 8 X₀, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hx,hX₀⟩ := max_le_iff.mp hX
  have ht : ((block X).card:ℝ) ≤ (X:ℝ) := by
    have hs : block X ⊆ Finset.Ioc X (2*X) := filter_subset _ _
    have hu := card_le_card hs
    rw [Nat.card_Ioc] at hu
    exact_mod_cast (show (block X).card ≤ X by omega)
  have hn : ∀ n ∈ block X, 8 ≤ n := by
    intro n hmem
    have hh := (mem_Ioc.mp (mem_filter.mp hmem).1).1
    omega
  obtain ⟨h1,h2⟩ := hest X hX₀
  have hz := density (block X) (fun n => raw X n / (2*(X:ℝ))) loss (X:ℝ) a d
    (by positivity) ht ha hd (fun n hmem => loss_nonneg (hn n hmem)) h1 h2
  refine le_trans hz ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hmem
  obtain ⟨hb, hlarge⟩ := mem_filter.mp hmem
  have h8 := hn n hb
  obtain ⟨hint, he⟩ := mem_filter.mp hb
  let _ : NeZero n := ⟨by omega⟩
  have hg : c ≤ mainTerm n - loss n :=
    le_trans hlarge (sub_le_sub (compare_raw hx hint).2.2 le_rfl)
  exact mem_filter.mpr ⟨hint, he, inferInstance, (threshold n h8 he c).mp hg⟩
