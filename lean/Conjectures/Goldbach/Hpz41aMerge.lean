import Mathlib

theorem Conjectures.Goldbach.Hpz41aMerge : (by
  classical
  exact
    ∀ (T : Finset ℕ) (w : ℕ → ℚ) (d q : ℕ), 0 < d → 0 < q → d ∣ q →
      let C := fun m a : ℕ => ∑ n ∈ T.filter (fun n => n % m = a), w n
      let F := fun a => (Finset.range q).filter (fun b => b % d = a)
      (∑ b ∈ Finset.range q, |C q b|) =
        (∑ a ∈ Finset.range d, |C d a|) + 2 * ∑ a ∈ Finset.range d,
          min (∑ b ∈ F a, max (C q b) 0) (∑ b ∈ F a, max (-C q b) 0)) := by
  classical
  intro T w d q hd hq dv C F
  have group (a : ℕ) : (∑ b ∈ F a, C q b) = C d a := by
    have h : ∀ n ∈ T.filter (fun n => n % d = a), n % q ∈ F a := by
      intro n hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),
        (Nat.mod_mod_of_dvd n dv).trans (Finset.mem_filter.mp hn).2⟩
    unfold C
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % q) h w]
    refine Finset.sum_congr rfl fun b hb => ?_
    apply congrArg (fun s : Finset ℕ => ∑ n ∈ s, w n)
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨u,v⟩ => ⟨⟨u, by rw [← Nat.mod_mod_of_dvd n dv, v, (Finset.mem_filter.mp hb).2]⟩,v⟩,
      fun ⟨⟨u,_⟩,v⟩ => ⟨u,v⟩⟩
  have h : ∀ b ∈ Finset.range q, b % d ∈ Finset.range d :=
    fun b _ => Finset.mem_range.mpr (Nat.mod_lt b hd)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => b % d) h (fun b => |C q b|),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let P := ∑ b ∈ F a, max (C q b) 0
  let M := ∑ b ∈ F a, max (-C q b) 0
  have ab : (∑ b ∈ F a, |C q b|) = P + M := by
    unfold P M
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [abs_eq_max_neg]
    grind
  have diff : C d a = P - M := by
    unfold P M
    rw [← group a, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by grind
  change (∑ b ∈ F a, |C q b|) = |C d a| + 2 * min P M
  rw [ab, diff, abs_eq_max_neg]
  grind
