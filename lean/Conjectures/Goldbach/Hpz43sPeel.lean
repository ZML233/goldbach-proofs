import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz43sPeel : (by
  classical
  exact
    ∀ (T : Finset ℤ) (a b : ℤ), a ≠ b →
      let d := fun x : ℤ => |4*x-a-b|
      ∀ x ∈ T, (∀ y ∈ T, d y ≤ d x) →
        (T.filter (fun y => y ≠ x ∧ (x+y = a ∨ x+y = b))).card ≤ 1) := by
  classical
  intro T a b hab
  dsimp only
  intro x hx hmax
  let F : Finset ℤ := T.filter (fun y => y ≠ x ∧ (x + y = a ∨ x + y = b))
  change F.card ≤ 1
  have abs_lemma : ∀ u v : ℤ, v ≠ 0 → |u| < |u + v| ∨ |u| < |u - v| := by
    intro u v hv
    by_contra h
    push_neg at h
    have h1 : (u + v)^2 ≤ u^2 := sq_le_sq.mpr h.1
    have h2 : (u - v)^2 ≤ u^2 := sq_le_sq.mpr h.2
    have hpos : 0 < v^2 := sq_pos_of_ne_zero hv
    nlinarith
  by_contra hgt
  have hgt' : 1 < F.card := by omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hgt'
  rcases Finset.mem_filter.1 hy with ⟨hyT, hyne, hysum⟩
  rcases Finset.mem_filter.1 hz with ⟨hzT, hzne, hzsum⟩
  have hyopt : y = a - x ∨ y = b - x := by
    rcases hysum with h | h
    · left; omega
    · right; omega
  have hzopt : z = a - x ∨ z = b - x := by
    rcases hzsum with h | h
    · left; omega
    · right; omega
  have hboth : a - x ∈ T ∧ b - x ∈ T := by
    rcases hyopt with hy1 | hy2
    · rcases hzopt with hz1 | hz2
      · exfalso; exact hyz (hy1.trans hz1.symm)
      · exact ⟨hy1 ▸ hyT, hz2 ▸ hzT⟩
    · rcases hzopt with hz1 | hz2
      · exact ⟨hz1 ▸ hzT, hy2 ▸ hyT⟩
      · exfalso; exact hyz (hy2.trans hz2.symm)
  let u : ℤ := 4 * x - a - b
  let v : ℤ := 2 * (a - b)
  have hv : v ≠ 0 := by
    dsimp only [v]
    omega
  have hleA : |4 * (a - x) - a - b| ≤ |u| := by
    simpa only [u] using hmax (a - x) hboth.1
  have hleB : |4 * (b - x) - a - b| ≤ |u| := by
    simpa only [u] using hmax (b - x) hboth.2
  have hdA : |u - v| = |4 * (a - x) - a - b| := by
    have h : u - v = -(4 * (a - x) - a - b) := by
      dsimp only [u, v]
      ring
    rw [h, abs_neg]
  have hdB : |u + v| = |4 * (b - x) - a - b| := by
    have h : u + v = -(4 * (b - x) - a - b) := by
      dsimp only [u, v]
      ring
    rw [h, abs_neg]
  have hleA' : |u - v| ≤ |u| := by rwa [hdA]
  have hleB' : |u + v| ≤ |u| := by rwa [hdB]
  rcases abs_lemma u v hv with hlt | hlt
  · linarith
  · linarith
