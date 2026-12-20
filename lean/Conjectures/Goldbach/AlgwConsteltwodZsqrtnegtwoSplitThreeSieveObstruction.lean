import Mathlib

theorem Conjectures.Goldbach.AlgwConsteltwodZsqrtnegtwoSplitThreeSieveObstruction : (by
  classical
  exact
    ((⟨1, 1⟩ : Zsqrtd (-2)) * ⟨1, -1⟩ = ⟨3, 0⟩) ∧
    (∀ p : Zsqrtd (-2), Prime p → Prime (p + ⟨2, 0⟩) →
      (p.re ^ 2 + 2 * p.im ^ 2 = 3) ∨ ((p + ⟨2, 0⟩).re ^ 2 + 2 * (p + ⟨2, 0⟩).im ^ 2 = 3) ∨
      ((p.re - p.im) % 3 = 2 ∧ (p.re + p.im) % 3 = 2))) := by
  refine ⟨by decide, ?_⟩
  have nz (z : Zsqrtd (-2)) : z.norm = 0 ↔ z = 0 :=
    Zsqrtd.norm_eq_zero (fun n h => by have := mul_self_nonneg n; omega) z
  letI : NoZeroDivisors (Zsqrtd (-2)) := by
    constructor
    intro a b h
    have e := (nz (a * b)).mpr h
    rw [Zsqrtd.norm_mul, mul_eq_zero, nz, nz] at e
    exact e
  letI : IsDomain (Zsqrtd (-2)) := NoZeroDivisors.to_isDomain _
  have check (z : Zsqrtd (-2)) (hz : Prime z)
      (hm : z.re ^ 2 + 2 * z.im ^ 2 ≠ 3) :
      (z.re - z.im) % 3 ≠ 0 ∧ (z.re + z.im) % 3 ≠ 0 := by
    have ban (a b : Zsqrtd (-2)) (ha : a.norm = 3) (he : z = a * b) : False := by
      have hb : IsUnit b := (hz.irreducible.isUnit_or_isUnit he).resolve_left (by
        intro h
        have hu := (Zsqrtd.norm_eq_one_iff' (by decide : (-2 : ℤ) ≤ 0) a).mpr h
        omega)
      apply hm
      calc
        _ = z.norm := by rw [Zsqrtd.norm_def]; ring
        _ = 3 := by
          rw [he, Zsqrtd.norm_mul, ha,
            (Zsqrtd.norm_eq_one_iff' (by decide : (-2 : ℤ) ≤ 0) b).mpr hb, mul_one]
    constructor
    · intro h
      let t := (z.re - z.im) / 3
      apply ban ⟨1, 1⟩ ⟨z.im + t, -t⟩ (by decide)
      apply Zsqrtd.ext_iff.mpr
      change z.re = 1 * (z.im + t) + (-2) * 1 * (-t) ∧ z.im = 1 * (-t) + 1 * (z.im + t)
      dsimp [t]
      omega
    · intro h
      let t := (z.re + z.im) / 3
      apply ban ⟨1, -1⟩ ⟨t - z.im, t⟩ (by decide)
      apply Zsqrtd.ext_iff.mpr
      change z.re = 1 * (t - z.im) + (-2) * (-1) * t ∧ z.im = 1 * t + (-1) * (t - z.im)
      dsimp [t]
      omega
  intro p hp hq
  by_cases h : p.re ^ 2 + 2 * p.im ^ 2 = 3
  · exact Or.inl h
  right
  by_cases g : (p + (⟨2, 0⟩ : Zsqrtd (-2))).re ^ 2 + 2 * (p + (⟨2, 0⟩ : Zsqrtd (-2))).im ^ 2 = 3
  · exact Or.inl g
  right
  obtain ⟨ha, hb⟩ := check p hp h
  obtain ⟨hc, hd⟩ := check _ hq g
  change (p.re + 2 - (p.im + 0)) % 3 ≠ 0 at hc
  change (p.re + 2 + (p.im + 0)) % 3 ≠ 0 at hd
  omega
