import Mathlib

open MvPolynomial
theorem Conjectures.CenterManuscripts.GeometricDegreeSplit : (by
  classical
  exact let K := AlgebraicClosure ℚ; ∀ p : MvPolynomial (Fin 2) ℚ, 0 < p.totalDegree → (¬ Irreducible (MvPolynomial.map (algebraMap ℚ K) p) ↔ ∃ e : ℕ, 0 < e ∧ e < p.totalDegree ∧ ∃ g h : MvPolynomial (Fin 2) K, g.totalDegree = e ∧ h.totalDegree = p.totalDegree - e ∧ g * h = MvPolynomial.map (algebraMap ℚ K) p)) := by
  classical
  intro K p hp
  let q := MvPolynomial.map (algebraMap ℚ K) p
  have hq : q.totalDegree = p.totalDegree := by
    unfold q totalDegree
    rw [support_map_of_injective p (algebraMap ℚ K).injective]
  have ne : q ≠ 0 := by
    intro e
    rw [e,totalDegree_zero] at hq
    omega
  have deg (g : MvPolynomial (Fin 2) K) (hg : g ≠ 0) (h : ¬ IsUnit g) :
      0 < g.totalDegree := by
    by_contra! ht
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero ht)
    have hn : g.coeff 0 ≠ 0 := fun e => hg (by rw [hc,e,map_zero])
    exact h (hc.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)
  have unit (g : MvPolynomial (Fin 2) K) (hg : IsUnit g) : g.totalDegree = 0 :=
    (isUnit_iff_totalDegree_of_isReduced.mp hg).2
  constructor
  · intro h
    change ¬ Irreducible q at h
    have nu : ¬ IsUnit q := fun e => by have := unit q e; omega
    rw [irreducible_iff, and_iff_right nu] at h
    push Not at h
    obtain ⟨g,h,e,ug,uh⟩ := h
    have ng := left_ne_zero_of_mul (e ▸ ne : g*h ≠ 0)
    have nh := right_ne_zero_of_mul (e ▸ ne : g*h ≠ 0)
    have dg := deg g ng ug
    have dh := deg h nh uh
    rw [e,totalDegree_mul_of_isDomain ng nh] at hq
    exact ⟨g.totalDegree,dg,by omega,g,h,rfl,by omega,e.symm⟩
  · rintro ⟨e,ep,el,g,h,dg,dh,eq⟩ irr
    rcases irr.isUnit_or_isUnit eq.symm with ug|uh
    · have := unit g ug
      omega
    · have := unit h uh
      omega
