import Conjectures.Goldbach.DswStepRoughFourthMoment.ShortSplit4

section
-- ShortBij4

open Polynomial

theorem Score4DSW.short_bijection : (by
  classical
  exact ∀ (K : Type) [Field K] (P : Polynomial K) (d j : ℕ),
    P.Monic → P.natDegree = d →
    let W := {f : Polynomial K | f = 0 ∨ f.natDegree < j}
    Set.BijOn (fun f : Polynomial K => ((Polynomial.X : Polynomial K) ^ d * f) / P) W W) := by
  intro K _ P d j hP hd W
  have key (A B : K[X]) (ha : A.Monic) (hb : B.Monic) (he : A.natDegree = B.natDegree) :
      Set.MapsTo (fun f => A * f / B) W W ∧
      ∀ f : K[X], B * (A * f / B) / A = f := by
    constructor
    · intro f hf
      rcases hf with rfl | hf
      · left
        simp
      right
      change (A * f / B).natDegree < j
      rw [← divByMonic_eq_div _ hb, natDegree_divByMonic _ hb]
      have := natDegree_mul_le (p := A) (q := f)
      omega
    · intro f
      rw [← divByMonic_eq_div _ hb, ← divByMonic_eq_div _ ha]
      refine (div_modByMonic_unique f (-(A * f %ₘ B)) ha ⟨?_, ?_⟩).1
      · exact neg_add_eq_iff_eq_add.mpr (modByMonic_add_div (A * f) B).symm
      · rw [degree_neg, degree_eq_natDegree ha.ne_zero, he, ← degree_eq_natDegree hb.ne_zero]
        exact degree_modByMonic_lt _ hb
  obtain ⟨a,b⟩ := key (X ^ d) P (monic_X_pow d) hP ((natDegree_X_pow d).trans hd.symm)
  obtain ⟨c,e⟩ := key P (X ^ d) hP (monic_X_pow d) (hd.trans (natDegree_X_pow d).symm)
  exact Set.InvOn.bijOn ⟨fun f _ => b f, fun f _ => e f⟩ a c

end
