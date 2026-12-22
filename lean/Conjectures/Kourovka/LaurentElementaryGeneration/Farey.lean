import Conjectures.Kourovka.LaurentElementaryGeneration.FareyBands

noncomputable section
namespace LaurentSteps
namespace Farey

def shifts (n : ℕ) : Set F := {x | ∃ b : ℤ, b.natAbs ≤ n ∧ x = t + b}

theorem shifts_mono : Monotone shifts := by
  intro m n h v hv
  obtain ⟨b,hb,e⟩ := hv
  exact ⟨b,hb.trans h,e⟩

theorem shifts_subset (n : ℕ) : shifts n ⊆ Interval (t-n) (n+n) := by
  rintro v ⟨b,hb,rfl⟩
  refine ⟨(n+b).toNat,by omega,?_⟩
  have hp := Int.toNat_of_nonneg (by omega : 0 ≤ (n:ℤ)+b)
  have e := congrArg (fun a : ℤ => (a:F)) hp
  simp only [Int.cast_natCast, Int.cast_add] at e
  rw [e]
  ring

theorem reach_shifts {A : R₂} (g : Gen (Band 1) A) : ∃ n, Gen (shifts n) A := by
  apply bounded_support shifts shifts_mono _ g
  rintro x ⟨a,b,ha,hb,h,rfl⟩
  by_cases he : a = 0
  · subst a
    obtain ⟨u,v,e⟩ := h
    rw [mul_zero,zero_add] at e
    have hu : IsUnit b := isUnit_iff_dvd_one.mpr ⟨v,by rw [mul_comm,e]⟩
    refine ⟨0,?_⟩
    rcases Int.isUnit_iff.mp hu with rfl|rfl
    · simpa [term] using (Rod.one (S:=shifts 0))
    · simpa [term] using (Rod.one (S:=shifts 0)).neg
  have h₁ : a = 1 := by omega
  subst a
  exact ⟨b.natAbs,Rod.mem ⟨b,le_rfl,by simp [term]⟩⟩

end Farey

theorem descent : Descent := by
  intro M n hd g
  have h := Farey.regular_poly M n hd
  obtain ⟨k,gk⟩ := Farey.band_bound g
  obtain ⟨r,gr⟩ := Farey.reach_shifts (Farey.lower_bands h k gk)
  exact Farey.integral_units h r (Farey.gen_mono (Farey.shifts_subset r) gr)

end LaurentSteps
