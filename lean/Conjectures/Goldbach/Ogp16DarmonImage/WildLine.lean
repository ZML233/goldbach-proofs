import Mathlib

/-! Coordinates on the projective line, with infinity represented by none. -/
noncomputable section
namespace Large.Wild
open Matrix
open scoped MatrixGroups Classical
variable {k E : Type} [Field k] [Field E]

def rep : Option k → Fin 2 → k
  | none => ![1,0]
  | some t => ![t,1]

def chart (v : Fin 2 → k) : Option k :=
  if v 1 = 0 then none else some (v 0 / v 1)

theorem rep_ne (t : Option k) : rep t ≠ 0 := by
  cases t with
  | none => exact fun h => one_ne_zero (congrFun h 0)
  | some t => exact fun h => one_ne_zero (congrFun h 1)

theorem chart_rep (t : Option k) : chart (rep t) = t := by
  cases t <;> simp [chart, rep]

theorem chart_smul {a : k} (ha : a ≠ 0) (v : Fin 2 → k) : chart (a • v) = chart v := by
  simp [chart, ha, mul_div_mul_left _ _ ha]

theorem rep_chart {v : Fin 2 → k} (hv : v ≠ 0) :
    ∃ a : k, a ≠ 0 ∧ v = a • rep (chart v) := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun e => hv (funext (Fin.forall_fin_two.mpr ⟨e, h⟩))
    exact ⟨v 0, h0, funext (by simp [chart, h, rep, Fin.forall_fin_two])⟩
  · exact ⟨v 1, h, funext (by simp [chart, h, rep, Fin.forall_fin_two]; field_simp)⟩

theorem chart_none (v : Fin 2 → k) : chart v = none ↔ v 1 = 0 := by
  unfold chart
  split <;> simp_all

theorem mat_ne (g : GL (Fin 2) k) {v : Fin 2 → k} (hv : v ≠ 0) : g.val *ᵥ v ≠ 0 :=
  fun e => hv (Matrix.eq_zero_of_mulVec_eq_zero g.det_ne_zero e)

def step (g : GL (Fin 2) k) (t : Option k) : Option k := chart (g.val *ᵥ rep t)

theorem step_chart (g : GL (Fin 2) k) {v : Fin 2 → k} (hv : v ≠ 0) :
    step g (chart v) = chart (g.val *ᵥ v) := by
  obtain ⟨a, ha, he⟩ := rep_chart hv
  conv_rhs => rw [he, mulVec_smul, chart_smul ha]
  rfl

theorem step_mul (g h : GL (Fin 2) k) (t : Option k) :
    step (g*h) t = step g (step h t) := by
  change chart ((g.val*h.val) *ᵥ rep t) = step g (chart (h.val *ᵥ rep t))
  rw [step_chart _ (mat_ne h (rep_ne _)), mulVec_mulVec]

theorem step_one (t : Option k) : step 1 t = t := by
  change chart ((1 : Matrix _ _ k) *ᵥ rep t) = t
  rw [one_mulVec, chart_rep]

def rho : GL (Fin 2) k →* Equiv.Perm (Option k) where
  toFun g := ⟨step g, step g⁻¹,
    fun t => by rw [← step_mul, inv_mul_cancel, step_one],
    fun t => by rw [← step_mul, mul_inv_cancel, step_one]⟩
  map_one' := Equiv.ext step_one
  map_mul' g h := Equiv.ext (step_mul g h)

theorem rho_chart (g : GL (Fin 2) k) {v : Fin 2 → k} (hv : v ≠ 0) :
    rho g (chart v) = chart (g.val *ᵥ v) := step_chart g hv

theorem rho_none_iff (g : GL (Fin 2) k) :
    rho g none = none ↔ g.val 1 0 = 0 := by
  change chart _ = none ↔ _
  rw [chart_none]
  simp [mulVec, dotProduct, Fin.sum_univ_two, rep]

theorem rho_none {g : GL (Fin 2) k} (h : g.val 1 0 ≠ 0) :
    rho g none = some (g.val 0 0 / g.val 1 0) := by
  change chart _ = _
  simp [mulVec, dotProduct, Fin.sum_univ_two, rep, chart, h]

theorem rho_some (g : GL (Fin 2) k) (t : k) :
    rho g (some t) = chart ![g.val 0 0*t + g.val 0 1, g.val 1 0*t + g.val 1 1] := by
  change chart (g.val *ᵥ rep (some t)) = _
  congr 1
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, rep]

theorem diag_ne {g : GL (Fin 2) k} (h : g.val 1 0 = 0) : g.val 0 0 ≠ 0 ∧ g.val 1 1 ≠ 0 := by
  have := g.det_ne_zero
  simpa [det_fin_two, h] using this

theorem rho_aff {g : GL (Fin 2) k} (h : g.val 1 0 = 0) (t : k) :
    rho g (some t) = some (g.val 0 0 / g.val 1 1 * t + g.val 0 1 / g.val 1 1) := by
  rw [rho_some]
  simp [chart, h, (diag_ne h).2, add_div, div_mul_eq_mul_div]

def shift (t : k) : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![1,t;0,1] (by simp [det_fin_two])

theorem rho_shift_none (t : k) : rho (shift t) none = none := (rho_none_iff _).mpr rfl
theorem rho_shift (t z : k) : rho (shift t) (some z) = some (z + t) := by
  rw [rho_aff (g := shift t) (by rfl)]
  change some (1 / 1 * z + t / 1) = _
  simp

def atInfinity (t : Option k) : GL (Fin 2) k :=
  match t with
  | none => 1
  | some u => GeneralLinearGroup.mkOfDetNeZero !![u,1;1,0] (by simp [det_fin_two])

theorem rho_atInfinity (t : Option k) : rho (atInfinity t) none = t := by
  cases t with
  | none => simp [atInfinity]
  | some u =>
    rw [rho_none (g := atInfinity (some u)) (show (1 : k) ≠ 0 from one_ne_zero)]
    exact congrArg some (div_one u)

variable (E) [Algebra k E]
def action : GL (Fin 2) k →* Equiv.Perm (Option E) :=
  rho.comp (GeneralLinearGroup.map (algebraMap k E))

theorem act_none_iff (g : GL (Fin 2) k) :
    action E g none = none ↔ g.val 1 0 = 0 := by
  change rho (GeneralLinearGroup.map (algebraMap k E) g) none = none ↔ _
  rw [rho_none_iff]
  exact map_eq_zero (algebraMap k E)

theorem act_aff {g : GL (Fin 2) k} (h : g.val 1 0 = 0) (t : E) :
    action E g (some t) = some (algebraMap k E (g.val 0 0 / g.val 1 1) * t +
      algebraMap k E (g.val 0 1 / g.val 1 1)) := by
  unfold action
  rw [MonoidHom.comp_apply, rho_aff]
  · simp
  · simp [h]

theorem act_shift (t : k) : action E (shift t) = rho (shift (algebraMap k E t)) := by
  apply Equiv.ext
  rintro (_ | z)
  · exact ((act_none_iff E _).mpr rfl).trans (rho_shift_none _).symm
  · rw [act_aff E (g := shift t) (by rfl), rho_shift]
    change some (algebraMap k E (1 / 1) * z + algebraMap k E (t / 1)) = _
    simp

theorem act_chart (g : GL (Fin 2) k) (z : Option k) :
    action E g (z.map (algebraMap k E)) = (rho g z).map (algebraMap k E) := by
  change chart ((GeneralLinearGroup.map (algebraMap k E) g).val *ᵥ rep _) =
    (chart (g.val *ᵥ rep z)).map _
  have hc (v : Fin 2 → k) :
      chart ((algebraMap k E) ∘ v) = (chart v).map (algebraMap k E) := by
    by_cases ht : v 1 = 0 <;> simp [chart, ht]
  rw [← hc]
  congr 1
  ext i
  cases z <;> fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, rep]

end Large.Wild
end
