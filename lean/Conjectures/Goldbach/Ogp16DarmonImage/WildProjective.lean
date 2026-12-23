import Conjectures.Goldbach.Ogp16DarmonImage.WildField

noncomputable section
namespace Large.Wild
open Matrix MulAction
open scoped MatrixGroups Classical

variable {k E : Type} [Field k] [Field E]

def rational (F : Subfield k) : Option k → Prop
  | none => True
  | some z => z ∈ F

theorem rational_chart (F : Subfield k) (u v : k) (hv : v ≠ 0) :
    rational F (chart ![u,v]) ↔ u/v ∈ F := by
  simp [chart, hv, rational]

/-- A projectivity preserving the F-rational points has a representative over F. -/
theorem rescale (F : Subfield k) (g : GL (Fin 2) k)
    (forward : ∀ x, rational F x → rational F (rho g x))
    (back : rational F (rho g⁻¹ none)) :
    ∃ t : k, t ≠ 0 ∧ ∀ i j, t * g.val i j ∈ F := by
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  have val (x : k) (hx : x ∈ F) (hn : c*x+d ≠ 0) : (a*x+b)/(c*x+d) ∈ F := by
    have h := forward (some x) hx
    rw [rho_some] at h
    exact (rational_chart F _ _ hn).mp h
  have bd (hd : d ≠ 0) : b / d ∈ F := by
    simpa using val 0 F.zero_mem (by simpa using hd)
  by_cases hc : c = 0
  · have hd : d ≠ 0 := (diag_ne hc).2
    have hab : (a+b)/d ∈ F := by
      simpa [hc] using val 1 F.one_mem (by simpa [hc] using hd)
    have ha : a/d ∈ F := by
      rw [add_div] at hab
      simpa using F.sub_mem hab (bd hd)
    refine ⟨d⁻¹, inv_ne_zero hd, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact (div_eq_inv_mul a d) ▸ ha
    · exact (div_eq_inv_mul b d) ▸ bd hd
    · change d⁻¹*c ∈ F
      simp [hc]
    · change d⁻¹*d ∈ F
      simp [hd]
  · have ha : a / c ∈ F := by
      have ht := forward none trivial
      rw [rho_none hc] at ht
      exact ht
    have pole : rho g (some (-(d/c))) = none := by
      rw [rho_some, chart_none]
      change c * (-(d/c)) + d = 0
      field_simp
      ring
    have hdc : d/c ∈ F := by
      have he : rho g⁻¹ none = some (-(d/c)) := by
        rw [← pole, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [he] at back
      exact (F.neg_mem_iff).mp back
    have hb : b / c ∈ F := by
      by_cases hd : d = 0
      · have hab : (a+b)/c ∈ F := by
          simpa [hd] using val 1 F.one_mem (by simpa [hd] using hc)
        rw [add_div] at hab
        simpa using F.sub_mem hab ha
      · simpa only [div_mul_div_cancel₀ hd] using F.mul_mem (bd hd) hdc
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact (div_eq_inv_mul a c) ▸ ha
    · exact (div_eq_inv_mul b c) ▸ hb
    · change c⁻¹*c ∈ F
      simp [hc]
    · exact (div_eq_inv_mul d c) ▸ hdc

variable (E) [Algebra k E] (H : Subgroup (GL (Fin 2) k))

theorem pulled_field (F : Subfield E)
    (hf : chartSet (H.map (action E)) = (F : Set E)) (z : Option k) :
    rational (F.comap (algebraMap k E)) z ↔
      z.map (algebraMap k E) ∈ orbit (H.map (action E)) (none : Option E) := by
  cases z with
  | none => exact ⟨fun _ => mem_orbit_self _, fun _ => trivial⟩
  | some z =>
    change algebraMap k E z ∈ F ↔ algebraMap k E z ∈ chartSet (H.map (action E))
    rw [hf]
    rfl

theorem preserves (F : Subfield E)
    (hf : chartSet (H.map (action E)) = (F : Set E)) {g : GL (Fin 2) k} (hg : g ∈ H)
    (x : Option k) (hx : rational (F.comap (algebraMap k E)) x) :
    rational (F.comap (algebraMap k E)) (rho g x) := by
  rw [pulled_field E H F hf, ← act_chart]
  apply mem_orbit_trans _ ((pulled_field E H F hf x).mp hx)
  exact ⟨⟨action E g, ⟨g,hg,rfl⟩⟩,rfl⟩

theorem field_branch (F : Subfield E)
    (hf : chartSet (H.map (action E)) = (F : Set E))
    (hu : (F : Set E) = U (H.map (action E))) :
    (∀ t : k, action E (shift t) ∈ H.map (action E)) ∨
      ∃ L : Subfield k, L ≠ ⊤ ∧ ∀ g ∈ H, ∃ t : k, t ≠ 0 ∧ ∀ i j, t * g.val i j ∈ L := by
  let L := F.comap (algebraMap k E)
  by_cases hl : L = ⊤
  · left
    intro t
    have h : t ∈ L := by rw [hl]; trivial
    change algebraMap k E t ∈ (F : Set E) at h
    rw [hu] at h
    rw [act_shift]
    exact h
  · refine Or.inr ⟨L,hl,fun g hg => rescale L g (preserves E H F hf hg) ?_⟩
    exact preserves E H F hf (H.inv_mem hg) none trivial

end Large.Wild
end
