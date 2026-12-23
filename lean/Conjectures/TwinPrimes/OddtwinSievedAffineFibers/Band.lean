import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Tiling
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Geometry

section
namespace FruitG1Affine.Reduction

structure Estimates (F : Type) [Field F] [Fintype F] (τ δ : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → Prop) : Prop where
  row : ∀ {r : ℝ}, 1/3 < r → r < 3/8 → P (1/3) r (1/3) (19/40)
  minimal : ∀ {a b l e : ℝ}, 1/3 ≤ a → a < b → b < 3/8 → 1/3 ≤ l →
    l < e → e ≤ 19/40 → 4*b-1 < l → P a b l e
  wedge : Fintype.card F = 625 → ∀ {a b l e : ℝ}, 1/3 ≤ a → a < b → a ≤ l →
    b ≤ e → l < e → e ≤ 19/40 → 5*e-3*a < 1 → P a b l e
  diagonal : ∀ {a b l e : ℝ}, 1/3 ≤ a → a < b → a ≤ l → b ≤ e → l < e → e ≤ 19/40 →
    (ringChar F:ℝ)*e - ((ringChar F:ℝ)-2)*a < 1 → P a b l e
  products : ∀ {a b l e : ℝ}, 17/50 ≤ a → a < b → b ≤ 19/40 → 37/100 ≤ l →
    l < e → e ≤ 19/40 → Ready F τ δ a b l e → P a b l e
  upper : ∀ {a b l e : ℝ}, 2/5 < a → a < b → a ≤ l → b ≤ e → l < e → e ≤ 19/40 →
    3*a+4*l > 3 → 2*a+9*l > 5 → P a b l e

def Corner (P : ℝ → ℝ → ℝ → ℝ → Prop) (q p : ℕ) (ρ : ℝ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ ∀ {a b l e : ℝ}, edge q+ρ ≤ a → a < b → a ≤ l → b ≤ e →
    l < e → e ≤ 19/40 → b-a ≤ w → e-l ≤ w →
    2*a+9*l ≤ 5 → (q = 625 → 1 ≤ 5*e-3*a) →
    1 ≤ (p:ℝ)*e - ((p:ℝ)-2)*a → 1/40 ≤ (p:ℝ)*(l-b) → P a b l e

noncomputable def maxWidth (q : ℕ) : ℝ := if q = 625 then 6/185 else 2/77

lemma maxWidth_bounds (q : ℕ) : 1/50 < maxWidth q ∧ maxWidth q < 1/25 := by
  unfold maxWidth
  split <;> norm_num

lemma edge_maxWidth (q : ℕ) : edge q+maxWidth q = if q = 625 then 16/37 else 5/11 := by
  unfold maxWidth edge
  split <;> norm_num

noncomputable def critical (q p : ℕ) : ℝ :=
  min (maxWidth q) (max 0 ((5*(p:ℝ)-9)/(11*(p:ℝ)-18)-edge q))

lemma critical_bounds (q p : ℕ) : 0 ≤ critical q p ∧ critical q p < 1/25 := by
  obtain ⟨hl,hu⟩ := maxWidth_bounds q
  exact ⟨le_min (by linarith) (le_max_left _ _), lt_of_le_of_lt (min_le_left _ _) hu⟩

lemma critical_three {q : ℕ} (hq : q ≠ 625) : critical q 3 = 0 := by
  norm_num [critical, maxWidth, edge, hq]

lemma critical_five {q : ℕ} (hq : q ≠ 625) : critical q 5 = 1/259 := by
  norm_num [critical, maxWidth, edge, hq]

lemma critical_625 : critical 625 5 = 6/185 := by
  norm_num [critical, maxWidth, edge]

lemma odd_char_lower (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F)) :
    3 ≤ ringChar F := by
  have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have h2 := hp.two_le
  by_contra! h
  have heq : ringChar F = 2 := by omega
  have hd := (FiniteField.even_card_iff_char_two (F := F)).mp heq
  have := Nat.odd_iff.mp ho
  omega

lemma corner_large {ρ : ℝ} {q p : ℕ} (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (hρ : maxWidth q < ρ) : Corner P q p ρ := by
  refine ⟨(ρ-maxWidth q)/2, by linarith, ?_⟩
  intro a b l e ha hab hal hbe hle he hsize hsize' h9 hw
  have hc := edge_maxWidth q
  by_cases hq : q = 625
  · rw [ite_eq_left hq] at hc
    linarith [hw hq]
  · rw [ite_eq_right hq] at hc
    linarith

lemma corner_empty {ρ : ℝ} {q p : ℕ} (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (hp : 3 ≤ p) (hρ : critical q p < ρ) : Corner P q p ρ := by
  rcases lt_or_ge (maxWidth q) ρ with h | h
  · exact corner_large P h
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hx : (5*(p:ℝ)-9)/(11*(p:ℝ)-18) < edge q+ρ := by
    have hx := (min_lt_iff.mp hρ).resolve_left (not_lt.mpr h)
    linarith [(max_lt_iff.mp hx).2]
  have hi := (div_lt_iff₀ (show (0:ℝ) < 11*(p:ℝ)-18 by linarith)).mp hx
  let w := ((edge q+ρ)*(11*(p:ℝ)-18)-(5*(p:ℝ)-9))/(18*p)
  have hw : 0 < w := div_pos (sub_pos.mpr hi) (by positivity)
  refine ⟨w, hw, ?_⟩
  intro a b l e ha hab hal hbe hle he hsize hsize' h9 _ hd _
  have hs := (le_div_iff₀ (show (0:ℝ) < 18*(p:ℝ) by positivity)).mp hsize'
  linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ 11*(p:ℝ)-18 by linarith),
    mul_le_mul_of_nonneg_left h9 hp0.le]

lemma corner_wide {τ : ℝ} (q p : ℕ) (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (hp : 3 ≤ p) (ht : critical q p < τ) :
    ∃ ρ : ℝ, mesh τ ≤ ρ ∧ ρ < τ ∧ ρ ≤ 1/25 ∧ Corner P q p ρ := by
  obtain ⟨hl, hh⟩ := critical_bounds q p
  let ρ := min ((τ+critical q p)/2) (1/25)
  have hρ : critical q p < ρ := lt_min (by linarith) hh
  have hρ' : ρ < τ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨ρ, ?_, hρ', min_le_right _ _, corner_empty P hp hρ⟩
  exact le_min (by linarith [show mesh τ ≤ τ/256 from min_le_left _ _])
    (by linarith [show mesh τ ≤ 1/1000 from min_le_right _ _])

variable {F : Type} [Field F] [Fintype F] {P : ℝ → ℝ → ℝ → ℝ → Prop} {τ δ ρ : ℝ}

lemma Estimates.lower (H : Estimates F τ δ P) (ho : Odd (Fintype.card F))
    (ht : 0 < τ) (hd : 0 < δ) (hmρ : mesh τ ≤ ρ) (hρ : ρ < τ) (hρ' : ρ ≤ 1/25) :
    LocalBoxes P (1/3) (edge (Fintype.card F)+ρ) (3/8-mesh τ) (19/40) (mesh τ) := by
  intro a b l e ha hab hb hl hle he hal hbe hsize hsize'
  have hw : mesh τ ≤ 1/1000 := min_le_right _ _
  have hl' : 37/100 ≤ l := by linarith
  by_cases hmin : 4*b-1 < l
  · exact H.minimal ha hab (by linarith) (by linarith) hle he hmin
  by_cases h5 : Fintype.card F = 625 ∧ 5*e-3*a < 1
  · exact H.wedge h5.1 ha hab hal hbe hle he h5.2
  obtain ⟨ha', u, v, hr, hau, hbu, hlv⟩ := center ht hmρ hab hsize hsize' hb hal hl
    (le_of_not_gt hmin) (fun hq => le_of_not_gt fun hw' => h5 ⟨hq, hw'⟩)
  exact H.products ha' hab (hbe.trans he) hl' hle he
    (ready_at F ho ht hd (by linarith : ρ ≤ 1/10) hρ (hbe.trans he) hl' he hr hau hbu hlv)

lemma Estimates.top (H : Estimates F τ δ P) (t : Tiles P)
    (ho : Odd (Fintype.card F)) (hp : 0 < ρ) (hcorner : Corner P (Fintype.card F) (ringChar F) ρ)
    (hcap : edge (Fintype.card F)+ρ < 19/40) :
    P (edge (Fintype.card F)+ρ) (19/40) (edge (Fintype.card F)+ρ) (19/40) := by
  obtain ⟨w, hw, hrect⟩ := hcorner
  have h3 : (3:ℝ) ≤ ringChar F := by exact_mod_cast odd_char_lower F ho
  have hpos : (0:ℝ) < ringChar F := by linarith
  have hw' : 0 < min w (1 / (80 * (ringChar F:ℝ))) := by positivity
  refine tiled_square t hw' (A:=edge (Fintype.card F)+ρ) (B:=19/40)
    (L:=edge (Fintype.card F)+ρ) (E:=19/40) ?_ le_rfl hcap le_rfl le_rfl le_rfl
  intro a b l e ha hab hb hl hle he hal hbe hsize hsize'
  have h : 2/5 < a := by linarith [(edge_bounds (Fintype.card F)).1]
  by_cases h9 : 5 < 2*a+9*l
  · exact H.upper h hab hal hbe hle he (by linarith) h9
  by_cases h5 : Fintype.card F = 625 ∧ 5*e-3*a < 1
  · exact H.wedge h5.1 (by linarith) hab hal hbe hle he h5.2
  by_cases hd : (ringChar F:ℝ)*e - ((ringChar F:ℝ)-2)*a < 1
  · exact H.diagonal (by linarith) hab hal hbe hle he hd
  obtain ⟨hw₁, hw₂⟩ := le_min_iff.mp hsize
  obtain ⟨hw₃, hw₄⟩ := le_min_iff.mp hsize'
  refine hrect ha hab hal hbe hle he hw₁ hw₃ (le_of_not_gt h9)
    (fun hq => le_of_not_gt fun hw₅ => h5 ⟨hq, hw₅⟩) (le_of_not_gt hd) ?_
  have hp' : (0:ℝ) < 80*(ringChar F:ℝ) := by positivity
  linarith [(le_div_iff₀ hp').mp hw₂, (le_div_iff₀ hp').mp hw₄]

theorem Estimates.band (H : Estimates F τ δ P) (t : Tiles P) (ho : Odd (Fintype.card F))
    (ht : 0 < τ) (hd : 0 < δ)
    (hc : ∃ ρ : ℝ, mesh τ ≤ ρ ∧ ρ < τ ∧ ρ ≤ 1/25 ∧ Corner P (Fintype.card F) (ringChar F) ρ) :
    P (1/3) (19/40) (1/3) (19/40) := by
  obtain ⟨ρ, hmρ, hρ, hρ', hcorner⟩ := hc
  have hw : mesh τ ≤ 1/1000 := min_le_right _ _
  have hw' := mesh_pos ht
  refine tiled_middle t ht (H.lower ho ht hd hmρ hρ hρ')
    (H.row (by linarith) (by linarith)) hmρ ?_ (H.top t ho (hw'.trans_le hmρ) hcorner)
  linarith [(edge_bounds (Fintype.card F)).2]

end FruitG1Affine.Reduction
end
