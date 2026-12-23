import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Core

section
namespace FruitG1Affine.Reduction

noncomputable def mesh (τ : ℝ) := min (τ/256) (1/1000)

noncomputable def edge (q : ℕ) : ℝ := if q = 625 then 2/5 else 3/7

lemma mesh_pos {τ : ℝ} (ht : 0 < τ) : 0 < mesh τ := by
  unfold mesh
  positivity

lemma edge_bounds (q : ℕ) : 2/5 ≤ edge q ∧ edge q ≤ 3/7 := by
  unfold edge
  split <;> norm_num

set_option maxHeartbeats 1200000 in
lemma center {q : ℕ} {τ ρ a b l e : ℝ} (ht : 0 < τ) (hρ : mesh τ ≤ ρ)
    (hab : a < b) (hsize : b-a ≤ mesh τ) (hsize' : e-l ≤ mesh τ)
    (hbl : b ≤ edge q + ρ) (hal : a ≤ l) (hl : 3/8-mesh τ ≤ l)
    (hmin : l ≤ 4*b-1) (hw : q = 625 → 1 ≤ 5*e-3*a) :
    17/50 ≤ a ∧ ∃ u v : ℝ, Region q u v ∧ u-τ/8 ≤ a ∧ b ≤ u+ρ ∧ v ≤ l+τ/8 := by
  have hm := mesh_pos ht
  have ht' : mesh τ ≤ τ/256 := min_le_left _ _
  have hm' : mesh τ ≤ 1/1000 := min_le_right _ _
  refine ⟨by linarith, ?_⟩
  by_cases hq : q = 625
  · have hw' := hw hq
    rw [show edge q = 2/5 by simp [edge, hq]] at hbl
    let u := min (2/5) (max a (6/17))
    have h1 : 6/17 ≤ u := le_min (by norm_num) (le_max_right _ _)
    have h2 : u ≤ 2/5 := min_le_left _ _
    have h3 : u ≤ a+2*mesh τ := by
      refine (min_le_right _ _).trans (max_le ?_ ?_) <;> linarith
    have h4 : b ≤ u+ρ := by
      rw [← sub_le_iff_le_add]
      exact le_min (by linarith) (le_max_of_le_left (by linarith))
    refine ⟨u,(1+3*u)/5, ?_, by linarith, by linarith, by linarith⟩
    unfold Region
    rw [ite_eq_left hq]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [show edge q = 3/7 by simp [edge, hq]] at hbl
    let u := min (3/7) (max a (11/32))
    have h1 : 11/32 ≤ u := le_min (by norm_num) (le_max_right _ _)
    have h2 : u ≤ 3/7 := min_le_left _ _
    have h3 : u ≤ a+2*mesh τ := by
      refine (min_le_right _ _).trans (max_le ?_ ?_) <;> linarith
    have h4 : b ≤ u+ρ := by
      rw [← sub_le_iff_le_add]
      exact le_min (by linarith) (le_max_of_le_left (by linarith))
    refine ⟨u, max u (3/8), ?_, by linarith, by linarith, max_le (by linarith) (by linarith)⟩
    unfold Region
    rw [ite_eq_right hq]
    exact ⟨by linarith, le_max_left _ _, max_le (by linarith) (by linarith),
      max_le (by linarith) (by linarith), le_max_right _ _⟩

lemma split_interval (P : ℝ → ℝ → Prop) {a b w : ℝ} (hab : a < b) (hw : 0 < w)
    (join : ∀ {x y z}, x < y → y < z → P x y → P y z → P x z)
    (small : ∀ {x y}, a ≤ x → x < y → y ≤ b → y-x ≤ w → P x y) : P a b := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((b-a)/w)
  have hk' := (div_lt_iff₀ hw).mp hk
  suffices ∀ j : ℕ, ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → y-x ≤ j*w → P x y from
    this k a b le_rfl hab le_rfl hk'.le
  intro j
  induction j with
  | zero =>
    intro x y _ hxy _ hlen
    simp only [Nat.cast_zero, zero_mul] at hlen
    linarith
  | succ j ih =>
    intro x y hx hxy hy hlen
    rw [Nat.cast_succ] at hlen
    by_cases h : y-x ≤ w
    · exact small hx hxy hy h
    · have hm : x+w < y := by linarith
      have ht : x < x+w := by linarith
      exact join ht hm (small hx ht (hm.le.trans hy) (by linarith))
        (ih (x+w) y (hx.trans ht.le) hm hy (by linarith))

variable (P : ℝ → ℝ → ℝ → ℝ → Prop)

structure Tiles (P : ℝ → ℝ → ℝ → ℝ → Prop) where
  symm : ∀ {a b l e : ℝ}, P a b l e → P l e a b
  join : ∀ {a x b l e : ℝ}, a < x → x < b → P a x l e → P x b l e → P a b l e

theorem Tiles.second {P : ℝ → ℝ → ℝ → ℝ → Prop} (t : Tiles P)
    {a b l x e : ℝ} (hl : l < x) (he : x < e)
    (hp : P a b l x) (hp' : P a b x e) : P a b l e :=
  t.symm (t.join hl he (t.symm hp) (t.symm hp'))

def LocalBoxes (P : ℝ → ℝ → ℝ → ℝ → Prop) (A B L E w : ℝ) : Prop :=
  ∀ {a b l e : ℝ}, A ≤ a → a < b → b ≤ B →
    L ≤ l → l < e → e ≤ E → a ≤ l → b ≤ e →
    b-a ≤ w → e-l ≤ w → P a b l e

lemma off_diag {P : ℝ → ℝ → ℝ → ℝ → Prop} (t : Tiles P)
    {A B L E w : ℝ} (ht : 0 < w) (localBox : LocalBoxes P A B L E w)
    {a b l e : ℝ} (ha : A ≤ a) (hab : a < b) (hb : b ≤ B)
    (hl : L ≤ l) (hle : l < e) (he : e ≤ E) (hbl : b ≤ l) :
    P a b l e := by
  refine split_interval (fun x y => P x y l e) hab ht
    (fun h₁ h₂ => t.join h₁ h₂) ?_
  intro x y hx hxy hy hsize
  refine split_interval (P x y) hle ht (fun h₁ h₂ => t.second h₁ h₂) ?_
  intro z w hz hzw hw hsize'
  have hyz := hy.trans (hbl.trans hz)
  exact localBox (ha.trans hx) hxy (hy.trans hb) (hl.trans hz) hzw (hw.trans he)
    (hxy.le.trans hyz) (hyz.trans hzw.le) hsize hsize'

lemma tiled_square {P : ℝ → ℝ → ℝ → ℝ → Prop} (t : Tiles P)
    {A B L E w : ℝ} (ht : 0 < w) (localBox : LocalBoxes P A B L E w)
    {a b : ℝ} (ha : A ≤ a) (hab : a < b) (hb : b ≤ B)
    (ha' : L ≤ a) (hb' : b ≤ E) : P a b a b := by
  refine split_interval (fun x y => a ≤ x → y ≤ b → P x y x y) hab ht ?_ ?_
    le_rfl le_rfl
  · intro x y z hxy hyz h₁ h₂ hx hz
    have h := off_diag t ht localBox (ha.trans hx) hxy (hyz.le.trans (hz.trans hb))
      (ha'.trans (hx.trans hxy.le)) hyz (hz.trans hb') le_rfl
    exact t.join hxy hyz (t.second hxy hyz (h₁ hx (hyz.le.trans hz)) h)
      (t.second hxy hyz (t.symm h) (h₂ (hx.trans hxy.le) hz))
  · intro x y hx hxy hy hsize _ _
    exact localBox (ha.trans hx) hxy (hy.trans hb) (ha'.trans hx) hxy
      (hy.trans hb') le_rfl le_rfl hsize hsize

theorem tiled_middle {P : ℝ → ℝ → ℝ → ℝ → Prop} (t : Tiles P)
    {τ ρ : ℝ} {q : ℕ} (ht : 0 < τ) (localBox : LocalBoxes P (1/3) (edge q+ρ) (3/8-mesh τ) (19/40) (mesh τ))
    (row : P (1/3) (3/8-mesh τ) (1/3) (19/40))
    (hρ : mesh τ ≤ ρ) (hcap : edge q+ρ ≤ 19/40)
    (top : edge q+ρ < 19/40 → P (edge q+ρ) (19/40) (edge q+ρ) (19/40)) :
    P (1/3) (19/40) (1/3) (19/40) := by
  have hm := mesh_pos ht
  have hm' : mesh τ ≤ 1/1000 := min_le_right _ _
  obtain ⟨hc,hc'⟩ := edge_bounds q
  have hL : 1/3 < 3/8-mesh τ := by linarith
  have hH : 3/8-mesh τ < edge q+ρ := by linarith
  have hT := lt_of_lt_of_le hH hcap
  have ll := off_diag t (mesh_pos ht) localBox (a:=1/3) le_rfl hL hH.le le_rfl hT le_rfl le_rfl
  refine t.join hL hT row (t.symm (t.join hL hT ll ?_))
  have hh := tiled_square t (mesh_pos ht) localBox hL.le hH le_rfl le_rfl hcap
  rcases hcap.eq_or_lt with hK | hK
  · rwa [hK] at hh
  · have hk := off_diag t (mesh_pos ht) localBox hL.le hH le_rfl hH.le hK le_rfl le_rfl
    exact t.join hH hK (t.second hH hK hh hk) (t.second hH hK (t.symm hk) (top hK))

end FruitG1Affine.Reduction
end
