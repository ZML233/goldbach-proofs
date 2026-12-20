import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

private def moment (I : Finset ℚ) (w : ℚ → ℚ) (k : ℕ) : ℚ :=
  ∑ x ∈ I, w x * x^k

private def admissible (I : Finset ℚ) (f w : ℚ → ℚ) : Prop :=
  (∀ x ∈ I, 0 ≤ w x) ∧ ∀ k : ℕ, k ≤ 2 → moment I w k = moment I f k

private def ceiling (I : Finset ℚ) (f : ℚ → ℚ) (u v : ℚ) : ℚ :=
  moment I f 0 - ((u+v)*moment I f 1-moment I f 2)/(u*v)

private theorem bracketGrid {I : Finset ℚ} {a b z : ℚ} (ha : a ∈ I) (hb : b ∈ I)
    (hap : 0 < a) (hab : a < b) (hz₁ : a ≤ z) (hz₂ : z ≤ b) :
    ∃ u ∈ I, ∃ v ∈ I, 0 < u ∧ u < v ∧ (∀ x ∈ I, x ≤ u ∨ v ≤ x) ∧ u ≤ z ∧ z ≤ v := by
  classical
  let L := I.filter (fun x => 0 < x ∧ x ≤ z ∧ x < b)
  have hL : L.Nonempty := ⟨a, mem_filter.mpr ⟨ha,hap,hz₁,hab⟩⟩
  let u := L.max' hL
  have hu := mem_filter.mp (L.max'_mem hL)
  let F := I.filter (fun x => u < x)
  have hF : F.Nonempty := ⟨b, mem_filter.mpr ⟨hb,hu.2.2.2⟩⟩
  let v := F.min' hF
  have hv := mem_filter.mp (F.min'_mem hF)
  refine ⟨u, hu.1, v, hv.1, hu.2.1, hv.2, ?_, hu.2.2.1, ?_⟩
  · intro x hx
    rcases le_or_gt x u with hl | hr
    · exact Or.inl hl
    · exact Or.inr (F.min'_le x (mem_filter.mpr ⟨hx,hr⟩))
  · by_cases h : v < b
    · apply le_of_not_gt
      intro hlt
      have hm : v ∈ L := mem_filter.mpr ⟨hv.1, hu.2.1.trans hv.2, hlt.le, h⟩
      exact (not_le_of_gt hv.2) (L.le_max' v hm)
    · exact hz₂.trans (le_of_not_gt h)

private theorem momentBounds {I : Finset ℚ} {a b : ℚ} {f : ℚ → ℚ}
    (ha : 0 < a) (hx : ∀ x ∈ I, x = 0 ∨ (a ≤ x ∧ x ≤ b)) (hf : ∀ x ∈ I, 0 ≤ f x) :
    0 ≤ moment I f 1 ∧ a * moment I f 1 ≤ moment I f 2 ∧ moment I f 2 ≤ b * moment I f 1 := by
  have hnn (x : ℚ) (hi : x ∈ I) : 0 ≤ x := by
    rcases hx x hi with rfl | h
    · exact le_refl _
    · exact ha.le.trans h.1
  unfold moment
  simp only [pow_one]
  refine ⟨sum_nonneg (fun x hi => mul_nonneg (hf x hi) (hnn x hi)), ?_, ?_⟩
  · rw [mul_sum]
    refine sum_le_sum fun x hi => ?_
    rcases hx x hi with rfl | h
    · simp
    · calc
        a * (f x*x) ≤ x * (f x*x) := mul_le_mul_of_nonneg_right h.1 (mul_nonneg (hf x hi) (hnn x hi))
        _ = f x*x^2 := by ring
  · rw [mul_sum]
    refine sum_le_sum fun x hi => ?_
    rcases hx x hi with rfl | h
    · simp
    · calc
        f x*x^2 = x*(f x*x) := by ring
        _ ≤ b*(f x*x) := mul_le_mul_of_nonneg_right h.2 (mul_nonneg (hf x hi) (hnn x hi))

private theorem bracketMoment {I : Finset ℚ} {a b : ℚ} {f : ℚ → ℚ}
    (ha : a ∈ I) (hb : b ∈ I) (hap : 0 < a) (hab : a < b)
    (hx : ∀ x ∈ I, x = 0 ∨ (a ≤ x ∧ x ≤ b)) (hf : ∀ x ∈ I, 0 ≤ f x) :
    ∃ u ∈ I, ∃ v ∈ I, 0 < u ∧ u < v ∧ (∀ x ∈ I, x ≤ u ∨ v ≤ x) ∧
      u * moment I f 1 ≤ moment I f 2 ∧ moment I f 2 ≤ v * moment I f 1 := by
  obtain ⟨h₀,h₁,h₂⟩ := momentBounds hap hx hf
  by_cases hz : moment I f 1 = 0
  · have ht : moment I f 2 = 0 := by rw [hz, mul_zero] at h₁ h₂; exact le_antisymm h₂ h₁
    obtain ⟨u,hu,v,hv,hup,huv,hgap,_,_⟩ := bracketGrid ha hb hap hab (le_refl a) hab.le
    exact ⟨u,hu,v,hv,hup,huv,hgap,by simp [hz, ht],by simp [hz,ht]⟩
  · have hp : 0 < moment I f 1 := lt_of_le_of_ne h₀ (Ne.symm hz)
    obtain ⟨u,hu,v,hv,hup,huv,hgap,hl,hr⟩ :=
      bracketGrid ha hb hap hab ((le_div_iff₀ hp).mpr h₁) ((div_le_iff₀ hp).mpr h₂)
    exact ⟨u,hu,v,hv,hup,huv,hgap,(le_div_iff₀ hp).mp hl,(div_le_iff₀ hp).mp hr⟩

private def dual (u v x : ℚ) : ℚ := (x-u)*(x-v)/(u*v)

private theorem sumDual {u v : ℚ} (hu : 0 < u) (hv : 0 < v)
    (I : Finset ℚ) (w : ℚ → ℚ) :
    (∑ x ∈ I, w x * dual u v x) = ceiling I w u v := by
  have hp (x : ℚ) : w x * dual u v x =
      w x - ((u+v)*(w x*x) - w x*x^2)/(u*v) := by
    unfold dual
    have hu' := ne_of_gt hu
    have hv' := ne_of_gt hv
    field_simp
    ring
  simp_rw [hp]
  simp_rw [div_eq_mul_inv]
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum]
  simp only [ceiling, moment, pow_zero, mul_one, pow_one, div_eq_mul_inv]

private theorem upperCertificate {I : Finset ℚ} {u v : ℚ} {f w : ℚ → ℚ}
    (h0 : 0 ∈ I) (hu : 0 < u) (hv : 0 < v) (hgap : ∀ x ∈ I, x ≤ u ∨ v ≤ x)
    (huv : u < v) (hw : admissible I f w) :
    w 0 ≤ ceiling I f u v := by
  have hn : ∀ x ∈ I, 0 ≤ dual u v x := by
    intro x hx
    unfold dual
    apply div_nonneg _ (mul_nonneg hu.le hv.le)
    rcases hgap x hx with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans huv.le))
    · exact mul_nonneg (sub_nonneg.mpr (huv.le.trans h)) (sub_nonneg.mpr h)
  have hdual : dual u v 0 = 1 := by
    simp [dual, ne_of_gt (mul_pos hu hv)]
  calc
    w 0 = w 0 * dual u v 0 := by rw [hdual, mul_one]
    _ ≤ ∑ x ∈ I, w x * dual u v x :=
      single_le_sum (fun x hx => mul_nonneg (hw.1 x hx) (hn x hx)) h0
    _ = ceiling I w u v := sumDual hu hv I w
    _ = ceiling I f u v := by
      rw [ceiling, ceiling, hw.2 0 (by omega), hw.2 1 (by omega), hw.2 2 (by omega)]

private def triple (u v A B C x : ℚ) : ℚ :=
  (if x = 0 then A else 0) + (if x = u then B else 0) + (if x = v then C else 0)

private theorem momentTriple {I : Finset ℚ} {u v : ℚ} (h0 : 0 ∈ I) (hu : u ∈ I) (hv : v ∈ I)
    (A B C : ℚ) (k : ℕ) :
    moment I (triple u v A B C) k = A*(0:ℚ)^k + B*u^k + C*v^k := by
  unfold moment triple
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
  simp [h0, hu, hv]

private theorem attainCertificate {I : Finset ℚ} {u v : ℚ} {f : ℚ → ℚ}
    (h0 : 0 ∈ I) (hu : u ∈ I) (hv : v ∈ I)
    (hup : 0 < u) (huv : u < v) (hgap : ∀ x ∈ I, x ≤ u ∨ v ≤ x)
    (hl : u * moment I f 1 ≤ moment I f 2) (hr : moment I f 2 ≤ v * moment I f 1)
    (hf : ∀ x ∈ I, 0 ≤ f x) :
    ∃ w, admissible I f w ∧ w 0 = ceiling I f u v ∧
      (∀ x ∈ I, x ≠ 0 → x ≠ u → x ≠ v → w x = 0) := by
  let A := ceiling I f u v
  let B := (v*moment I f 1-moment I f 2)/(u*(v-u))
  let C := (moment I f 2-u*moment I f 1)/(v*(v-u))
  have hvp := hup.trans huv
  have ha : 0 ≤ A := (hf 0 h0).trans
    (upperCertificate h0 hup hvp hgap huv (show admissible I f f from ⟨hf, fun _ _ => rfl⟩))
  have hb : 0 ≤ B := div_nonneg (sub_nonneg.mpr hr) (mul_nonneg hup.le (sub_nonneg.mpr huv.le))
  have hc : 0 ≤ C := div_nonneg (sub_nonneg.mpr hl) (mul_nonneg hvp.le (sub_nonneg.mpr huv.le))
  let w := triple u v A B C
  have hu' := ne_of_gt hup
  have hv' := ne_of_gt hvp
  have huv' := ne_of_gt (sub_pos.mpr huv)
  have h0e : A + B + C = moment I f 0 := by
    dsimp only [A,B,C,ceiling]
    field_simp
    ring
  have h1e : B*u + C*v = moment I f 1 := by
    dsimp only [B,C]
    field_simp
    ring
  have h2e : B*u^2 + C*v^2 = moment I f 2 := by
    dsimp only [B,C]
    field_simp
    ring
  refine ⟨w, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x _
    unfold w triple
    split <;> split <;> split <;> linarith
  · intro k hk
    rw [show moment I w k = _ from momentTriple h0 hu hv A B C k]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · simpa using h0e
    · simpa using h1e
    · simpa using h2e
  · simp [w, triple, A, Ne.symm hu', Ne.symm hv']
  · intro x _ hx huX hvX
    simp [w, triple, hx, huX, hvX]


theorem Conjectures.Goldbach.Hpz59mCeiling : (by
  classical
  exact
    ∀ (I : Finset ℚ) (a b : ℚ) (f : ℚ → ℚ),
      0 ∈ I → a ∈ I → b ∈ I → 0 < a → a < b →
      (∀ x ∈ I, x = 0 ∨ (a ≤ x ∧ x ≤ b)) → (∀ x ∈ I, 0 ≤ f x) →
      let M := fun (w : ℚ → ℚ) (k : ℕ) => ∑ x ∈ I, w x * x^k
      let ok := fun w : ℚ → ℚ => (∀ x ∈ I, 0 ≤ w x) ∧ ∀ k : ℕ, k ≤ 2 → M w k = M f k
      let B := fun u v : ℚ => M f 0 - ((u+v)*M f 1 - M f 2)/(u*v)
      ∃ u ∈ I, ∃ v ∈ I, 0 < u ∧ u < v ∧ (∀ x ∈ I, x ≤ u ∨ v ≤ x) ∧
        u * M f 1 ≤ M f 2 ∧ M f 2 ≤ v * M f 1 ∧
        (∀ w, ok w → w 0 ≤ B u v) ∧
        ∃ w, ok w ∧ w 0 = B u v ∧ (∀ x ∈ I, x ≠ 0 → x ≠ u → x ≠ v → w x = 0)) := by
  intro I a b f h0 ha hb hap hab hx hf
  obtain ⟨u,hu,v,hv,hup,huv,hgap,hl,hr⟩ := bracketMoment ha hb hap hab hx hf
  refine ⟨u,hu,v,hv,hup,huv,hgap,hl,hr,?_,?_⟩
  · exact fun w hw => upperCertificate h0 hup (hup.trans huv) hgap huv hw
  · exact attainCertificate h0 hu hv hup huv hgap hl hr hf
