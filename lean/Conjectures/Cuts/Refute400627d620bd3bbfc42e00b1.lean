import Mathlib

/-!
# Refutation of `Conjectures.TriangleLogSaving.Jx08`

For `n ≥ 17` no family of `n + 4` cuts of `range n` is robust and satisfies a
linear stability bound after one erasure.

* A positive stability constant forces every ordered triple `(x; y, z)` to be
  separated by at least two cuts, and every point of every four-point set to be
  isolated by some cut. Otherwise a direction that only moves vanishing readings
  changes the readings to second order.
* Robustness with `n + 4` cuts forbids four cuts that split a five-point set as
  `{a, fᵢ} | rest`. A strictly positive vector balanced on the four cuts plus a
  common kernel vector of the remaining `n - 1` cuts gives a collision.
* Induction on the size of the set then makes every point a singleton cut.
  The four remaining cuts must separate all points, so `n ≤ 16`.
-/

open scoped Classical
open Finset

namespace Jx08Refute

/-- Signed reading of a cut before squaring. -/
noncomputable def lin (D U : Finset ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ x ∈ D, if x ∈ U then -z x else z x

/-- Point mass. -/
noncomputable def δ (y : ℕ) : ℕ → ℝ := fun i => if i = y then 1 else 0

/-- Sign of a point in a cut. -/
noncomputable def sgn (U : Finset ℕ) (y : ℕ) : ℝ := if y ∈ U then -1 else 1

/-- `U` isolates `a` inside `W`. -/
def isol (W U : Finset ℕ) (a : ℕ) : Prop := ∀ y ∈ W, y ≠ a → (y ∈ U ↔ a ∉ U)

def goodP (D : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

def normP (D : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  goodP D w ∧ (∑ x ∈ D, w x) = 1 ∧ 3 ≤ (D.filter fun x => 1/6 ≤ w x).card

lemma lin_add (D U : Finset ℕ) (p q : ℕ → ℝ) :
    lin D U (fun i => p i + q i) = lin D U p + lin D U q := by
  unfold lin
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma lin_smul (D U : Finset ℕ) (α : ℝ) (p : ℕ → ℝ) :
    lin D U (fun i => α * p i) = α * lin D U p := by
  unfold lin
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma lin_sub (D U : Finset ℕ) (p q : ℕ → ℝ) :
    lin D U (fun i => p i - q i) = lin D U p - lin D U q := by
  unfold lin
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma lin_abs_le (D U : Finset ℕ) (z : ℕ → ℝ) : |lin D U z| ≤ ∑ x ∈ D, |z x| := by
  unfold lin
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  split_ifs <;> simp

lemma lin_δ {D : Finset ℕ} (U : Finset ℕ) {y : ℕ} (hy : y ∈ D) : lin D U (δ y) = sgn U y := by
  unfold lin δ sgn
  rw [sum_eq_single y]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd hy h

lemma lin_empty (D : Finset ℕ) (z : ℕ → ℝ) : lin D ∅ z = ∑ x ∈ D, z x := by
  simp [lin]

lemma sum_δ {D : Finset ℕ} {y : ℕ} (hy : y ∈ D) : ∑ i ∈ D, δ y i = 1 := by
  simp [δ, hy]

lemma iff_of_not_iff_not {P Q : Prop} (h : ¬(P ↔ ¬Q)) : P ↔ Q := by tauto

lemma bisect {P Q R S : Prop} (e1 : P ↔ ¬Q) (e2 : Q ↔ R)
    (hno : ¬((Q ↔ ¬P) ∧ (R ↔ ¬P) ∧ (S ↔ ¬P))) : (Q ↔ R) ∧ (P ↔ S) ∧ (P ↔ ¬Q) := by
  tauto

lemma triVan {X Y Z : Prop} [Decidable X] [Decidable Y] [Decidable Z]
    (hn : ¬((X ↔ ¬Y) ∧ (Y ↔ Z)))
    (hp : 1/2 * (if Y then (-1:ℝ) else 1) +
      (1/4 * (if X then (-1:ℝ) else 1) + 1/4 * (if Z then (-1:ℝ) else 1)) ≠ 0) :
    (if Y then (-1:ℝ) else 1) - (if X then (-1:ℝ) else 1) = 0 := by
  by_cases hX : X <;> by_cases hY : Y <;> by_cases hZ : Z <;> simp [hX, hY, hZ] at hn hp ⊢ <;>
    norm_num at hp

lemma fourVan {A B C E : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable E]
    (h : ((B ↔ C) ∧ (A ↔ E) ∧ (A ↔ ¬B)) ∨ ((B ↔ E) ∧ (A ↔ C) ∧ (A ↔ ¬B)) ∨
      ((C ↔ E) ∧ (A ↔ B) ∧ (A ↔ ¬C))) :
    1/4 * (if A then (-1:ℝ) else 1) + (1/4 * (if B then (-1:ℝ) else 1) +
      (1/4 * (if C then (-1:ℝ) else 1) + 1/4 * (if E then (-1:ℝ) else 1))) = 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hE : E <;>
    simp [hA, hB, hC, hE] at h ⊢

/-- A family with fewer readings than points has a nonzero common kernel vector. -/
lemma kernel (D : Finset ℕ) (F : Finset (Finset ℕ)) (h : F.card < D.card) :
    ∃ z : ℕ → ℝ, (∃ i ∈ D, z i ≠ 0) ∧ ∀ U ∈ F, lin D U z = 0 := by
  let v : D → (F → ℝ) := fun i U => if (i : ℕ) ∈ (U : Finset ℕ) then -1 else 1
  have hnl : ¬ LinearIndependent ℝ v := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnl
  refine ⟨fun x => if hx : x ∈ D then g ⟨x, hx⟩ else 0, ⟨i, i.2, by simpa using hi⟩, ?_⟩
  intro U hU
  have h1 := congrFun hg ⟨U, hU⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at h1
  unfold lin
  refine Eq.trans ?_ h1
  rw [← sum_attach D, attach_eq_univ]
  refine sum_congr rfl fun x _ => ?_
  simp only [dite_eq_left x.2, Subtype.coe_eta]
  split_ifs <;> ring

/-- A direction that only moves vanishing readings defeats every positive
linear stability constant. -/
lemma noStable {D : Finset ℕ} {J : Finset (Finset ℕ)} {p z : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hp0 : ∀ i ∈ D, 0 ≤ p i) (hp1 : ∑ i ∈ D, p i = 1)
    (hp3 : 3 ≤ (D.filter fun i => 1/4 ≤ p i).card)
    (hz0 : ∑ i ∈ D, z i = 0) (hz : ∃ i ∈ D, z i ≠ 0)
    (hk : ∀ U ∈ J, lin D U p ≠ 0 → lin D U z = 0) :
    ∃ w v : ℕ → ℝ, normP D w ∧ normP D v ∧
      ∀ U ∈ J, |lin D U w ^ 2 - lin D U v ^ 2| < r * ∑ x ∈ D, |w x - v x| := by
  set zp : ℕ → ℝ := fun i => max (z i) 0 with hzp
  set zm : ℕ → ℝ := fun i => max (-z i) 0 with hzm
  have hpm : ∀ i, zp i - zm i = z i := by
    intro i
    simp only [hzp, hzm]
    rcases le_total 0 (z i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  have hpa : ∀ i, zp i + zm i = |z i| := by
    intro i
    simp only [hzp, hzm]
    rcases le_total 0 (z i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
      ring
  have hzp0 : ∀ i, 0 ≤ zp i := fun i => le_max_right _ _
  have hzm0 : ∀ i, 0 ≤ zm i := fun i => le_max_right _ _
  set σ := ∑ i ∈ D, zp i with hσ
  have hσm : ∑ i ∈ D, zm i = σ := by
    have h1 : σ - ∑ i ∈ D, zm i = 0 := by
      rw [hσ, ← sum_sub_distrib]
      simp_rw [hpm]
      exact hz0
    linarith
  have habs : ∑ i ∈ D, |z i| = 2 * σ := by
    rw [← sum_congr rfl fun i _ => hpa i, sum_add_distrib, hσm, ← hσ]
    ring
  obtain ⟨i₀, hi₀, hzi₀⟩ := hz
  have hσpos : 0 < σ := by
    have h1 : |z i₀| ≤ ∑ i ∈ D, |z i| := single_le_sum (fun i _ => abs_nonneg (z i)) hi₀
    have h2 : 0 < |z i₀| := abs_pos.mpr hzi₀
    linarith
  set ε := min (r / (4 * σ)) (1 / (3 * σ)) with hε
  have h4σ : (0:ℝ) < 4 * σ := mul_pos (by norm_num) hσpos
  have h3σ : (0:ℝ) < 3 * σ := mul_pos (by norm_num) hσpos
  have hεpos : 0 < ε := lt_min (div_pos hr h4σ) (div_pos one_pos h3σ)
  have hεσ1 : ε * σ ≤ r / 4 := by
    have h1 : ε ≤ r / (4 * σ) := min_le_left _ _
    calc ε * σ ≤ r / (4 * σ) * σ := mul_le_mul_of_nonneg_right h1 hσpos.le
      _ = r / 4 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff h4σ.ne' (by norm_num)]
        ring
  have hεσ2 : ε * σ ≤ 1 / 3 := by
    have h1 : ε ≤ 1 / (3 * σ) := min_le_right _ _
    calc ε * σ ≤ 1 / (3 * σ) * σ := mul_le_mul_of_nonneg_right h1 hσpos.le
      _ = 1 / 3 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff h3σ.ne' (by norm_num)]
        ring
  have htpos : 0 < ε * σ := mul_pos hεpos hσpos
  set t := ε * σ with ht
  let w : ℕ → ℝ := fun i => (1 - t) * p i + ε * zm i
  let v : ℕ → ℝ := fun i => (1 - t) * p i + ε * zp i
  have hlinw : ∀ U, lin D U w = (1 - t) * lin D U p + ε * lin D U zm := by
    intro U
    rw [show w = fun i => (fun i => (1 - t) * p i) i + (fun i => ε * zm i) i from rfl,
      lin_add, lin_smul, lin_smul]
  have hlinv : ∀ U, lin D U v = (1 - t) * lin D U p + ε * lin D U zp := by
    intro U
    rw [show v = fun i => (fun i => (1 - t) * p i) i + (fun i => ε * zp i) i from rfl,
      lin_add, lin_smul, lin_smul]
  have hnorm : ∀ q : ℕ → ℝ, (∀ i, 0 ≤ q i) → ∑ i ∈ D, q i = σ →
      normP D (fun i => (1 - t) * p i + ε * q i) := by
    intro q hq0 hqs
    have hpos : ∀ i ∈ D, 1/4 ≤ p i → 1/6 ≤ (1 - t) * p i + ε * q i := by
      intro i _ hpi
      have h1 : 0 ≤ ε * q i := mul_nonneg hεpos.le (hq0 i)
      have h2 := mul_le_mul_of_nonneg_left hpi (by linarith : (0:ℝ) ≤ 1 - t)
      linarith
    refine ⟨⟨fun i hi => ?_, ?_⟩, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (by linarith) (hp0 i hi)) (mul_nonneg hεpos.le (hq0 i))
    · refine hp3.trans (card_le_card fun i hi => ?_)
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1, by linarith [hpos i hi.1 hi.2]⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp1, hqs]
      ring
    · refine hp3.trans (card_le_card fun i hi => ?_)
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1, hpos i hi.1 hi.2⟩
  have hdist : ∑ x ∈ D, |w x - v x| = 2 * t := by
    have h1 : ∀ x, |w x - v x| = ε * |z x| := by
      intro x
      have : w x - v x = -(ε * z x) := by
        simp only [w, v]
        rw [← hpm x]
        ring
      rw [this, abs_neg, abs_mul, abs_of_pos hεpos]
    rw [sum_congr rfl fun x _ => h1 x, ← mul_sum, habs, ht]
    ring
  refine ⟨w, v, hnorm zm hzm0 hσm, hnorm zp hzp0 rfl, fun U hU => ?_⟩
  rw [hdist, hlinw, hlinv]
  by_cases hU0 : lin D U p = 0
  · rw [hU0]
    have hA : |lin D U zm| ≤ σ := by
      refine (lin_abs_le D U zm).trans (le_of_eq ?_)
      rw [← hσm]
      exact sum_congr rfl fun i _ => abs_of_nonneg (hzm0 i)
    have hB : |lin D U zp| ≤ σ := by
      refine (lin_abs_le D U zp).trans (le_of_eq ?_)
      exact sum_congr rfl fun i _ => abs_of_nonneg (hzp0 i)
    have hA2 : lin D U zm ^ 2 ≤ σ ^ 2 := sq_le_sq' (abs_le.mp hA).1 (abs_le.mp hA).2
    have hB2 : lin D U zp ^ 2 ≤ σ ^ 2 := sq_le_sq' (abs_le.mp hB).1 (abs_le.mp hB).2
    have e1 : ((1 - t) * 0 + ε * lin D U zm) ^ 2 - ((1 - t) * 0 + ε * lin D U zp) ^ 2
        = ε ^ 2 * (lin D U zm ^ 2 - lin D U zp ^ 2) := by ring
    rw [e1, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have h3 : |lin D U zm ^ 2 - lin D U zp ^ 2| ≤ σ ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (lin D U zm), sq_nonneg (lin D U zp)]
    have h4 : ε ^ 2 * |lin D U zm ^ 2 - lin D U zp ^ 2| ≤ ε ^ 2 * σ ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
    have h5 : ε ^ 2 * σ ^ 2 = t * t := by rw [ht]; ring
    have h6 : t * t < r * (2 * t) := by
      nlinarith [mul_le_mul_of_nonneg_right hεσ1 htpos.le, mul_pos hr htpos]
    linarith
  · have hz' := hk U hU hU0
    have h1 : lin D U zp - lin D U zm = 0 := by
      rw [← lin_sub]
      have : (fun i => zp i - zm i) = z := funext hpm
      rw [this, hz']
    have h2 : lin D U zp = lin D U zm := by linarith
    rw [h2, sub_self, abs_zero]
    exact mul_pos hr (by linarith)

/-- Contradiction with the stability hypothesis. -/
lemma stab_contra {D : Finset ℕ} {H : Finset (Finset ℕ)} {r : ℝ} (hr : 0 < r)
    (hst : ∀ E ∈ H, ∀ w v : ℕ → ℝ, normP D w → normP D v →
      ∃ U ∈ H.erase E, r * ∑ x ∈ D, |w x - v x| ≤ |lin D U w ^ 2 - lin D U v ^ 2|)
    {E : Finset ℕ} (hE : E ∈ H) {p z : ℕ → ℝ}
    (hp0 : ∀ i ∈ D, 0 ≤ p i) (hp1 : ∑ i ∈ D, p i = 1)
    (hp3 : 3 ≤ (D.filter fun i => 1/4 ≤ p i).card)
    (hz0 : ∑ i ∈ D, z i = 0) (hz : ∃ i ∈ D, z i ≠ 0)
    (hk : ∀ U ∈ H.erase E, lin D U p ≠ 0 → lin D U z = 0) : False := by
  obtain ⟨w, v, hw, hv, hlt⟩ := noStable hr hp0 hp1 hp3 hz0 hz hk
  obtain ⟨U, hU, hle⟩ := hst E hE w v hw hv
  exact absurd hle (not_le.mpr (hlt U hU))

/-- Every ordered triple is separated at least twice. -/
lemma tripleTwo {n : ℕ} {D : Finset ℕ} {H : Finset (Finset ℕ)} {r : ℝ} (hr : 0 < r)
    (hH : H.card = n + 4)
    (hst : ∀ E ∈ H, ∀ w v : ℕ → ℝ, normP D w → normP D v →
      ∃ U ∈ H.erase E, r * ∑ x ∈ D, |w x - v x| ≤ |lin D U w ^ 2 - lin D U v ^ 2|)
    {x y z : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (y ∈ U ↔ z ∈ U)).card := by
  by_contra hlt
  have hlt' : (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (y ∈ U ↔ z ∈ U)).card ≤ 1 := by omega
  obtain ⟨E, hE, hEU⟩ : ∃ E ∈ H, ∀ U ∈ H.erase E, ¬ ((x ∈ U ↔ y ∉ U) ∧ (y ∈ U ↔ z ∈ U)) := by
    by_cases hne : (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (y ∈ U ↔ z ∈ U)).Nonempty
    · obtain ⟨E, hE⟩ := hne
      refine ⟨E, (mem_filter.mp hE).1, fun U hU hPU => ?_⟩
      have hU' : U ∈ H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (y ∈ U ↔ z ∈ U) :=
        mem_filter.mpr ⟨(mem_erase.mp hU).2, hPU⟩
      exact (mem_erase.mp hU).1 (card_le_one.mp hlt' U hU' E hE)
    · obtain ⟨E, hE⟩ := card_pos.mp (by omega : 0 < H.card)
      exact ⟨E, hE, fun U hU hPU => hne ⟨U, mem_filter.mpr ⟨(mem_erase.mp hU).2, hPU⟩⟩⟩
  let p : ℕ → ℝ := fun i => (1/2) * δ y i + ((1/4) * δ x i + (1/4) * δ z i)
  let q : ℕ → ℝ := fun i => δ y i - δ x i
  have hlinp : ∀ U, lin D U p = (1/2) * sgn U y + ((1/4) * sgn U x + (1/4) * sgn U z) := by
    intro U
    simp only [p, lin_add, lin_smul, lin_δ U hx, lin_δ U hy, lin_δ U hz]
  have hlinq : ∀ U, lin D U q = sgn U y - sgn U x := by
    intro U
    simp only [q, lin_sub, lin_δ U hx, lin_δ U hy]
  refine stab_contra hr hst hE (p := p) (z := q) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _
    simp only [p, δ]
    split_ifs <;> norm_num
  · simp only [p, sum_add_distrib, ← mul_sum, sum_δ hx, sum_δ hy, sum_δ hz]
    norm_num
  · have hsub : ({x, y, z} : Finset ℕ) ⊆ D.filter fun i => 1/4 ≤ p i := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rw [mem_filter]
      rcases hi with h | h | h <;> rw [h]
      · exact ⟨hx, by norm_num [p, δ, hxy, hxz]⟩
      · exact ⟨hy, by norm_num [p, δ, hxy.symm, hyz]⟩
      · exact ⟨hz, by norm_num [p, δ, hxz.symm, hyz.symm]⟩
    have h3 : ({x, y, z} : Finset ℕ).card = 3 := card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    exact (le_of_eq h3.symm).trans (card_le_card hsub)
  · simp [q, sum_sub_distrib, sum_δ hx, sum_δ hy]
  · exact ⟨y, hy, by simp [q, δ, hxy.symm]⟩
  · intro U hU hp
    rw [hlinp] at hp
    rw [hlinq]
    exact triVan (hEU U hU) hp

/-- Every point of every four-point set is isolated by some cut. -/
lemma fourIso {n : ℕ} {D : Finset ℕ} {H : Finset (Finset ℕ)} {r : ℝ} (hr : 0 < r)
    (hD : D.card = n) (hH : H.card = n + 4)
    (hst : ∀ E ∈ H, ∀ w v : ℕ → ℝ, normP D w → normP D v →
      ∃ U ∈ H.erase E, r * ∑ x ∈ D, |w x - v x| ≤ |lin D U w ^ 2 - lin D U v ^ 2|)
    {a b c d : ℕ} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ U ∈ H, (b ∈ U ↔ a ∉ U) ∧ (c ∈ U ↔ a ∉ U) ∧ (d ∈ U ↔ a ∉ U) := by
  by_contra hno
  let p : ℕ → ℝ := fun i =>
    (1/4) * δ a i + ((1/4) * δ b i + ((1/4) * δ c i + (1/4) * δ d i))
  have hlinp : ∀ U, lin D U p =
      (1/4) * sgn U a + ((1/4) * sgn U b + ((1/4) * sgn U c + (1/4) * sgn U d)) := by
    intro U
    simp only [p, lin_add, lin_smul, lin_δ U ha, lin_δ U hb, lin_δ U hc, lin_δ U hd]
  let B1 : Finset ℕ → Prop := fun U => (b ∈ U ↔ c ∈ U) ∧ (a ∈ U ↔ d ∈ U) ∧ (a ∈ U ↔ b ∉ U)
  let B2 : Finset ℕ → Prop := fun U => (b ∈ U ↔ d ∈ U) ∧ (a ∈ U ↔ c ∈ U) ∧ (a ∈ U ↔ b ∉ U)
  let B3 : Finset ℕ → Prop := fun U => (c ∈ U ↔ d ∈ U) ∧ (a ∈ U ↔ b ∈ U) ∧ (a ∈ U ↔ c ∉ U)
  have h1 : 2 ≤ (H.filter B1).card := by
    refine (tripleTwo hr hH hst ha hb hc hab hac hbc).trans (card_le_card fun U hU => ?_)
    rw [mem_filter] at hU ⊢
    obtain ⟨hUH, e1, e2⟩ := hU
    exact ⟨hUH, bisect e1 e2 fun ⟨x1, x2, x3⟩ => hno ⟨U, hUH, x1, x2, x3⟩⟩
  have h2 : 2 ≤ (H.filter B2).card := by
    refine (tripleTwo hr hH hst ha hb hd hab had hbd).trans (card_le_card fun U hU => ?_)
    rw [mem_filter] at hU ⊢
    obtain ⟨hUH, e1, e2⟩ := hU
    exact ⟨hUH, bisect e1 e2 fun ⟨x1, x2, x3⟩ => hno ⟨U, hUH, x1, x3, x2⟩⟩
  have h3 : 2 ≤ (H.filter B3).card := by
    refine (tripleTwo hr hH hst ha hc hd hac had hcd).trans (card_le_card fun U hU => ?_)
    rw [mem_filter] at hU ⊢
    obtain ⟨hUH, e1, e2⟩ := hU
    exact ⟨hUH, bisect e1 e2 fun ⟨x1, x2, x3⟩ => hno ⟨U, hUH, x3, x1, x2⟩⟩
  have d12 : Disjoint (H.filter B1) (H.filter B2) := by
    rw [disjoint_filter]
    intro U _ e1 e2
    exact iff_not_self ((e2.2.1.trans e1.1.symm).symm.trans e1.2.2)
  have d123 : Disjoint (H.filter B1 ∪ H.filter B2) (H.filter B3) := by
    rw [disjoint_union_left, disjoint_filter, disjoint_filter]
    constructor
    · intro U _ e1 e3
      exact iff_not_self (e3.2.1.symm.trans e1.2.2)
    · intro U _ e2 e3
      exact iff_not_self (e3.2.1.symm.trans e2.2.2)
  have hvan : ∀ U, B1 U ∨ B2 U ∨ B3 U → lin D U p = 0 := by
    intro U hU
    rw [hlinp]
    exact fourVan hU
  set S := H.filter B1 ∪ H.filter B2 ∪ H.filter B3 with hS
  have hScard : 6 ≤ S.card := by
    rw [hS, card_union_of_disjoint d123, card_union_of_disjoint d12]
    omega
  have hSsub : S ⊆ H.filter fun U => lin D U p = 0 := by
    intro U hU
    simp only [hS, mem_union, mem_filter] at hU
    rw [mem_filter]
    rcases hU with (⟨h, e⟩ | ⟨h, e⟩) | ⟨h, e⟩
    · exact ⟨h, hvan U (Or.inl e)⟩
    · exact ⟨h, hvan U (Or.inr (Or.inl e))⟩
    · exact ⟨h, hvan U (Or.inr (Or.inr e))⟩
  obtain ⟨E, hE⟩ := card_pos.mp (by omega : 0 < H.card)
  set F := (H.erase E).filter fun U => ¬ lin D U p = 0 with hF
  have hFcard : F.card + 5 ≤ n + 3 := by
    have e1 : ((H.erase E).filter fun U => lin D U p = 0).card + F.card = (H.erase E).card :=
      card_filter_add_card_filter_not _
    rw [card_erase_of_mem hE, hH] at e1
    have e2 : 5 ≤ ((H.erase E).filter fun U => lin D U p = 0).card := by
      have : S.erase E ⊆ (H.erase E).filter fun U => lin D U p = 0 := by
        intro U hU
        rw [mem_erase] at hU
        have := hSsub hU.2
        rw [mem_filter] at this ⊢
        exact ⟨mem_erase.mpr ⟨hU.1, this.1⟩, this.2⟩
      have := card_le_card this
      have := pred_card_le_card_erase (s := S) (a := E)
      omega
    omega
  obtain ⟨z, hz, hzF⟩ := kernel D (insert ∅ F) (by
    have := card_insert_le (∅ : Finset ℕ) F
    omega)
  refine stab_contra hr hst hE (p := p) (z := z) ?_ ?_ ?_ ?_ hz ?_
  · intro i _
    simp only [p, δ]
    split_ifs <;> norm_num
  · simp only [p, sum_add_distrib, ← mul_sum, sum_δ ha, sum_δ hb, sum_δ hc, sum_δ hd]
    norm_num
  · have hsub : ({a, b, c} : Finset ℕ) ⊆ D.filter fun i => 1/4 ≤ p i := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rw [mem_filter]
      rcases hi with h | h | h <;> rw [h]
      · exact ⟨ha, by norm_num [p, δ, hab, hac, had]⟩
      · exact ⟨hb, by norm_num [p, δ, hab.symm, hbc, hbd]⟩
      · exact ⟨hc, by norm_num [p, δ, hac.symm, hbc.symm, hcd]⟩
    have h3 : ({a, b, c} : Finset ℕ).card = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    exact (le_of_eq h3.symm).trans (card_le_card hsub)
  · rw [← lin_empty]
    exact hzF ∅ (mem_insert_self _ _)
  · intro U hU hp
    exact hzF U (mem_insert_of_mem (mem_filter.mpr ⟨hU, hp⟩))

lemma lin_eq (D U : Finset ℕ) (z : ℕ → ℝ) : lin D U z = ∑ y ∈ D, sgn U y * z y := by
  unfold lin sgn
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- Four cuts splitting `{a, f 0, …, f 3}` as `{a, f i} | rest` defeat robustness
when there are exactly `n + 4` cuts. -/
lemma notRobust {n : ℕ} {D : Finset ℕ} {H : Finset (Finset ℕ)} (hD : D.card = n) (hn : 3 ≤ n)
    (hH : H.card = n + 4) {a : ℕ} (ha : a ∈ D) (f : Fin 4 → ℕ) (hf : ∀ j, f j ∈ D)
    (hfa : ∀ j, f j ≠ a) (hfi : Function.Injective f) (U : Fin 4 → Finset ℕ)
    (hU : ∀ j, U j ∈ H) (hside : ∀ i j, ((f j ∈ U i ↔ a ∈ U i) ↔ i = j)) :
    ∃ E ∈ H, ∃ w v : ℕ → ℝ, goodP D w ∧ goodP D v ∧
      (∀ V ∈ H.erase E, lin D V w ^ 2 = lin D V v ^ 2) ∧ ∃ i ∈ D, w i ≠ v i := by
  have hUi : Function.Injective U := by
    intro i j hij
    have h1 := (hside j j).mpr rfl
    rw [← hij] at h1
    exact (hside i j).mp h1
  set I := univ.image U with hI
  have hIcard : I.card = 4 := by
    rw [hI, card_image_of_injective _ hUi]
    simp
  obtain ⟨E, hEH, hEI⟩ : ∃ E ∈ H, E ∉ I := by
    by_contra hcon
    have := card_le_card (show H ⊆ I from fun E hE => by_contra fun h => hcon ⟨E, hE, h⟩)
    omega
  have hIsub : I ⊆ H.erase E := by
    intro V hV
    refine mem_erase.mpr ⟨fun h => hEI (h ▸ hV), ?_⟩
    obtain ⟨j, -, rfl⟩ := mem_image.mp hV
    exact hU j
  -- an explicit strictly positive vector balanced on the four cuts
  let τ : Fin 4 → ℕ → ℝ := fun i y => if (y ∈ U i ↔ a ∈ U i) then 1 else -1
  set O := D.filter fun y => y ≠ a ∧ ∀ j, f j ≠ y with hO
  let A : ℝ := 2 + ∑ u ∈ O, (6 - ∑ j, τ j u)
  let B : Fin 4 → ℝ := fun j => 1 + ∑ u ∈ O, (3 - τ j u)
  let m : ℕ → ℝ := fun y => (if y ≠ a ∧ ∀ j, f j ≠ y then 2 else 0) +
    (if y = a then A else 0) + ∑ j, (if y = f j then B j else 0)
  have hτ : ∀ j y, τ j y ≤ 1 := by
    intro j y
    simp only [τ]
    split_ifs <;> norm_num
  have hA : 2 ≤ A := by
    have : 0 ≤ ∑ u ∈ O, (6 - ∑ j, τ j u) := sum_nonneg fun u _ => by
      rw [Fin.sum_univ_four]
      linarith [hτ 0 u, hτ 1 u, hτ 2 u, hτ 3 u]
    simp only [A]
    linarith
  have hB : ∀ j, 1 ≤ B j := by
    intro j
    have : 0 ≤ ∑ u ∈ O, (3 - τ j u) := sum_nonneg fun u _ => by linarith [hτ j u]
    simp only [B]
    linarith
  have hm : ∀ y ∈ D, 1 ≤ m y := by
    intro y hy
    by_cases hya : y = a
    · rw [hya]
      have h0 : ∑ j, (if a = f j then B j else 0) = 0 :=
        sum_eq_zero fun j _ => ite_eq_right (fun h => hfa j h.symm)
      show 1 ≤ (if a ≠ a ∧ ∀ j, f j ≠ a then 2 else 0) + (if a = a then A else 0) +
        ∑ j, (if a = f j then B j else 0)
      rw [h0, ite_eq_right (show ¬(a ≠ a ∧ ∀ j, f j ≠ a) from fun h => h.1 rfl), ite_eq_left rfl]
      linarith
    · by_cases hyf : ∃ k, f k = y
      · obtain ⟨k, rfl⟩ := hyf
        have h0 : ∑ j, (if f k = f j then B j else 0) = B k := by
          rw [sum_eq_single k]
          · simp
          · intro j _ hjk
            rw [ite_eq_right]
            intro h
            exact hjk (hfi h).symm
          · simp
        show 1 ≤ (if f k ≠ a ∧ ∀ j, f j ≠ f k then 2 else 0) + (if f k = a then A else 0) +
          ∑ j, (if f k = f j then B j else 0)
        rw [h0, ite_eq_right (show ¬(f k ≠ a ∧ ∀ j, f j ≠ f k) from fun h => h.2 k rfl),
          ite_eq_right (hfa k)]
        linarith [hB k]
      · have hyf : ∀ j, f j ≠ y := fun j h => hyf ⟨j, h⟩
        have h0 : ∑ j, (if y = f j then B j else 0) = 0 :=
          sum_eq_zero fun j _ => ite_eq_right (fun h => hyf j h.symm)
        show 1 ≤ (if y ≠ a ∧ ∀ j, f j ≠ y then 2 else 0) + (if y = a then A else 0) +
          ∑ j, (if y = f j then B j else 0)
        rw [h0, ite_eq_left (show y ≠ a ∧ ∀ j, f j ≠ y from ⟨hya, hyf⟩), ite_eq_right hya]
        norm_num
  have hsg : ∀ i y, sgn (U i) y = sgn (U i) a * τ i y := by
    intro i y
    simp only [sgn, τ]
    by_cases h1 : y ∈ U i <;> by_cases h2 : a ∈ U i <;> simp [h1, h2]
  have hsf : ∀ i j, τ i (f j) = if i = j then 1 else -1 := by
    intro i j
    simp only [τ]
    by_cases h : i = j
    · rw [ite_eq_left ((hside i j).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((hside i j).mp h')), ite_eq_right h]
  have hbr : ∀ i, 2 * ∑ u ∈ O, τ i u + A + ∑ j, (if i = j then (1:ℝ) else -1) * B j = 0 := by
    intro i
    simp only [A, B, Fin.sum_univ_four, sum_add_distrib, sum_sub_distrib, sum_const,
      nsmul_eq_mul]
    fin_cases i <;> simp <;> ring
  have hlinm : ∀ i, lin D (U i) m = 0 := by
    intro i
    rw [lin_eq]
    have e1 : ∀ y, sgn (U i) y * m y =
        sgn (U i) y * (if y ≠ a ∧ ∀ j, f j ≠ y then 2 else 0) +
        sgn (U i) y * (if y = a then A else 0) +
        ∑ j, sgn (U i) y * (if y = f j then B j else 0) := by
      intro y
      simp only [m]
      rw [mul_add, mul_add, mul_sum]
    rw [sum_congr rfl fun y _ => e1 y, sum_add_distrib, sum_add_distrib, sum_comm]
    have e2 : ∑ y ∈ D, sgn (U i) y * (if y ≠ a ∧ ∀ j, f j ≠ y then 2 else 0) =
        ∑ u ∈ O, 2 * sgn (U i) u := by
      rw [hO, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    have e3 : ∑ y ∈ D, sgn (U i) y * (if y = a then A else 0) = sgn (U i) a * A := by
      simp only [mul_ite, mul_zero]
      rw [sum_ite_eq' D a, ite_eq_left ha]
    have e4 : ∀ j, ∑ y ∈ D, sgn (U i) y * (if y = f j then B j else 0) =
        sgn (U i) (f j) * B j := by
      intro j
      simp only [mul_ite, mul_zero]
      rw [sum_ite_eq' D (f j), ite_eq_left (hf j)]
    rw [e2, e3, sum_congr rfl fun j _ => e4 j]
    have e5 : ∑ u ∈ O, 2 * sgn (U i) u = sgn (U i) a * (2 * ∑ u ∈ O, τ i u) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [hsg i u]
      ring
    have e6 : ∑ j, sgn (U i) (f j) * B j =
        sgn (U i) a * ∑ j, (if i = j then (1:ℝ) else -1) * B j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hsg i (f j), hsf]
      ring
    rw [e5, e6]
    linear_combination (sgn (U i) a) * hbr i
  -- a common kernel vector of the remaining `n - 1` cuts
  set F := H.erase E \ I with hF
  have hFcard : F.card + 1 = n := by
    rw [hF, card_sdiff_of_subset hIsub, card_erase_of_mem hEH, hH, hIcard]
    omega
  obtain ⟨d, ⟨i₀, hi₀, hdi₀⟩, hdF⟩ := kernel D F (by omega)
  set s := ∑ y ∈ D, |d y| with hs
  have hs0 : 0 ≤ s := sum_nonneg fun y _ => abs_nonneg _
  set ε := 1 / (1 + s) with hε
  have hεpos : 0 < ε := div_pos one_pos (by linarith)
  have hεd : ∀ y ∈ D, ε * |d y| < 1 := by
    intro y hy
    have h1 : |d y| ≤ s := single_le_sum (fun y _ => abs_nonneg (d y)) hy
    rw [hε, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
    linarith
  have hgood : ∀ t : ℝ, |t| ≤ ε → goodP D (fun y => m y + t * d y) := by
    intro t ht
    have hpos : ∀ y ∈ D, 0 < m y + t * d y := by
      intro y hy
      have h1 : |t * d y| ≤ ε * |d y| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      have h2 := hεd y hy
      have h3 := hm y hy
      have h4 := neg_abs_le (t * d y)
      linarith
    refine ⟨fun y hy => (hpos y hy).le, ?_⟩
    show 3 ≤ (D.filter fun y => 0 < m y + t * d y).card
    rw [filter_true_of_mem hpos, hD]
    exact hn
  have hlin : ∀ (t : ℝ) (V : Finset ℕ), lin D V (fun y => m y + t * d y) =
      lin D V m + t * lin D V d := by
    intro t V
    rw [show (fun y => m y + t * d y) = fun y => m y + (fun y => t * d y) y from rfl,
      lin_add, lin_smul]
  refine ⟨E, hEH, fun y => m y + ε * d y, fun y => m y + (-ε) * d y,
    hgood ε (abs_of_pos hεpos).le, hgood (-ε) (le_of_eq (by rw [abs_neg, abs_of_pos hεpos])),
    fun V hV => ?_, i₀, hi₀, ?_⟩
  · rw [hlin, hlin]
    by_cases hVI : V ∈ I
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hVI
      rw [hlinm j]
      ring
    · rw [hdF V (mem_sdiff.mpr ⟨hV, hVI⟩)]
      ring
  · intro h
    beta_reduce at h
    have : 2 * ε * d i₀ = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact hdi₀ h'

/-- Robustness pushes isolation from four-point sets to all larger sets. -/
lemma isolAll {n : ℕ} {D : Finset ℕ} {H : Finset (Finset ℕ)} (hD : D.card = n) (hn : 3 ≤ n)
    (hH : H.card = n + 4)
    (hrob : ∀ E ∈ H, ∀ w v : ℕ → ℝ, goodP D w → goodP D v →
      (∀ V ∈ H.erase E, lin D V w ^ 2 = lin D V v ^ 2) → ∀ i ∈ D, w i = v i)
    (h4 : ∀ W ⊆ D, W.card = 4 → ∀ a ∈ W, ∃ U ∈ H, isol W U a) :
    ∀ k : ℕ, ∀ W ⊆ D, W.card = k + 4 → ∀ a ∈ W, ∃ U ∈ H, isol W U a := by
  intro k
  induction k with
  | zero =>
    intro W hW hc a ha
    exact h4 W hW (by simpa using hc) a ha
  | succ k ih =>
    intro W hW hc a ha
    by_contra hno
    have hno : ∀ U ∈ H, ¬ isol W U a := fun U hU h => hno ⟨U, hU, h⟩
    have hce : (W.erase a).card = k + 4 := by
      rw [card_erase_of_mem ha, hc]
      omega
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show 4 ≤ (W.erase a).card by omega)
    let f : Fin 4 → ℕ := fun j => T.orderEmbOfFin hTc j
    have hfT : ∀ j, f j ∈ W.erase a := fun j => hT (orderEmbOfFin_mem T hTc j)
    have hfi : Function.Injective f := (T.orderEmbOfFin hTc).injective
    have hj : ∀ j : Fin 4, ∃ U ∈ H, isol (W.erase (f j)) U a := by
      intro j
      have hfj := mem_erase.mp (hfT j)
      exact ih (W.erase (f j)) ((erase_subset _ _).trans hW)
        (by rw [card_erase_of_mem hfj.2, hc]; omega) a
        (mem_erase.mpr ⟨fun h => hfj.1 h.symm, ha⟩)
    choose U hUH hUiso using hj
    have hside : ∀ i j, ((f j ∈ U i ↔ a ∈ U i) ↔ i = j) := by
      intro i j
      constructor
      · intro h
        by_contra hij
        have hfj := mem_erase.mp (hfT j)
        have hne : f j ≠ f i := fun h' => hij (hfi h').symm
        have := hUiso i (f j) (mem_erase.mpr ⟨hne, hfj.2⟩) hfj.1
        exact iff_not_self (h.symm.trans this)
      · rintro rfl
        have hn' := hno (U i) (hUH i)
        simp only [isol, not_forall] at hn'
        obtain ⟨y, hyW, hya, hy⟩ := hn'
        by_cases hyf : y = f i
        · rw [hyf] at hy
          exact iff_of_not_iff_not hy
        · exact absurd (hUiso i y (mem_erase.mpr ⟨hyf, hyW⟩) hya) hy
    obtain ⟨E, hE, w, v, hw, hv, hread, i, hi, hne⟩ :=
      notRobust hD hn hH (hW ha) f (fun j => hW (mem_of_mem_erase (hfT j)))
        (fun j => ne_of_mem_erase (hfT j)) hfi U hUH hside
    exact hne (hrob E hE w v hw hv hread i hi)

/-- With every point a singleton cut, the four other cuts must separate all points. -/
lemma count16 {n : ℕ} {D : Finset ℕ} {H : Finset (Finset ℕ)} (hD : D.card = n) (hn : 3 ≤ n)
    (hH : H.card = n + 4)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
      2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (y ∈ U ↔ z ∈ U)).card)
    (hiso : ∀ a ∈ D, ∃ U ∈ H, isol D U a) : n ≤ 16 := by
  choose! S hSH hSi using hiso
  have third : ∀ x y : ℕ, ∃ z ∈ D, z ≠ x ∧ z ≠ y := by
    intro x y
    have e1 := pred_card_le_card_erase (s := D) (a := x)
    have e2 := pred_card_le_card_erase (s := D.erase x) (a := y)
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < ((D.erase x).erase y).card)
    rw [mem_erase, mem_erase] at hz
    exact ⟨z, hz.2.2, hz.2.1, hz.1⟩
  have hinj : Set.InjOn S D := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨z, hz, hzx, hzy⟩ := third x y
    have h1 := hSi x hx y hy (Ne.symm hne)
    have h2 := hSi x hx z hz hzx
    have h3 := hSi y hy z hz hzy
    rw [← hxy] at h3
    exact iff_not_self ((h2.trans h1.symm).symm.trans h3)
  set Sg := D.image S with hSg
  have hSgc : Sg.card = n := by rw [hSg, card_image_of_injOn hinj, hD]
  have hSgH : Sg ⊆ H := by
    intro V hV
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hV
    exact hSH w hw
  set R := H \ Sg with hR
  have hRc : R.card = 4 := by
    rw [hR, card_sdiff_of_subset hSgH, hH, hSgc]
    omega
  have hphi : Set.InjOn (fun x => R.filter fun V => x ∈ V) D := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨z, hz, hzx, hzy⟩ := third x y
    have hsame : ∀ V ∈ R, (x ∈ V ↔ y ∈ V) := by
      intro V hV
      have e := congrArg (fun T : Finset (Finset ℕ) => V ∈ T) hxy
      simp only [mem_filter, hV, true_and] at e
      exact Iff.of_eq e
    have hsub : (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (y ∈ U ↔ z ∈ U)) ⊆ {S x} := by
      intro V hV
      rw [mem_filter] at hV
      obtain ⟨hVH, e1, e2⟩ := hV
      rw [mem_singleton]
      by_cases hVR : V ∈ R
      · exact (iff_not_self ((hsame V hVR).symm.trans e1)).elim
      · have hVS : V ∈ Sg := by
          by_contra hVS
          exact hVR (mem_sdiff.mpr ⟨hVH, hVS⟩)
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hVS
        by_cases hwx : w = x
        · rw [hwx]
        · exfalso
          by_cases hwy : w = y
          · rw [hwy] at e2
            exact iff_not_self (e2.trans (hSi y hy z hz hzy))
          · have f1 := hSi w hw x hx (Ne.symm hwx)
            have f2 := hSi w hw y hy (Ne.symm hwy)
            exact iff_not_self ((f1.trans f2.symm).symm.trans e1)
    have h1 := card_le_card hsub
    rw [card_singleton] at h1
    have h2 := hL x hx y hy z hz hne (Ne.symm hzx) (Ne.symm hzy)
    omega
  have hle := card_le_card_of_injOn (s := D) (t := R.powerset) (fun x => R.filter fun V => x ∈ V)
    (fun x _ => by rw [mem_coe, mem_powerset]; exact filter_subset _ _) hphi
  rw [card_powerset, hRc, hD] at hle
  omega

end Jx08Refute

open Jx08Refute in
theorem Conjectures.Cuts.Refute400627d620bd3bbfc42e00b1 : ¬ (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let normed := fun (D : Finset ℕ) (a : ℝ) (w : ℕ → ℝ) =>
  good D w ∧ (∑ x ∈ D, w x) = 1 ∧ 3 ≤ (D.filter fun x => a ≤ w x).card
let stable := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) (a r : ℝ) =>
  ∀ w v : ℕ → ℝ, normed D a w → normed D a v →
    ∃ U ∈ H, r * (∑ x ∈ D, |w x-v x|) ≤ |sq D U w - sq D U v|
∃ c : ℝ, 0 < c ∧ ∃ K N : ℕ, 6 ≤ N ∧ ∀ n : ℕ, N ≤ n →
  let D := Finset.range n
  ∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧ H.card = n+4 ∧ robust D H ∧
    ∀ a : ℝ, 0 < a → a ≤ 1/6 → ∀ E ∈ H, stable D (H.erase E) a (c*a/(n:ℝ)^K)) := by
  intro h
  dsimp only at h
  obtain ⟨c, hc, K, N, -, hall⟩ := h
  have hn17 : 17 ≤ max N 17 := le_max_right _ _
  have hNn : N ≤ max N 17 := le_max_left _ _
  generalize max N 17 = n at hn17 hNn
  obtain ⟨H, -, hHcard, hrob, hst⟩ := hall n hNn
  have hD : (range n).card = n := card_range n
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : (0:ℝ) < c * (1/6) / (n:ℝ)^K := div_pos (mul_pos hc (by norm_num)) (pow_pos hnpos K)
  have hst' : ∀ E ∈ H, ∀ w v : ℕ → ℝ, normP (range n) w → normP (range n) v →
      ∃ U ∈ H.erase E, c * (1/6) / (n:ℝ)^K * ∑ x ∈ range n, |w x - v x| ≤
        |lin (range n) U w ^ 2 - lin (range n) U v ^ 2| :=
    fun E hE w v hw hv => hst (1/6) (by norm_num) (by norm_num) E hE w v hw hv
  have hrob' : ∀ E ∈ H, ∀ w v : ℕ → ℝ, goodP (range n) w → goodP (range n) v →
      (∀ V ∈ H.erase E, lin (range n) V w ^ 2 = lin (range n) V v ^ 2) →
      ∀ i ∈ range n, w i = v i := hrob
  have hL : ∀ x ∈ range n, ∀ y ∈ range n, ∀ z ∈ range n, x ≠ y → x ≠ z → y ≠ z →
      2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (y ∈ U ↔ z ∈ U)).card :=
    fun x hx y hy z hz hxy hxz hyz => tripleTwo hr hHcard hst' hx hy hz hxy hxz hyz
  have h4 : ∀ W ⊆ range n, W.card = 4 → ∀ a ∈ W, ∃ U ∈ H, isol W U a := by
    intro W hW hcW a ha
    have h3 : (W.erase a).card = 3 := by rw [card_erase_of_mem ha, hcW]
    obtain ⟨b, c', d, hbc, hbd, hcd, hbcd⟩ := card_eq_three.mp h3
    have hb : b ∈ W.erase a := by rw [hbcd]; simp
    have hc' : c' ∈ W.erase a := by rw [hbcd]; simp
    have hd : d ∈ W.erase a := by rw [hbcd]; simp
    obtain ⟨U, hU, e1, e2, e3⟩ := fourIso hr hD hHcard hst' (hW ha)
      (hW (mem_of_mem_erase hb)) (hW (mem_of_mem_erase hc')) (hW (mem_of_mem_erase hd))
      (ne_of_mem_erase hb).symm (ne_of_mem_erase hc').symm (ne_of_mem_erase hd).symm
      hbc hbd hcd
    refine ⟨U, hU, fun y hy hya => ?_⟩
    have hy' : y ∈ W.erase a := mem_erase.mpr ⟨hya, hy⟩
    rw [hbcd] at hy'
    simp only [mem_insert, mem_singleton] at hy'
    rcases hy' with rfl | rfl | rfl
    · exact e1
    · exact e2
    · exact e3
  have hiso := isolAll hD (by omega) hHcard hrob' h4 (n - 4) (range n) subset_rfl
    (by rw [hD]; omega)
  have := count16 hD (by omega) hHcard hL hiso
  omega
