import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Polynomial MeasureTheory
open scoped ENNReal
namespace P114Bridge
noncomputable def length (p : ℂ[X]) : ENNReal := μH[1] {z : ℂ | ‖p.eval z‖ = 1}
theorem length_taylor (p : ℂ[X]) (a : ℂ) : length (p.taylor a) = length p := by
  let e : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight a
  change μH[1] {z : ℂ | ‖(p.taylor a).eval z‖ = 1} = μH[1] {z : ℂ | ‖p.eval z‖ = 1}
  simp only [taylor_eval]
  exact e.hausdorffMeasure_preimage 1 {z : ℂ | ‖p.eval z‖ = 1}
theorem length_linear (a : ℂ) : length (X + C a) = length X := by
  simpa only [taylor_X] using length_taylor (X : ℂ[X]) a
theorem degree_one (p : ℂ[X]) (hm : p.Monic) (hd : p.natDegree = 1) :
    μH[1] {z : ℂ | ‖p.eval z‖ = 1} = μH[1] {z : ℂ | ‖((X : ℂ[X]) ^ 1 - 1).eval z‖ = 1} := by
  change length p = length ((X : ℂ[X]) ^ 1 - 1)
  rw [hm.eq_X_add_C hd, length_linear, pow_one]
  simpa [C_neg, sub_eq_add_neg] using (length_linear (-1 : ℂ)).symm
theorem centered_representative (p : ℂ[X]) (hm : p.Monic) (hn : 1 ≤ p.natDegree) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      q.coeff (p.natDegree - 1) = 0 ∧ length q = length p := by
  let n := p.natDegree
  let d := hasseDeriv (n - 1) p
  have ddeg : d.natDegree ≤ 1 := by
    have h := natDegree_hasseDeriv_le p (n - 1)
    change d.natDegree ≤ n - (n - 1) at h
    change 1 ≤ n at hn
    omega
  have dn : d.coeff 1 = (n : ℂ) := by
    change 1 ≤ n at hn
    have eq₁ : 1 + (n - 1) = n := by omega
    have choose₁ : n.choose (n - 1) = n := by
      rw [Nat.choose_symm hn, Nat.choose_one_right]
    change (hasseDeriv (n - 1) p).coeff 1 = _
    rw [hasseDeriv_coeff, eq₁, choose₁]
    have hmon := hm.coeff_natDegree
    change p.coeff n = 1 at hmon
    rw [hmon, mul_one]
  let a : ℂ := -d.coeff 0 / n
  refine ⟨p.taylor a, ?_, natDegree_taylor p a, ?_, length_taylor p a⟩
  · change (p.taylor a).leadingCoeff = 1
    rw [leadingCoeff_taylor, hm.leadingCoeff]
  · change (p.taylor a).coeff (n - 1) = 0
    rw [taylor_coeff]
    change d.eval a = 0
    have da : d.eval a = d.coeff 1 * a + d.coeff 0 := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one ddeg]
      simp
    rw [da, dn]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp [a]
    field_simp
    ring
end P114Bridge
namespace P114Bridge
theorem model_rotation_eq (n : ℕ) (hn : 1 ≤ n) (b : ℂ) (hb : ‖b‖ = 1) :
    length ((X : ℂ[X]) ^ n - C b) = length ((X : ℂ[X]) ^ n - 1) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq b (by omega : 0 < n)
  have hnu : ‖u‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by omega : n ≠ 0)).mp
    rwa [← norm_pow, hu]
  have hu0 : u ≠ 0 := fun hz => by simp [hz] at hnu
  let f : ℂ → ℂ := fun z => u * z
  have hf : Isometry f := Isometry.of_dist_eq fun x y => by
    simp only [f, dist_eq_norm, ← mul_sub, norm_mul, hnu, one_mul]
  have hsurj : Function.Surjective f := fun y =>
    ⟨u⁻¹ * y, by simp [f, hu0]⟩
  let s : Set ℂ := {z : ℂ | ‖z ^ n - b‖ = 1}
  let t : Set ℂ := {z : ℂ | ‖z ^ n - 1‖ = 1}
  have hst : f ⁻¹' s = t := by
    ext z
    change ‖(u * z) ^ n - b‖ = 1 ↔ ‖z ^ n - 1‖ = 1
    have hz : (u * z) ^ n - b = b * (z ^ n - 1) := by
      rw [mul_pow, ← hu]
      ring
    rw [hz, norm_mul, hb, one_mul]
  have hm := hf.hausdorffMeasure_preimage (d := 1) (Or.inr hsurj) s
  rw [hst, hsurj.range_eq, Set.inter_univ] at hm
  simpa [length, s, t] using hm.symm
theorem model_orbit_eq (n : ℕ) (hn : 1 ≤ n) (a b : ℂ) (hb : ‖b‖ = 1) :
    length ((X - C a) ^ n - C b) = length ((X : ℂ[X]) ^ n - 1) := by
  have ht : taylor a ((X - C a) ^ n - C b) = X ^ n - C b := by
    simp
  have hlen := length_taylor ((X - C a) ^ n - C b) a
  rw [ht] at hlen
  exact hlen.symm.trans (model_rotation_eq n hn b hb)
end P114Bridge
open Polynomial
open scoped BigOperators
namespace P114Bridge
theorem unique_critical_value (p : ℂ[X]) (hm : p.Monic) (hn : 1 ≤ p.natDegree)
    (v : ℂ) (hv : ∀ z : ℂ, p.derivative.eval z = 0 → p.eval z = v) :
    ∃ a : ℂ, p = (X - C a) ^ p.natDegree + C v := by
  classical
  let q := p - C v
  let S : Finset ℂ := q.roots.toFinset
  have hqdeg : q.natDegree = p.natDegree := natDegree_sub_C
  have hqpos : 0 < q.natDegree := by omega
  have hq0 : q ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hqpos; omega
  have hqder0 : q.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hqmono : q.Monic := hm.sub_of_left <|
    (degree_C_le (a := v)).trans_lt <|
      (natDegree_pos_iff_degree_pos).mp (by omega)
  have hqder : q.derivative = p.derivative := by simp [q]
  have hsub : ∀ x ∈ q.derivative.roots, x ∈ S := by
    intro x hx
    have hder : p.derivative.eval x = 0 := by
      rw [← hqder]
      exact (mem_roots hqder0).mp hx
    change x ∈ q.roots.toFinset
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hq0).mpr
    change (p - C v).eval x = 0
    simp [hv x hder]
  have hmult : ∀ x ∈ S, q.derivative.roots.count x + 1 = q.roots.count x := by
    intro x hx
    have hx' : x ∈ q.roots := Multiset.mem_toFinset.mp hx
    have hpos : 0 < q.roots.count x := Multiset.count_pos.mpr hx'
    have hroot : q.IsRoot x := (mem_roots hq0).mp hx'
    rw [count_roots, derivative_rootMultiplicity_of_root hroot, ← count_roots]
    omega
  have hsumder : ∑ x ∈ S, q.derivative.roots.count x = q.natDegree - 1 := by
    rw [Multiset.sum_count_eq_card hsub, IsAlgClosed.card_roots_eq_natDegree, natDegree_derivative]
  have hsum : ∑ x ∈ S, q.roots.count x = q.natDegree := by
    rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree]
  have hs : S.card = 1 := by
    calc
      S.card = ∑ _x ∈ S, 1 := by simp
      _ = q.natDegree - (q.natDegree - 1) := by
        have hf := Finset.sum_congr rfl hmult
        rw [Finset.sum_add_distrib, hsumder, hsum] at hf
        omega
      _ = 1 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
  have hcount : q.rootMultiplicity a = q.natDegree := by
    rw [ha, Finset.sum_singleton, count_roots] at hsum
    exact hsum
  have hfact : q = (X - C a) ^ p.natDegree := by
    calc
      q = (q.roots.map (X - C ·)).prod := (IsAlgClosed.splits q).eq_prod_roots_of_monic hqmono
      _ = (X - C a) ^ p.natDegree := by
        rw [prod_multiset_root_eq_finset_root, ← (show S = q.roots.toFinset from rfl),
          ha, Finset.prod_singleton, hcount, hqdeg]
  refine ⟨a, ?_⟩
  rw [← hfact]
  exact (sub_add_cancel p (C v)).symm
end P114Bridge
namespace P114Bridge
def CriticalValueDominance : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n) (p : ℂ[X]), p.Monic → p.natDegree = n →
    ∃ (q : ℂ[X]) (v : ℂ), q.Monic ∧ q.natDegree = n ∧
      length p ≤ length q ∧ ‖v‖ = 1 ∧
      (∀ z : ℂ, q.derivative.eval z = 0 → q.eval z = v)
theorem comparison_from_dominance (H : CriticalValueDominance) :
    (letI := Classical.propDecidable;
      open Polynomial MeasureTheory Filter in
      let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
      let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
      ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
        lemniscateLength p ≤ lemniscateLength (X ^ n - 1)) := by
  change ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℂ[X]), p.Monic → p.natDegree = n →
    length p ≤ length ((X : ℂ[X]) ^ n - 1)
  intro n hn p hp hd
  by_cases h₁ : n = 1
  · rw [h₁]
    exact (degree_one p hp (hd.trans h₁)).le
  · obtain ⟨q, v, hqm, hqdeg, hle, hv, hcrit⟩ := H n (by omega) p hp hd
    obtain ⟨a, ha⟩ := unique_critical_value q hqm (by omega) v hcrit
    rw [hqdeg, ← sub_neg_eq_add, ← C_neg] at ha
    rw [ha, model_orbit_eq n hn a (-v) (by simpa only [norm_neg] using hv)] at hle
    exact hle
end P114Bridge
namespace P114Bridge
def CircleCritical (q : ℂ[X]) : Prop :=
  ∀ z : ℂ, q.derivative.eval z = 0 → ‖q.eval z‖ = 1
def CommonCritical (q : ℂ[X]) : Prop :=
  ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ z : ℂ, q.derivative.eval z = 0 → q.eval z = v
theorem circleCritical_taylor (q : ℂ[X]) (a : ℂ) (h : CircleCritical q) :
    CircleCritical (q.taylor a) := by
  intro z hz
  rw [← taylor_derivative, taylor_eval] at hz
  simpa only [taylor_eval] using h (z + a) hz
theorem common_of_degree_two (q : ℂ[X]) (hd : q.natDegree = 2)
    (hcircle : CircleCritical q) : CommonCritical q := by
  classical
  let d := q.derivative
  have hd0 : d ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hd1 : d.natDegree = 1 := by
    change q.derivative.natDegree = 1
    rw [natDegree_derivative, hd]
  have hcard : d.roots.card = 1 := IsAlgClosed.card_roots_eq_natDegree.trans hd1
  obtain ⟨r, hroots⟩ := Multiset.card_eq_one.mp hcard
  have hr : r ∈ d.roots := by simp [hroots]
  have hrd : d.eval r = 0 := (mem_roots hd0).mp hr
  refine ⟨q.eval r, hcircle r hrd, ?_⟩
  intro z hz
  have hz' : z ∈ d.roots := (mem_roots hd0).mpr hz
  have heq : z = r := by simpa [hroots] using hz'
  simp [heq]
def CircleDominator : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n) (p : ℂ[X]), p.Monic → p.natDegree = n →
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ length p ≤ length q ∧ CircleCritical q
def NonCollisionBound : Prop :=
  ∀ (n : ℕ) (_hn : 3 ≤ n) (q : ℂ[X]), q.Monic → q.natDegree = n →
    CircleCritical q → ¬ CommonCritical q → length q ≤ length ((X : ℂ[X]) ^ n - 1)
theorem comparison_from_two_analytic_inputs (existCircle : CircleDominator)
    (boundDistinct : NonCollisionBound) :
    (letI := Classical.propDecidable;
      open Polynomial MeasureTheory Filter in
      let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
      let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
      ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
        lemniscateLength p ≤ lemniscateLength (X ^ n - 1)) := by
  change ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℂ[X]), p.Monic → p.natDegree = n →
    length p ≤ length ((X : ℂ[X]) ^ n - 1)
  intro n hn p hp hd
  by_cases h₁ : n = 1
  · rw [h₁]
    exact (degree_one p hp (hd.trans h₁)).le
  · have h₂ : 2 ≤ n := by omega
    obtain ⟨q, hqm, hqdeg, hle, hcircle⟩ := existCircle n h₂ p hp hd
    by_cases hcommon : CommonCritical q
    · obtain ⟨v, hv, hcrit⟩ := hcommon
      obtain ⟨a, ha⟩ := unique_critical_value q hqm (by omega) v hcrit
      rw [hqdeg, ← sub_neg_eq_add, ← C_neg] at ha
      rw [ha, model_orbit_eq n hn a (-v) (by simpa only [norm_neg] using hv)] at hle
      exact hle
    · have h₃ : 3 ≤ n := by
        by_contra hn₃
        have hqd2 : q.natDegree = 2 := by omega
        exact hcommon (common_of_degree_two q hqd2 hcircle)
      exact hle.trans (boundDistinct n h₃ q hqm hqdeg hcircle hcommon)
end P114Bridge
