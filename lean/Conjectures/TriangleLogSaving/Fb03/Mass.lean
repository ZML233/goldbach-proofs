import Conjectures.TriangleLogSaving.Fb03.CutBase

noncomputable section
namespace Rect
open Finset
open scoped Classical BigOperators

private theorem crtMean {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hc : d.Coprime e)
    (s : ℕ → Finset ℕ) (hsub : ∀ m, s m ⊆ range m)
    (hmem : ∀ x, x ∈ s (d*e) ↔ x < d*e ∧ x % d ∈ s d ∧ x % e ∈ s e)
    {f g h : ℕ → ℝ} (hf : ∀ x, f x = g (x % d) * h (x % e)) :
    (𝔼 x ∈ s (d*e), f x) = (𝔼 i ∈ s d, g i) * 𝔼 j ∈ s e, h j := by
  rw [expect_mul_expect, ← expect_product']
  refine expect_bij (fun x _ => (x % d, x % e)) ?_ (fun x _ => hf x) ?_ ?_
  · exact fun x hx => mem_product.mpr ((hmem x).mp hx).2
  · intro x hx y hy hxy
    have hm : x ≡ y [MOD d*e] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj hxy)
    exact hm.eq_of_lt_of_lt ((hmem x).mp hx).1 ((hmem y).mp hy).1
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    let z := Nat.chineseRemainder hc i j
    have h1 : z.val % d = i := Eq.trans z.property.1
      (Nat.mod_eq_of_lt (mem_range.mp (hsub d hi)))
    have h2 : z.val % e = j := Eq.trans z.property.2
      (Nat.mod_eq_of_lt (mem_range.mp (hsub e hj)))
    refine ⟨z.val, (hmem _).mpr ?_, Prod.ext h1 h2⟩
    exact ⟨Nat.chineseRemainder_lt_mul hc i j hd.ne' he.ne', h1.symm ▸ hi, h2.symm ▸ hj⟩

private theorem crtRange {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hc : d.Coprime e)
    {f g h : ℕ → ℝ} (hf : ∀ x, f x = g (x % d) * h (x % e)) :
    (𝔼 x ∈ range (d*e), f x) = (𝔼 i ∈ range d, g i) * 𝔼 j ∈ range e, h j := by
  refine crtMean hd he hc range (fun _ => Subset.rfl) ?_ hf
  intro x
  simp only [mem_range, Nat.mod_lt x hd, Nat.mod_lt x he, and_true]

private theorem crtReduced {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hc : d.Coprime e)
    {f g h : ℕ → ℝ} (hf : ∀ x, f x = g (x % d) * h (x % e)) :
    (𝔼 x ∈ reduced (d*e), f x) = (𝔼 i ∈ reduced d, g i) * 𝔼 j ∈ reduced e, h j := by
  refine crtMean hd he hc reduced (fun _ => filter_subset _ _) ?_ hf
  intro x
  simp only [reduced, mem_filter, mem_range, Nat.mod_lt x hd, Nat.mod_lt x he, true_and,
    Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq x d).gcd_eq,
    (Nat.mod_modEq x e).gcd_eq]

private theorem crtLcm {q r u v : ℕ} (hc : Nat.Coprime (Nat.lcm q r) (Nat.lcm u v)) :
    Nat.lcm (q*u) (r*v) = Nat.lcm q r * Nat.lcm u v := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd
      (Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
      (Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
  · refine hc.mul_dvd_of_dvd_of_dvd (Nat.lcm_dvd ?_ ?_) (Nat.lcm_dvd ?_ ?_)
    · exact dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_left _ _)
    · exact dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_right _ _)
    · exact dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_left _ _)
    · exact dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _)

private theorem crtAtomMod {q d : ℕ} (h : q ∣ d) (n a b : ℕ) :
    atom q n a b = atom q (n % d) (a % d) (b % d) := by
  unfold atom
  split
  · refine prod_congr rfl fun p hp => ?_
    have hpd := dvd_trans (Nat.mem_primeFactors.mp hp).2.1 h
    have hn : n % d % p = n % p := (Nat.mod_modEq n d).of_dvd hpd
    have hab : (a % d * (b % d)) % p = (a*b) % p :=
      ((Nat.mod_modEq a d).mul (Nat.mod_modEq b d)).of_dvd hpd
    simp only [loc, hn, hab]
  · rfl

private theorem crtAtom {d e q u : ℕ} (hc : d.Coprime e) (hq : q ∣ d) (hu : u ∣ e)
    (n a b : ℕ) :
    atom (q*u) n a b = atom q (n % d) (a % d) (b % d) *
      atom u (n % e) (a % e) (b % e) := by
  rw [← crtAtomMod hq, ← crtAtomMod hu]
  have hs := hc.of_dvd hq hu
  unfold atom
  rw [hs.primeFactors_mul, prod_union hs.disjoint_primeFactors]
  by_cases hq' : Squarefree q <;> by_cases hu' : Squarefree u <;>
    simp [Nat.squarefree_mul hs, hq', hu']

theorem mass_mul {q r u v : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hc : Nat.Coprime (Nat.lcm q r) (Nat.lcm u v)) :
    mass (q*u) (r*v) = mass q r * mass u v := by
  have hd := Nat.lcm_pos hq hr
  have he := Nat.lcm_pos hu hv
  simp only [mass, crtLcm hc]
  refine crtRange hd he hc fun n => ?_
  refine crtReduced hd he hc fun a => ?_
  refine crtReduced hd he hc fun b => ?_
  rw [← abs_mul]
  congr 1
  simp only [gram, crtLcm hc]
  refine crtReduced hd he hc fun m => ?_
  rw [crtAtom hc (Nat.dvd_lcm_left q r) (Nat.dvd_lcm_left u v),
      crtAtom hc (Nat.dvd_lcm_right q r) (Nat.dvd_lcm_right u v), mul_mul_mul_comm]

end Rect
end
