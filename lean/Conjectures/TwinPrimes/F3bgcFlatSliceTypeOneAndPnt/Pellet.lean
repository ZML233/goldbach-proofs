import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Excision

/-
SPDX-License-Identifier: Apache-2.0
The Pellet sign in unimodular coordinates, including the triangular case.
-/

open Polynomial Finset UniqueFactorizationMonoid EEJ
open scoped Classical
noncomputable section
namespace FlatThree

variable {f : FlatThree.Frame} {p q : Pt} {x y z a b : R} {n H : ℕ}

theorem lam_fac (hx : x.Monic) : lam x = (-1:ℝ)^(normalizedFactors x).card := by
  rw [lam,ite_eq_right (not_not.mpr hx),neg_one_pow_eq_ite]
  simp only [Nat.even_iff]

theorem lam_mul (hx : x.Monic) (hy : y.Monic) : lam (x*y) = lam x * lam y := by
  rw [lam_fac (hx.mul hy),lam_fac hx,lam_fac hy,normalizedFactors_mul hx.ne_zero hy.ne_zero,
    Multiset.card_add,pow_add]

theorem lam_abs (hx : x.Monic) : |lam x| = 1 := by rw [lam_fac hx,abs_pow]; simp

theorem lam_sq (hx : x.Monic) : lam x * lam x = 1 := by
  rw [← pow_two,← sq_abs,lam_abs hx,one_pow]

theorem mu_sf (x : R) : mu x = if Squarefree x then lam x else 0 := by
  unfold mu lam
  split_ifs <;> simp_all

theorem weight_le (t : Bool) (x : R) : |wt t x| ≤ 1 := by
  unfold wt mu lam
  split_ifs <;> simp

theorem mu_le (x : R) : |mu x| ≤ 1 := weight_le false x

theorem primes_card (hx : Squarefree x) :
    (FqtBezoutUnitsAndProgressionAvgAux.primes x).card = (normalizedFactors x).card := by
  rw [← Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors hx.ne_zero).mp hx)]
  congr 1
  ext p
  rw [FqtBezoutUnitsAndProgressionAvgAux.mem_primes_iff hx.ne_zero,Multiset.mem_toFinset,
    Polynomial.mem_normalizedFactors_iff hx.ne_zero,and_left_comm]

theorem mu_int (hx : x.Monic) : mu x = (FqtPellet.mu x : ℝ) := by
  rw [mu_sf,FqtPellet.mu]
  by_cases h : Squarefree x
  · rw [ite_eq_left h, ite_eq_left h, lam_fac hx,primes_card h]
    push_cast
    rfl
  · rw [ite_eq_right h, ite_eq_right h,Int.cast_zero]

theorem odd_three : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; decide

theorem chi_eq (t : ZMod 3) : quadraticChar (ZMod 3) t = chi t := by
  by_cases h : t = 0
  · rw [h,quadraticChar_zero,chi_zero]
  refine FqtPellet.char_int odd_three h (by rw [pow_two,chi_sq h]) ?_
  rw [ZMod.card]
  clear h
  revert t
  decide

theorem Jcube (hy : y ≠ 0) (x : R) : Jc (x^3) y = Jc x y := by
  rw [show x^3 = x*x*x by ring,J_mul_left hy,J_mul_left hy]
  exact (by decide : ∀ a : ZMod 3, chi a * chi a * chi a = chi a) _

def pelletCoeff (A Y : R) : ℤ :=
  (-1:ℤ)^A.natDegree * chi (FqtPellet.eps (ZMod 3) A.natDegree) * rho A Y

theorem pellet_G (hp : (G p).Monic) (hy : p.2 ≠ 0) :
    mu (G p) = ((pelletCoeff (G p) p.2 * Jc p.1 p.2 : ℤ) : ℝ) := by
  have hj : chi ((G p).resultant (p.2^3)) = Jc (p.2^3) (G p) := by
    rw [Jc,nm_eq_self hp]
  have hk : Jc (G p) p.2 = Jc p.1 p.2 := by
    rw [show G p = p.1^3 + p.2 * (X*p.2^2) by unfold G; ring, J_add_mul hy,Jcube hy]
  rw [mu_int hp,FqtPellet.pellet odd_three _ hp,chi_eq,FqtPellet.discr_res hp,deriv_G,
    chi_mul,hj,Jcube hp.ne_zero,J_recip hy hp.ne_zero,hk,pelletCoeff]
  simp only [mul_assoc]

def basisCoeff (f : FlatThree.Frame) (Y y : R) : ℤ :=
  if f.u.2 = 0 then Jc f.u.1 Y else
    Jc f.u.1 f.u.2 * rho Y f.u.2 * rho y (Y*f.u.2) * rho (-1) Y

theorem triangular (h : f.u.2 = 0) (hy : f.y p ≠ 0) :
    Jc p.1 p.2 = Jc f.u.1 p.2 * Jc (f.x p) (f.y p) := by
  have hu : f.u.1*f.t.2 = 1 := by
    simpa [area,h] using f.unit
  have he : f.y p = f.u.1*p.2 := by simp [Frame.y,area,h]
  rw [he] at hy
  have hn := left_ne_zero_of_mul hy
  have hp := right_ne_zero_of_mul hy
  have hz := congrArg natDegree hu
  rw [natDegree_mul hn (right_ne_zero_of_mul (show f.u.1*f.t.2 ≠ 0 by rw [hu]; exact one_ne_zero)),
    natDegree_one] at hz
  have hi : Jc (f.x p) f.u.1 = 1 := jac_deg0 hn ((nm_natDegree hn).trans (by omega))
  have hl : p.1 = f.u.1 * f.x p + p.2*(f.u.1*f.t.1) := by
    have he' := congrArg Prod.fst (f.expand p)
    change f.x p*f.u.1 + f.y p*f.t.1 = p.1 at he'
    rw [he] at he'
    linear_combination -he'
  conv_lhs => rw [hl]
  rw [J_add_mul hp,J_mul_left hp,he,J_mul_right hn hp,hi,one_mul]

theorem rotate (f : FlatThree.Frame) (hy : f.y p ≠ 0) (hY : p.2 ≠ 0) :
    Jc p.1 p.2 = basisCoeff f p.2 (f.y p) * Jc (f.x p) (f.y p) := by
  unfold basisCoeff
  split
  · exact triangular ‹_› hy
  rename_i h
  have h₁ := congrArg Prod.fst (f.expand p)
  have h₂ := congrArg Prod.snd (f.expand p)
  change f.x p*f.u.1 + f.y p*f.t.1 = p.1 at h₁
  change f.x p*f.u.2 + f.y p*f.t.2 = p.2 at h₂
  rw [mul_comm (f.x p),mul_comm (f.y p)] at h₁ h₂
  have hh := sl2_main _ f.u.1 f.u.2 f.t.1 f.t.2 (f.x p) (f.y p) rfl f.unit h hy
    (by rw [h₂]; exact hY)
  rw [h₁,h₂] at hh
  rw [hh]
  ring

def coeffSign (f : FlatThree.Frame) (p : Pt) : ℝ :=
  ((pelletCoeff (G p) p.2 * basisCoeff f p.2 (f.y p) : ℤ) : ℝ)

theorem mu_sign (f : FlatThree.Frame) (hp : (G p).Monic) (hy : f.y p ≠ 0) (hY : p.2 ≠ 0) :
    mu (G p) = coeffSign f p * (Jc (f.x p) (f.y p) : ℝ) := by
  rw [pellet_G hp hY,rotate f hy hY,coeffSign,← Int.cast_mul,mul_assoc]

theorem chi_small (a : ZMod 3) : |chi a| ≤ 1 := by revert a; decide

theorem int_small {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by rw [one_mul]; exact hb)

theorem rho_small (a b : R) : |rho a b| ≤ 1 := by
  unfold rho
  refine int_small (int_small ?_ ?_) ?_ <;> rw [abs_pow]
  · simp
  · exact pow_le_one₀ (abs_nonneg _) (chi_small _)
  · exact pow_le_one₀ (abs_nonneg _) (chi_small _)

theorem coeff_small (f : FlatThree.Frame) (p : Pt) : |coeffSign f p| ≤ 1 := by
  suffices |pelletCoeff (G p) p.2 * basisCoeff f p.2 (f.y p)| ≤ 1 by
    unfold coeffSign
    exact_mod_cast this
  refine int_small (int_small (int_small ?_ (chi_small _)) (rho_small _ _)) ?_
  · rw [abs_pow]; simp
  · unfold basisCoeff
    split
    · exact chi_small _
    exact int_small (int_small (int_small (chi_small _) (rho_small _ _)) (rho_small _ _))
      (rho_small _ _)

def sameTop (a b : R) : Prop :=
  a.natDegree = b.natDegree ∧ a.leadingCoeff = b.leadingCoeff

theorem sameTop.symm (h : sameTop a b) : sameTop b a := ⟨h.1.symm,h.2.symm⟩
theorem sameTop.trans (h : sameTop a b) (h' : sameTop b x) : sameTop a x :=
  ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem sameTop.cancel (h : sameTop (x*a) (x*b)) (hx : x ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) : sameTop a b := by
  obtain ⟨hn,hc⟩ := h
  rw [natDegree_mul hx ha,natDegree_mul hx hb] at hn
  rw [leadingCoeff_mul,leadingCoeff_mul] at hc
  exact ⟨Nat.add_left_cancel hn,mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hx) hc⟩

theorem sameTop.rho_left (h : sameTop a b) (x : R) : rho a x = rho b x := by
  rw [rho,rho,h.1,h.2]

theorem sameTop.rho_right (h : sameTop a b) (x : R) : rho x a = rho x b := by
  rw [rho,rho,h.1,h.2]

theorem basis_eq (h : sameTop p.2 q.2) (hp : p.2 ≠ 0) (hq : q.2 ≠ 0) (hy : f.y p = f.y q) :
    basisCoeff f p.2 (f.y p) = basisCoeff f q.2 (f.y q) := by
  unfold basisCoeff
  rw [hy]
  split
  · rename_i he
    have hu : f.u.1 ≠ 0 := by
      intro hz
      exact f.un (Prod.ext hz he)
    have hh : p.2 = q.2 := mul_left_cancel₀ hu (by simpa [Frame.y,area,he] using hy)
    rw [hh]
  · rename_i he
    have hh : sameTop (p.2*f.u.2) (q.2*f.u.2) := by
      unfold sameTop
      rw [natDegree_mul hp he,natDegree_mul hq he,leadingCoeff_mul,leadingCoeff_mul,h.1,h.2]
      exact ⟨rfl,rfl⟩
    rw [h.rho_left, hh.rho_right,h.rho_right]

theorem coeff_eq (h : sameTop p.2 q.2) (hp : p.2 ≠ 0) (hq : q.2 ≠ 0) (hy : f.y p = f.y q)
    (hg : sameTop (G p) (G q)) : coeffSign f p = coeffSign f q := by
  rw [coeffSign,coeffSign,basis_eq h hp hq hy,pelletCoeff,pelletCoeff,hg.1,
    hg.rho_left,h.rho_right]

theorem stable_shift (hu : ¬unstable H f p) (hy : f.y p ≠ 0) (hb : b ∈ V H) :
    (p + scale b f.w).2 ≠ 0 ∧ sameTop (p + scale b f.w).2 p.2 := by
  change p.2 + b*f.w.2 ≠ 0 ∧ sameTop (p.2 + b*f.w.2) p.2
  by_cases he : f.u.2 = 0
  · have hz : f.w.2 = 0 := by simp [Frame.w,scale,he]
    rw [hz,mul_zero,add_zero]
    exact ⟨fun h => hy (by simp [Frame.y,area,he,h]),rfl,rfl⟩
  have h₂ := fun hh => hu ⟨he,hh⟩
  have hn : p.2 ≠ 0 := fun h => h₂ (vIff.mpr (.inl h))
  have hd : f.w.2.natDegree+H ≤ p.2.natDegree :=
    le_of_not_gt fun h => h₂ (vIff.mpr (.inr h))
  have hv := vMul (x := f.w.2) le_rfl hb hd
  rw [mul_comm] at hv
  rcases vIff.mp hv with hh|hh
  · rw [hh,add_zero]; exact ⟨hn,rfl,rfl⟩
  have hc := leadingCoeff_add_of_degree_lt (degree_lt_degree hh)
  rw [add_comm] at hc
  exact ⟨leadingCoeff_ne_zero.mp (hc.symm ▸ leadingCoeff_ne_zero.mpr hn),
    natDegree_add_eq_left_of_natDegree_lt hh,hc⟩

end FlatThree
