import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Pellet

/-
SPDX-License-Identifier: Apache-2.0
Removing the common factor of two coordinates and separating a squarefree modulus.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace FlatThree

variable {f : FlatThree.Frame} {p q : Pt} {x y z a b l u v g : R} {k : ℕ}

theorem monic_eq (ha : a.Monic) (hb : b.Monic) (h : a ∣ b) (h' : b ∣ a) : a = b :=
  eq_of_monic_of_associated ha hb (associated_of_dvd_dvd h h')

def part (l : R) (p : Pt) : Pt := (p.1/l,p.2/l)

theorem part_eq (hl : l ≠ 0) (h : l ∣ common p) : scale l (part l p) = p :=
  Prod.ext (EuclideanDomain.mul_div_cancel' hl (h.trans (gcd_dvd_left _ _)))
    (EuclideanDomain.mul_div_cancel' hl (h.trans (gcd_dvd_right _ _)))

theorem part_G (hl : l ≠ 0) (h : l ∣ common p) : l^3 * G (part l p) = G p := by
  rw [← G_scale,part_eq hl h]

theorem part_monic (hp : (G p).Monic) (hl : l.Monic) (h : l ∣ common p) :
    (G (part l p)).Monic :=
  (hl.pow 3).of_mul_monic_left (by rw [part_G hl.ne_zero h]; exact hp)

theorem part_coords (f : FlatThree.Frame) (hl : l ≠ 0) (h : l ∣ common p) :
    l*f.x (part l p) = f.x p ∧ l*f.y (part l p) = f.y p := by
  unfold Frame.x Frame.y
  rw [← area_sc,← area_scale,part_eq hl h]
  exact ⟨rfl,rfl⟩

theorem common_coord (f : FlatThree.Frame) (p : Pt) (l : R) :
    l ∣ common p ↔ l ∣ f.x p ∧ l ∣ f.y p := by
  constructor
  · intro h
    have h₁ := h.trans (gcd_dvd_left _ _)
    have h₂ := h.trans (gcd_dvd_right _ _)
    exact ⟨dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _),
      dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₁ _)⟩
  rintro ⟨hx,hy⟩
  conv_rhs => rw [← f.expand p]
  exact dvd_gcd (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _))
    (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _))

theorem part_unique (hp : p ≠ 0) (hl : l.Monic) (h : l ∣ common p)
    (hs : Squarefree (G (part l p))) : l = common p := by
  obtain ⟨a,b,hab⟩ := (G_sf _).mp hs
  have e₁ : l * (part l p).1 = p.1 := congrArg Prod.fst (part_eq hl.ne_zero h)
  have e₂ : l * (part l p).2 = p.2 := congrArg Prod.snd (part_eq hl.ne_zero h)
  have he : l = a*p.1 + b*p.2 := by
    linear_combination -l * hab + a * e₁ + b * e₂
  refine monic_eq hl (common_mon hp) h ?_
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _) (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)

theorem lam_common (hp : (G p).Monic) (hn : p ≠ 0) :
    lam (G p) = lam (common p) * mu (G (part (common p) p)) := by
  have hm := common_mon hn
  have hh := part_monic hp hm (dvd_refl _)
  have hs : Squarefree (G (part (common p) p)) :=
    (G_sf _).mpr (isCoprime_div_gcd_div_gcd_of_gcd_ne_zero (common_ne hn))
  rw [mu_sf,ite_eq_left hs]
  conv_lhs => rw [← part_G hm.ne_zero (dvd_refl _)]
  rw [lam_mul (hm.pow 3) hh,show common p ^ 3 = common p * common p * common p by ring,
    lam_mul (hm.mul hm) hm,lam_mul hm hm,lam_sq hm,one_mul]

def branch (f : FlatThree.Frame) (p : Pt) (l : R) : ℝ :=
  if l ∣ f.x p then mu (G (part l p)) else 0

theorem branch_le (f : FlatThree.Frame) (p : Pt) (l : R) : |branch f p l| ≤ 1 := by
  unfold branch
  split
  · exact mu_le _
  simp

theorem branch_one (f : FlatThree.Frame) (p : Pt) : branch f p 1 = mu (G p) := by
  simp [branch,part]

theorem lam_sum (f : FlatThree.Frame) (hp : (G p).Monic) (hy : f.y p ≠ 0) :
    lam (G p) = ∑ l ∈ divs (f.y p), lam l * branch f p l := by
  have hn : p ≠ 0 := by intro h; exact hy (by simp [Frame.y,area,h])
  obtain ⟨hx,hd⟩ := (common_coord f p _).mp (dvd_refl _)
  have hc := (div_mem hy).mpr ⟨common_mon hn,hd⟩
  rw [sum_eq_single_of_mem _ hc,branch,ite_eq_left hx]
  · exact lam_common hp hn
  intro l hl hne
  obtain ⟨hm,hl'⟩ := (div_mem hy).mp hl
  unfold branch
  split
  · rename_i hh
    have h := (common_coord f p l).mpr ⟨hh,hl'⟩
    rw [mu_sf, ite_eq_right (fun hs => hne (part_unique hn hm h hs)),mul_zero]
  rw [mul_zero]

/-- The largest square divisor suffices. This does not require
multiplicity arithmetic or a characteristic assumption. -/
theorem square_part (hy : y ≠ 0) : ∃ s v : R, s.Monic ∧ Squarefree v ∧ y = s^2*v := by
  let T := (divs y).filter fun s => s^2 ∣ y
  have h₁ : (1:R) ∈ T :=
    mem_filter.mpr ⟨(div_mem hy).mpr ⟨monic_one,one_dvd _⟩,by simp⟩
  obtain ⟨s,hs,hmax⟩ := T.exists_max_image natDegree ⟨1,h₁⟩
  have hm := ((div_mem hy).mp (mem_filter.mp hs).1).1
  obtain ⟨v,hv⟩ := (mem_filter.mp hs).2
  refine ⟨s,v,hm,?_,hv⟩
  intro d hd
  have hn : v ≠ 0 := right_ne_zero_of_mul (hv ▸ hy : s^2*v ≠ 0)
  have hdn := left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero hn hd)
  have hdm := monic_normalize hdn
  have hh : (s*normalize d)^2 ∣ y := by
    rw [hv,mul_pow]
    exact mul_dvd_mul_left _ ((pow_dvd_pow_of_dvd (normalize_dvd_iff.mpr (dvd_refl d)) 2).trans
      (by rw [pow_two]; exact hd))
  have hh' := hmax _ (mem_filter.mpr ⟨(div_mem hy).mpr
    ⟨hm.mul hdm,(dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hh⟩,hh⟩)
  rw [natDegree_mul hm.ne_zero hdm.ne_zero] at hh'
  exact isUnit_of_dvd_one (normalize_dvd_iff.mp (by
    rw [eq_one_of_monic_natDegree_zero hdm (by omega)]))

theorem strip_coprime (hv : Squarefree v) (ha : a ≠ 0) :
    ∃ Q c : R, Q.Monic ∧ Squarefree Q ∧ IsCoprime Q a ∧
      IsCoprime Q c ∧ c.natDegree ≤ a.natDegree ∧ v = Q*c := by
  let d := GCDMonoid.gcd v a
  have hd : d ∣ a := gcd_dvd_right _ _
  obtain ⟨q,hq⟩ : d ∣ v := gcd_dvd_left _ _
  have hn : d*q ≠ 0 := hq ▸ hv.ne_zero
  have hq' := right_ne_zero_of_mul hn
  have hqc := (squarefree_mul_iff.mp (show Squarefree (d*q) from hq ▸ hv)).1
  have hcop : IsCoprime (normalize q) a := by
    apply isCoprime_of_prime_dvd (fun h => ha h.2)
    intro P hP h₁ h₂
    have he := dvd_normalize_iff.mp h₁
    have hdv : P ∣ v := he.trans ⟨d,by rw [hq,mul_comm]⟩
    exact hP.not_isUnit (hqc (dvd_gcd hdv h₂) he)
  have hm := monic_normalize hq'
  have hqv : normalize q ∣ v := normalize_dvd_iff.mpr ⟨d,by rw [hq,mul_comm]⟩
  obtain ⟨c,hc⟩ := hqv
  have hsf := squarefree_mul_iff.mp (show Squarefree (normalize q*c) from hc ▸ hv)
  refine ⟨normalize q,c,hm,hsf.2.1,hcop,hsf.1.isCoprime,?_,hc⟩
  have he := congrArg natDegree (hc.symm.trans hq)
  rw [natDegree_mul hm.ne_zero (right_ne_zero_of_mul (hc ▸ hv.ne_zero : normalize q*c ≠ 0)),
    natDegree_normalize,natDegree_mul (left_ne_zero_of_mul hn) hq'] at he
  have := natDegree_le_of_dvd hd ha
  omega

theorem clean_modulus (hy : y ≠ 0) (hl : l ∣ y)
    (hg : g ≠ 0) (hg' : g.natDegree ≤ 16*k) (he : ¬heavy k y) :
    ∃ Q E : R, Q.Monic ∧ Squarefree Q ∧ E ≠ 0 ∧ IsCoprime Q (g*E) ∧
      E.natDegree ≤ 916*k ∧ y = l*(Q*E) := by
  obtain ⟨z,hz⟩ := hl
  have hn : l*z ≠ 0 := hz ▸ hy
  obtain ⟨s,v,hs,hv,hsv⟩ := square_part (right_ne_zero_of_mul hn)
  have hd : s.natDegree < 300*k := lt_of_not_ge fun h =>
    he ⟨s,hs,h,⟨l*v,by rw [hz,hsv]; ring⟩⟩
  obtain ⟨Q,c,hQ,hsq,hgq,hc,hc',hQc⟩ := strip_coprime hv (mul_ne_zero hg hs.ne_zero)
  have hcn : c ≠ 0 := right_ne_zero_of_mul (hQc ▸ hv.ne_zero : Q*c ≠ 0)
  refine ⟨Q,s^2*c,hQ,hsq,mul_ne_zero (pow_ne_zero 2 hs.ne_zero) hcn,
    hgq.of_mul_right_left.mul_right (hgq.of_mul_right_right.pow_right.mul_right hc),?_,?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_pow]
    rw [natDegree_mul hg hs.ne_zero] at hc'
    omega
  · rw [hz,hsv,hQc]; ring

end FlatThree
