import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure04

section
/- The determinant sum is grouped by the monic content of one coordinate.
   This argument uses the complete orthogonality and polynomial characters
   of the DswFourMarginReflectionRectangle library. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine

namespace FruitG1Affine.Selberg

noncomputable section
variable {F : Type*} [Field F]

def rep {M : F[X]} (hm : M.Monic) (t : F[X]) : V F M.natDegree :=
  ⟨t %ₘ M, mem_degreeLT.mpr (by
    rw [← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt t hm)⟩

theorem rep_mod {M : F[X]} (hm : M.Monic) (t : F[X]) : M ∣ (rep hm t).val - t :=
  dvd_modByMonic_sub t M

theorem rep_eq {M : F[X]} (hm : M.Monic) (v : V F M.natDegree) :
    rep hm v.val = v := by
  apply Subtype.ext
  exact (modByMonic_eq_self_iff hm).mpr (by
    rw [degree_eq_natDegree hm.ne_zero]
    exact mem_degreeLT.mp v.property)

theorem eq_of_mod {M : F[X]} (hm : M.Monic) {v w : V F M.natDegree}
    (h : M ∣ v.val - w.val) : v = w := by
  calc
    v = rep hm v.val := (rep_eq hm v).symm
    _ = rep hm w.val := Subtype.ext (modByMonic_eq_of_dvd_sub hm h)
    _ = w := rep_eq hm w

theorem char_scale (ψ : AddChar F ℂ) {D R : F[X]} (hd : D.Monic) (hr : R.Monic)
    (z : F[X]) : residueChar F ψ (D*R) (D*z) = residueChar F ψ R z := by
  by_cases h : R.natDegree = 0
  · have he := Polynomial.eq_one_of_monic_natDegree_zero hr h
    subst R
    rw [mul_one]
    exact (residueChar_eq_of_dvd_sub ψ hd
      (by simpa using dvd_mul_right D z : D ∣ D*z-0)).trans
      ((residueChar_zero ψ D).trans ((residueChar_zero ψ 1).symm.trans
        (residueChar_eq_of_dvd_sub ψ monic_one (one_dvd (0-z)))))
  · exact congrArg ψ (residueCoeff_mul_left hd hr (Nat.pos_of_ne_zero h) z)

theorem sum_lifts [Fintype F] {D R : F[X]} (hd : D.Monic) (hr : R.Monic)
    (z : F[X]) (f : F[X] → ℂ) (hf : ∀ {u v : F[X]}, D*R ∣ u-v → f u = f v) :
    (∑ x : V F (D*R).natDegree, if R ∣ x.val-z then f x.val else 0) =
      ∑ u : V F D.natDegree, f (z+R*u.val) := by
  rw [← Finset.sum_filter]
  symm
  let lift := fun u : V F D.natDegree => rep (hd.mul hr) (z+R*u.val)
  have hmod (u : V F D.natDegree) : D*R ∣ (lift u).val - (z+R*u.val) :=
    rep_mod _ _
  refine sum_bij (fun u _ => lift u) ?_ ?_ ?_ ?_
  · intro u _
    have hu := (dvd_mul_left R D).trans (hmod u)
    exact mem_filter.mpr ⟨mem_univ _, by
      simpa only [sub_add_eq_sub_sub, sub_add_cancel] using dvd_add hu (dvd_mul_right R u.val)⟩
  · intro u _ v _ huv
    have hv := hmod v
    rw [← huv] at hv
    have h := dvd_sub hv (hmod u)
    rw [sub_sub_sub_cancel_left, add_sub_add_left_eq_sub, ← mul_sub, mul_comm D R] at h
    exact eq_of_mod hd ((mul_dvd_mul_iff_left hr.ne_zero).mp h)
  · intro x hx
    obtain ⟨t, ht⟩ := (mem_filter.mp hx).2
    refine ⟨rep hd t, mem_univ _, eq_of_mod (hd.mul hr) ?_⟩
    have hdiv : D*R ∣ z+R*(rep hd t).val-x.val := by
      rw [show z+R*(rep hd t).val-x.val = R*((rep hd t).val-t) by linear_combination -ht,
        mul_comm D R]
      exact mul_dvd_mul_left R (rep_mod hd t)
    simpa only [sub_add_sub_cancel] using dvd_add (hmod (rep hd t)) hdiv
  · intro u _
    exact (hf (hmod u)).symm

theorem sum_character_lifts [Fintype F] {D R : F[X]} (hd : D.Monic) (hr : R.Monic)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (z a b : F[X]) :
    (∑ x : V F (D*R).natDegree, if R ∣ x.val-z then residueChar F ψ (D*R) (a*x.val+b) else 0) =
      if D ∣ a then (Fintype.card F : ℂ)^D.natDegree * residueChar F ψ (D*R) (a*z+b)
      else 0 := by
  rw [sum_lifts hd hr z (fun u => residueChar F ψ (D*R) (a*u+b))]
  · have hsplit (u : F[X]) :
        residueChar F ψ (D*R) (a*(z+R*u)+b) =
          residueChar F ψ D (u*a) * residueChar F ψ (D*R) (a*z+b) := by
      rw [show a*(z+R*u)+b = R*(u*a)+(a*z+b) by ring, residueChar_add]
      congr 1
      rw [mul_comm D R, char_scale ψ hr hd]
    simp_rw [hsplit]
    rw [← sum_mul, sum_V_residueChar_eq_ite ψ hψ ⟨hd,rfl⟩, ite_mul, zero_mul]
  · intro u v h
    apply residueChar_eq_of_dvd_sub ψ (hd.mul hr)
    simpa only [add_sub_add_right_eq_sub, mul_sub] using dvd_mul_of_dvd_right h a

def content (M y : F[X]) : F[X] := normalize (EuclideanDomain.gcd y M)

lemma content_spec {M : F[X]} (hm : M.Monic) (y : F[X]) :
    content M y ∈ monicDivisors M ∧ content M y ∣ y ∧
    ∃ u v : F[X], content M y = u*y+v*M := by
  let g := EuclideanDomain.gcd y M
  have hg : g ∣ M := EuclideanDomain.gcd_dvd_right y M
  have hg0 : g ≠ 0 := fun h => hm.ne_zero (zero_dvd_iff.mp (h ▸ hg))
  have ha : Associated (content M y) g := normalize_associated g
  refine ⟨(mem_monicDivisors_iff hm.ne_zero).mpr
    ⟨Polynomial.monic_normalize hg0, ha.dvd_iff_dvd_left.mpr hg⟩,
    ha.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left y M), ?_⟩
  obtain ⟨s, h⟩ := ha.symm.dvd
  refine ⟨EuclideanDomain.gcdA y M*s, EuclideanDomain.gcdB y M*s, ?_⟩
  rw [h, show g = _ from EuclideanDomain.gcd_eq_gcd_ab y M]
  ring

lemma content_eq {D R : F[X]} (hd : D.Monic) (hr : R.Monic) {x : F[X]}
    (hc : IsCoprime x R) : content (D*R) (D*x) = D := by
  obtain ⟨hf, hdx, _⟩ := content_spec (hd.mul hr) (D*x)
  obtain ⟨hfm, hfR⟩ := (mem_monicDivisors_iff (hd.mul hr).ne_zero).mp hf
  apply Polynomial.eq_of_monic_of_associated hfm hd
  apply associated_of_dvd_dvd
  · obtain ⟨u,v,h⟩ := hc
    have hs := dvd_add (dvd_mul_of_dvd_right hdx u) (dvd_mul_of_dvd_right hfR v)
    rwa [show u*(D*x)+v*(D*R) = D by linear_combination D * h] at hs
  · exact (normalize_associated _).dvd_iff_dvd_right.mpr
      (EuclideanDomain.dvd_gcd (dvd_mul_right D x) (dvd_mul_right D R))

lemma split_content {D R : F[X]} (hd : D.Monic) (hr : R.Monic)
    (w : V F (D*R).natDegree) (h : content (D*R) w.val = D) :
    ∃ x : V F R.natDegree, IsCoprime x.val R ∧ D*x.val = w.val := by
  obtain ⟨_,hw,u,v,huv⟩ := content_spec (hd.mul hr) w.val
  rw [h] at hw huv
  obtain ⟨x,hx⟩ := hw
  have hxdeg : x ∈ V F R.natDegree := by
    apply mem_degreeLT.mpr
    have hdeg := mem_degreeLT.mp w.property
    rw [hx, degree_mul, ← degree_eq_natDegree (hd.mul hr).ne_zero, degree_mul] at hdeg
    rw [← degree_eq_natDegree hr.ne_zero]
    exact lt_of_add_lt_add_left hdeg
  refine ⟨⟨x,hxdeg⟩, ⟨u,v,?_⟩, hx.symm⟩
  apply mul_left_cancel₀ hd.ne_zero
  change D*(u*x+v*R) = D*1
  rw [hx] at huv
  linear_combination -huv

lemma mul_mem {D R : F[X]} (hd : D.Monic) (hr : R.Monic) (x : V F R.natDegree) :
    D*x.val ∈ V F (D*R).natDegree := by
  rw [mem_degreeLT, ← degree_eq_natDegree (hd.mul hr).ne_zero, degree_mul, degree_mul]
  exact WithBot.add_lt_add_left (degree_ne_bot.mpr hd.ne_zero)
    ((mem_degreeLT.mp x.property).trans_eq (degree_eq_natDegree hr.ne_zero).symm)

theorem sum_by_content [Fintype F] {M : F[X]} (hm : M.Monic) (f : F[X] → ℂ) :
    (∑ y : V F M.natDegree, f y.val) =
      ∑ D ∈ monicDivisors M,
        ∑ x ∈ (univ : Finset (V F (M/D).natDegree)).filter (fun x => IsCoprime x.val (M/D)),
          f (D*x.val) := by
  have hmap : ∀ y ∈ (univ : Finset (V F M.natDegree)), content M y.val ∈ monicDivisors M :=
    fun y _ => (content_spec hm y.val).1
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun D hD => ?_
  have hd := ((mem_monicDivisors_iff hm.ne_zero).mp hD).1
  obtain ⟨hr, he, _⟩ := div_monic_of_mem_monicDivisors hm hD
  generalize M/D = R at hr he ⊢
  subst M
  symm
  refine sum_bij (fun x _ => (⟨D*x.val, mul_mem hd hr x⟩ : V F (D*R).natDegree)) ?_ ?_ ?_ ?_
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,content_eq hd hr (mem_filter.mp hx).2⟩
  · intro x _ y _ he
    exact Subtype.ext (mul_left_cancel₀ hd.ne_zero (congrArg Subtype.val he))
  · intro w hw
    obtain ⟨x,hc,he⟩ := split_content hd hr w (mem_filter.mp hw).2
    exact ⟨x, mem_filter.mpr ⟨mem_univ _,hc⟩, Subtype.ext he⟩
  · exact fun _ _ => rfl

end
end FruitG1Affine.Selberg
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure

noncomputable section
namespace FruitG1Affine.Selberg
variable {F : Type*} [Field F]

lemma solve_linear {R u : F[X]} (hu : IsCoprime u R) (x H : F[X]) :
    R ∣ x*u-H ↔ R ∣ x-H*polyModInv R u := by
  have hh := dvd_mul_of_dvd_right (dvd_mul_polyModInv_sub_one hu) H
  have eq : x*u-H = u*(x-H*polyModInv R u) + H*(u*polyModInv R u-1) := by ring
  rw [eq, dvd_add_left hh]
  exact ⟨hu.symm.dvd_of_dvd_mul_left, fun hx => dvd_mul_of_dvd_right hx u⟩

variable [Fintype F]

def determinant (ψ : AddChar F ℂ) (M H a b : F[X]) : ℂ :=
  ∑ y : V F M.natDegree, ∑ x : V F M.natDegree,
    if M ∣ x.val*y.val-H then residueChar F ψ M (a*x.val+b*y.val) else 0

lemma determinant_swap (ψ : AddChar F ℂ) (M H a b : F[X]) :
    determinant ψ M H a b = determinant ψ M H b a := by
  unfold determinant
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_comm x.val y.val, add_comm (a*x.val)]

lemma inner_lift {D R u : F[X]} (hd : D.Monic) (hr : R.Monic) (hu : IsCoprime u R)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (H a b : F[X]) :
    (∑ x : V F (D*R).natDegree,
      if D*R ∣ x.val*(D*u)-H then residueChar F ψ (D*R) (a*x.val+b*(D*u)) else 0) =
      if D ∣ H ∧ D ∣ a then (Fintype.card F:ℂ)^D.natDegree *
        residueChar F ψ R (b*u+(a/D*(H/D))*polyModInv R u)
      else 0 := by
  by_cases hh : D ∣ H
  · have heq (x : F[X]) : D*R ∣ x*(D*u)-H ↔ R ∣ x-(H/D)*polyModInv R u := by
      have e : x*(D*u)-H = D*(x*u-H/D) := by
        rw [mul_sub, EuclideanDomain.mul_div_cancel' hd.ne_zero hh]
        ring
      rw [e, mul_dvd_mul_iff_left hd.ne_zero, solve_linear hu]
    simp_rw [heq]
    rw [sum_character_lifts hd hr hψ]
    by_cases ha : D ∣ a
    · rw [ite_eq_left ha, ite_eq_left (And.intro hh ha)]
      congr 1
      rw [show a*(H/D*polyModInv R u)+b*(D*u) =
          D*(b*u+(a/D*(H/D))*polyModInv R u) by
            rw [mul_add, ← mul_assoc D (a/D*(H/D)), ← mul_assoc D (a/D),
              EuclideanDomain.mul_div_cancel' hd.ne_zero ha]
            ring, char_scale ψ hd hr]
    · simp only [ha, and_false, ite_false]
  · rw [ite_eq_right (fun h => hh h.1)]
    refine sum_eq_zero fun x _ => ite_eq_right fun hx => hh ?_
    have hx' := (dvd_mul_right D R).trans hx
    exact (dvd_sub_right (dvd_mul_of_dvd_right (dvd_mul_right D u) x.val)).mp hx'

theorem determinant_expand {M : F[X]} (hm : M.Monic) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (H a b : F[X]) :
    determinant ψ M H a b =
      ∑ D ∈ (monicDivisors M).filter (fun D => D ∣ H ∧ D ∣ a),
        (Fintype.card F:ℂ)^D.natDegree * polyKloostermanSum ψ (M/D) b ((a/D)*(H/D)) := by
  unfold determinant
  rw [sum_by_content hm (fun y => ∑ x : V F M.natDegree,
    if M ∣ x.val*y-H then residueChar F ψ M (a*x.val+b*y) else 0), sum_filter]
  refine sum_congr rfl fun D hD => ?_
  have hd := ((mem_monicDivisors_iff hm.ne_zero).mp hD).1
  obtain ⟨hr,he,_⟩ := div_monic_of_mem_monicDivisors hm hD
  generalize M/D = R at hr he ⊢
  subst M
  unfold polyKloostermanSum
  rw [mul_sum, ite_sum_zero]
  exact sum_congr rfl fun x hx => inner_lift hd hr (mem_filter.mp hx).2 hψ H a b

lemma determinant_one {M : F[X]} (hm : M.Monic) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (H b : F[X]) : determinant ψ M H 1 b = polyKloostermanSum ψ M b H := by
  have hs : (monicDivisors M).filter (fun D => D ∣ H ∧ D ∣ 1) = {1} := by
    ext D
    rw [mem_filter, mem_monicDivisors_iff hm.ne_zero, mem_singleton]
    constructor
    · rintro ⟨⟨hd,_⟩,_,h1⟩
      exact Polynomial.eq_one_of_monic_natDegree_zero hd
        (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h1))
    · rintro rfl
      exact ⟨⟨monic_one, one_dvd _⟩, one_dvd _, one_dvd _⟩
  rw [determinant_expand hm hψ, hs, sum_singleton]
  simp

theorem symmetric {M : F[X]} (hm : M.Monic) {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) (a b : F[X]) : polyKloostermanSum ψ M a b = polyKloostermanSum ψ M b a := by
  have h (x y : F[X]) :
      determinant ψ M 1 y x = polyKloostermanSum ψ M x y := by
    have hs : (monicDivisors M).filter (fun D => D ∣ 1 ∧ D ∣ y) = {1} := by
      ext D
      rw [mem_filter, mem_monicDivisors_iff hm.ne_zero, mem_singleton]
      constructor
      · rintro ⟨⟨hd,_⟩,h1,_⟩
        exact Polynomial.eq_one_of_monic_natDegree_zero hd
          (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h1))
      · rintro rfl
        exact ⟨⟨monic_one, one_dvd _⟩, one_dvd _, one_dvd _⟩
    rw [determinant_expand hm hψ, hs, sum_singleton]
    simp
  rw [← h, determinant_swap, h]

theorem identity {M : F[X]} (hm : M.Monic) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a b : F[X]) :
    polyKloostermanSum ψ M a b =
      ∑ D ∈ (monicDivisors M).filter (fun D => D ∣ a ∧ D ∣ b),
        (Fintype.card F:ℂ)^D.natDegree * polyKloostermanSum ψ (M/D) ((a/D)*(b/D)) 1 := by
  rw [symmetric hm hψ a b, ← determinant_one hm hψ, determinant_swap, determinant_expand hm hψ]
  refine sum_congr rfl fun D hD => ?_
  have hr := (div_monic_of_mem_monicDivisors hm (mem_filter.mp hD).1).1
  rw [symmetric hr hψ 1, mul_comm (b/D)]

end FruitG1Affine.Selberg
end
end
