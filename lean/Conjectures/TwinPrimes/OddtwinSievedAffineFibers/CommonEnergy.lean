import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Dispersion
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Gram
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Collapse
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final03

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open FruitG1Affine.Selberg FruitG1Affine.Dispersion FruitG1Affine.Collapse

noncomputable section
namespace FruitG1Affine.CommonEnergy

variable {F : Type} [Field F] [Fintype F]

def off (ψ : AddChar F ℂ) (z Y H b : ℕ) (W h : F[X]) {k : ℕ} (C : M F k) : ℂ :=
  ∑ p ∈ modPairs z h, ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
    signs ψ t t' * ∑ ξ : V F b, ∑ U : M F Y,
      Selberg.determinant ψ (p.1.val*p.2.val*W*U.val) h
        (delta p.1.val p.2.val t.val t'.val) (C.val * ξ.val)

def solutions (N B h : F[X]) : Finset (V F N.natDegree) :=
  univ.filter fun A => N ∣ A.val*B-h

def kernel (ψ : AddChar F ℂ) (H : ℕ) (N A : F[X]) : ℂ :=
  ∑ t ∈ frequencies F H, ψ (-(t.val.coeff (H-1))) *
    residueChar F ψ N (t.val*A)

def entry (ψ : AddChar F ℂ) (H : ℕ) (P D B h a : F[X]) : ℂ :=
  ∑ A ∈ (solutions (P*D) B h).filter (fun A => D ∣ A.val-a),
    kernel ψ H (P*D) A.val

variable {P R D N B h A : F[X]} {H z L b : ℕ} {ψ : AddChar F ℂ}

omit [Fintype F] in
lemma coprime_of_solution (hc : IsCoprime P h) (hs : P ∣ A*B-h) :
    IsCoprime B P := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨x,y,he⟩ := hc
  exact ⟨y*A,x-y*k,by linear_combination he + y*hk⟩

/- A difference of solutions is a multiple of D. Cancel D first,
   so no condition on the common divisors of P and D enters. -/
omit [Fintype F] in
lemma unique_lift (hd : D.Monic) (hc : IsCoprime B P)
    {x y : F[X]} (hx : P*D ∣ x*B-h) (hy : P*D ∣ y*B-h)
    (he : D ∣ x-y) : P*D ∣ x-y := by
  obtain ⟨k,hk⟩ := he
  have ht := dvd_sub hx hy
  rw [sub_sub_sub_cancel_right, ← sub_mul, hk, mul_assoc, mul_comm P D,
    mul_dvd_mul_iff_left hd.ne_zero] at ht
  rw [hk,mul_comm P D,mul_dvd_mul_iff_left hd.ne_zero]
  exact hc.symm.dvd_of_dvd_mul_right ht

lemma entry_eq (hp : P.Monic) (hd : D.Monic) (hc : IsCoprime P h)
    (hs : P*D ∣ A*B-h) {a : F[X]} (he : D ∣ A-a)
    (ψ : AddChar F ℂ) (H : ℕ) :
    entry ψ H P D B h a = kernel ψ H (P*D) A := by
  have hm := hp.mul hd
  let x := rep hm A
  have hx : P*D ∣ x.val-A := rep_mod hm A
  have hx' : P*D ∣ x.val*B-h := by
    simpa only [sub_mul, sub_add_sub_cancel] using
      dvd_add (dvd_mul_of_dvd_left hx B) hs
  have hxa : D ∣ x.val-a := by
    simpa only [sub_add_sub_cancel] using dvd_add ((dvd_mul_left D P).trans hx) he
  have hu := coprime_of_solution hc ((dvd_mul_right P D).trans hs)
  unfold entry
  have hxm : x ∈ (solutions (P*D) B h).filter (fun y => D ∣ y.val-a) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx'⟩,hxa⟩
  rw [sum_eq_single_of_mem x hxm]
  · unfold kernel
    refine sum_congr rfl fun t _ => congrArg (ψ (-(t.val.coeff (H-1))) * ·) ?_
    apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hm
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hx _
  · intro y hy hne
    obtain ⟨hy',hya⟩ := mem_filter.mp hy
    exact False.elim (hne (eq_of_mod hm (unique_lift hd hu (mem_filter.mp hy').2 hx'
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub hya hxa))))

lemma entry_zero (hc : IsCoprime P h) (hu : ¬ IsCoprime B P)
    (ψ : AddChar F ℂ) (H : ℕ) (D a : F[X]) :
    entry ψ H P D B h a = 0 := by
  refine sum_eq_zero fun x hx => False.elim (hu (coprime_of_solution (A := x.val) hc ?_))
  exact (dvd_mul_right P D).trans (mem_filter.mp (mem_filter.mp hx).1).2

lemma lift_exists (hp : P.Monic) (hd : D.Monic) (hu : IsCoprime B P)
    {a : F[X]} (ha : D ∣ a*B-h) :
    ∃ x ∈ solutions (P*D) B h, D ∣ x.val-a := by
  obtain ⟨s,hs⟩ := ha
  let k := -s*polyModInv P B
  have hk : P ∣ k*B-(-s) := (solve_linear hu k (-s)).mpr (by unfold k; rw [sub_self]; exact dvd_zero _)
  let r := a+D*k
  have hr : P*D ∣ r*B-h := by
    rw [show r*B-h = D*(k*B-(-s)) by unfold r; linear_combination hs,
      mul_comm P D]
    exact mul_dvd_mul_left D hk
  let x := rep (hp.mul hd) r
  have hx : P*D ∣ x.val-r := rep_mod _ _
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · simpa only [sub_mul,sub_add_sub_cancel] using dvd_add (dvd_mul_of_dvd_left hx B) hr
  · have hr' : D ∣ r-a := by unfold r; rw [add_sub_cancel_left]; exact dvd_mul_right _ _
    simpa only [sub_add_sub_cancel] using dvd_add ((dvd_mul_left D P).trans hx) hr'

lemma sum_change {E : Type} [AddCommMonoid E]
    (hp : P.Monic) (hd : D.Monic) (B : F[X]) (hc : IsCoprime P h ∨ IsCoprime B P)
    (f g : F[X] → E) (h0 : ¬ IsCoprime B P → ∀ a, f a = 0)
    (he : ∀ x a : F[X], P*D ∣ x*B-h → D ∣ x-a → f a = g x) :
    (∑ a ∈ solutions D B h, f a.val) = ∑ x ∈ solutions (P*D) B h, g x.val := by
  by_cases hu : IsCoprime B P
  · symm
    refine sum_bij (fun x _ => rep hd x.val) ?_ ?_ ?_ ?_
    · intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have hs := (dvd_mul_left D P).trans (mem_filter.mp hx).2
      simpa only [sub_mul,sub_add_sub_cancel] using
        dvd_add (dvd_mul_of_dvd_left (rep_mod hd x.val) B) hs
    · intro x hx y hy heq
      have hdv : D ∣ x.val-y.val := by
        have ha := rep_mod hd x.val
        rw [heq] at ha
        simpa only [sub_sub_sub_cancel_left] using dvd_sub (rep_mod hd y.val) ha
      exact eq_of_mod (hp.mul hd)
        (unique_lift hd hu (mem_filter.mp hx).2 (mem_filter.mp hy).2 hdv)
    · intro a ha
      obtain ⟨x,hx,hxa⟩ := lift_exists hp hd hu (mem_filter.mp ha).2
      refine ⟨x,hx,eq_of_mod hd ?_⟩
      simpa only [sub_add_sub_cancel] using dvd_add (rep_mod hd x.val) hxa
    · intro x hx
      exact (he _ _ (mem_filter.mp hx).2 (dvd_sub_comm.mp (rep_mod hd x.val))).symm
  · refine Eq.trans (b := (0:E)) (sum_eq_zero fun a _ => h0 hu a.val) ?_
    symm
    exact sum_eq_zero fun x hx => False.elim
      (hu (coprime_of_solution (hc.resolve_right hu) ((dvd_mul_right P D).trans (mem_filter.mp hx).2)))

lemma entry_column (hp : P.Monic) (hd : D.Monic) (hc : IsCoprime P h)
    (hu : IsCoprime B D) (ψ : AddChar F ℂ) (H : ℕ) :
    entry ψ H P D B h (rep hd (h*polyModInv D B)).val =
      column ψ H h (P*D) B := by
  by_cases hb : IsCoprime B P
  · have hboth := hb.mul_right hu
    have hs : P*D ∣ h*polyModInv (P*D) B*B-h :=
      (solve_linear hboth _ _).mpr (by rw [sub_self]; exact dvd_zero _)
    have hdv : D ∣ h*polyModInv (P*D) B-(rep hd (h*polyModInv D B)).val := by
      have h1 := dvd_mul_of_dvd_right (inv_descent (dvd_mul_left D P) hboth) h
      rw [mul_sub] at h1
      simpa only [sub_add_sub_cancel] using
        dvd_add h1 (dvd_sub_comm.mp (rep_mod hd (h*polyModInv D B)))
    rw [entry_eq hp hd hc hs hdv, column, ite_eq_left hboth,kernel]
    exact sum_congr rfl fun t _ => by rw [← mul_assoc,mul_comm t.val h]
  · rw [entry_zero hc hb,column,ite_eq_right (fun h' => hb (IsCoprime.mul_right_iff.mp h').1)]

def point (ψ : AddChar F ℂ) (z H : ℕ) (D B h : F[X]) : ℝ :=
  ∑ a ∈ solutions D B h, ‖∑ P ∈ primes z h, entry ψ H P.val D B h a.val‖^2

lemma point_le {D : F[X]} (hd : D.Monic) (ψ : AddChar F ℂ) (z H : ℕ) (B h : F[X]) :
    ‖∑ P ∈ primes z h, column ψ H h (P.val*D) B‖^2 ≤ point ψ z H D B h := by
  by_cases hu : IsCoprime B D
  · let a := rep hd (h*polyModInv D B)
    have ha : a ∈ solutions D B h :=
      mem_filter.mpr ⟨mem_univ _,(solve_linear hu _ _).mpr (rep_mod hd _)⟩
    have he (P : M F z) (hp : P ∈ primes z h) :=
      entry_column P.property.1 hd (mem_filter.mp hp).2.2 hu ψ H
    unfold point
    rw [← sum_congr rfl he]
    exact single_le_sum (f := fun x : V F D.natDegree =>
      ‖∑ P ∈ primes z h, entry ψ H P.val D B h x.val‖^2) (fun _ _ => sq_nonneg _) ha
  · have he (P : M F z) : ¬ IsCoprime B (P.val*D) :=
      fun hc => hu (IsCoprime.mul_right_iff.mp hc).2
    simp only [column,he,ite_false,sum_const_zero,norm_zero,show (0:ℝ)^2 = 0 by norm_num,point]
    exact sum_nonneg fun _ _ => sq_nonneg _

lemma pair_phase (hp : P.Monic) (hr : R.Monic) (hd : D.Monic)
    (ψ : AddChar F ℂ) (A t t' : F[X]) :
    residueChar F ψ (P*D) (t*A) * conj (residueChar F ψ (R*D) (t'*A)) =
      residueChar F ψ (P*R*D) (delta P R t t'*A) := by
  rw [← char_scale ψ hr (hp.mul hd),← char_scale ψ hp (hr.mul hd),
    show R*(P*D) = P*R*D by ring,← mul_assoc P R D,conj_residueChar,← residueChar_add]
  congr 1
  unfold delta
  ring

lemma kernel_pair (hp : P.Monic) (hr : R.Monic) (hd : D.Monic)
    (ψ : AddChar F ℂ) (H : ℕ) (A : F[X]) :
    kernel ψ H (P*D) A * conj (kernel ψ H (R*D) A) =
      ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H, signs ψ t t' *
        residueChar F ψ (P*R*D) (delta P R t.val t'.val*A) := by
  simp only [kernel,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
  rw [signs,← pair_phase hp hr hd]
  ring

lemma cross_lift (hp : P.Monic) (hr : R.Monic) (hd : D.Monic)
    (hph : IsCoprime P h) (hrh : IsCoprime R h)
    (ψ : AddChar F ℂ) (H : ℕ) (B : F[X]) :
    (∑ a ∈ solutions D B h, entry ψ H P D B h a.val * conj (entry ψ H R D B h a.val)) =
      ∑ A ∈ solutions (P*R*D) B h,
        kernel ψ H (P*D) A.val * conj (kernel ψ H (R*D) A.val) := by
  refine sum_change (hp.mul hr) hd B (Or.inl (hph.mul_left hrh))
    (fun a => entry ψ H P D B h a * conj (entry ψ H R D B h a))
    (fun x => kernel ψ H (P*D) x * conj (kernel ψ H (R*D) x)) ?_ ?_
  · intro hu a
    by_cases hc : IsCoprime B P
    · have hneg : ¬ IsCoprime B R := fun h' => hu (hc.mul_right h')
      rw [entry_zero hrh hneg,map_zero,mul_zero]
    · rw [entry_zero hph hc,zero_mul]
  · intro x a hx hxa
    have hxP := (mul_dvd_mul_right (dvd_mul_right P R) D).trans hx
    have hxR := (mul_dvd_mul_right (dvd_mul_left R P) D).trans hx
    rw [entry_eq hp hd hph hxP hxa,entry_eq hr hd hrh hxR hxa]

lemma diagonal_lift (hp : P.Monic) (hd : D.Monic) (hph : IsCoprime P h)
    (ψ : AddChar F ℂ) (H : ℕ) (B : F[X]) :
    (∑ a ∈ solutions D B h, ‖entry ψ H P D B h a.val‖^2) =
      ∑ A ∈ solutions (P*D) B h, ‖kernel ψ H (P*D) A.val‖^2 := by
  refine sum_change hp hd B (Or.inl hph) (fun a => ‖entry ψ H P D B h a‖^2)
    (fun x => ‖kernel ψ H (P*D) x‖^2) ?_ ?_
  · intro hu a
    simp [entry_zero hph hu]
  · intro x a hx hxa
    rw [entry_eq hp hd hph hx hxa]

variable {C X : F[X]} {k : ℕ}

lemma solutions_congr (hv : N ∣ X-B) (h : F[X]) :
    solutions N X h = solutions N B h := by
  ext a
  have he : N ∣ a.val*X-h-(a.val*B-h) := by
    rw [sub_sub_sub_cancel_right,← mul_sub]
    exact dvd_mul_of_dvd_right hv _
  simp only [solutions,mem_filter,mem_univ,true_and]
  exact ⟨fun ha => (dvd_sub_right ha).mp he,fun ha => (dvd_sub_left ha).mp he⟩

/- First lift the second coordinate. Its value is used only at a base solution. -/
def second (P D C X a : F[X]) : F[X] :=
  if hs : ∃ y ∈ solutions (P*D) C X, D ∣ y.val-a
  then (Classical.choose hs).val else 0

def weighted (ψ : AddChar F ℂ) (H : ℕ) (P D C X h a u : F[X]) : ℂ :=
  entry ψ H P D (second P D C X a) h u

lemma weighted_eq (hp : P.Monic) (hd : D.Monic) (hu : IsCoprime C P)
    {a : F[X]} (hb : P*D ∣ B*C-X) (ha : D ∣ B-a)
    (ψ : AddChar F ℂ) (H : ℕ) (h u : F[X]) :
    weighted ψ H P D C X h a u = entry ψ H P D B h u := by
  have hbase : D ∣ a*C-X := by
    have ht := dvd_mul_of_dvd_left (dvd_sub_comm.mp ha) C
    simpa only [sub_mul,sub_add_sub_cancel] using dvd_add ht ((dvd_mul_left D P).trans hb)
  have ht := lift_exists hp hd hu hbase
  obtain ⟨hy,hya⟩ := Classical.choose_spec ht
  have hc : P*D ∣ (Classical.choose ht).val-B :=
    unique_lift hd hu (mem_filter.mp hy).2 hb
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub hya ha)
  unfold weighted entry second
  rw [dite_eq_left ht,solutions_congr hc]

def enlarged (ψ : AddChar F ℂ) (z H : ℕ) (D C X h : F[X]) : ℝ :=
  ∑ a ∈ solutions D C X, ∑ u ∈ solutions D a.val h,
    ‖∑ P ∈ primes z h, weighted ψ H P.val D C X h a.val u.val‖^2

lemma short_unit {k : ℕ} (hkz : k < z) {P : M F z} (hp : P ∈ primes z h)
    (C : M F k) : IsCoprime C.val P.val := by
  apply IsCoprime.symm
  apply (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr
  intro hd
  have ht := natDegree_le_of_dvd hd C.property.1.ne_zero
  rw [P.property.2,C.property.2] at ht
  exact hkz.not_ge ht

lemma enlarge_point {k : ℕ} (hd : D.Monic) (hkz : k < z)
    (ψ : AddChar F ℂ) (H : ℕ) (B h : F[X]) (C : M F k) :
    point ψ z H D B h ≤ enlarged ψ z H D C.val (B*C.val) h := by
  let a := rep hd B
  have ha : D ∣ B-a.val := dvd_sub_comm.mp (rep_mod hd B)
  have hb : a ∈ solutions D C.val (B*C.val) :=
    mem_filter.mpr ⟨mem_univ _,by rw [← sub_mul]; exact dvd_mul_of_dvd_left (rep_mod hd B) _⟩
  unfold enlarged
  refine le_trans ?_ (single_le_sum (f := fun x : V F D.natDegree =>
    ∑ u ∈ solutions D x.val h, ‖∑ P ∈ primes z h,
      weighted ψ H P.val D C.val (B*C.val) h x.val u.val‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hb)
  rw [← solutions_congr ha]
  apply le_of_eq
  unfold point
  refine sum_congr rfl fun u _ => ?_
  have he (P : M F z) (hp : P ∈ primes z h) :=
    weighted_eq P.property.1 hd (short_unit hkz hp C)
      (show P.val*D ∣ B*C.val-B*C.val by rw [sub_self]; exact dvd_zero _) ha ψ H h u.val
  rw [sum_congr rfl he]

lemma expand_energy {W : F[X]} (hw : W.Monic) {v g k : ℕ} (hg : k < g)
    (hkz : k < z) (ψ : AddChar F ℂ) (Y H : ℕ) (h : F[X]) (C : M F k) :
    energy ψ z Y H v W h ≤
      ∑ U : M F Y, ∑ X : V F (v+g), enlarged ψ z H (U.val*W) C.val X.val h := by
  let lift : M F v → V F (v+g) := fun B => ⟨B.val*C.val,mem_degreeLT.mpr (by
    rw [degree_eq_natDegree (B.property.1.mul C.property.1).ne_zero,
      B.property.1.natDegree_mul C.property.1,B.property.2,C.property.2,Nat.cast_lt]
    omega)⟩
  have hinj : Function.Injective lift := fun _ _ he =>
    Subtype.ext (mul_right_cancel₀ C.property.1.ne_zero
      (congrArg (fun B : V F (v+g) => B.val) he))
  have hn (U : M F Y) (X : V F (v+g)) :
      0 ≤ enlarged ψ z H (U.val*W) C.val X.val h :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold energy
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ
    ((univ : Finset (M F Y)).filter (fun U => IsCoprime U.val (h*W))))
    (fun U _ _ => sum_nonneg fun X _ => hn U X))
  refine sum_le_sum fun U _ => ?_
  have he := sum_le_sum_of_subset_of_nonneg
    (f := fun X : V F (v+g) => enlarged ψ z H (U.val*W) C.val X.val h)
    (subset_univ (univ.image lift)) (fun X _ _ => hn U X)
  rw [sum_image hinj.injOn] at he
  refine le_trans (sum_le_sum fun B _ => ?_) he
  simp only [response,mul_assoc _ _ W]
  exact (point_le (U.property.1.mul hw) ψ z H B.val h).trans
    (enlarge_point (U.property.1.mul hw) hkz ψ H B.val h C)

def diag (ψ : AddChar F ℂ) (H L : ℕ) (P D C h : F[X]) : ℝ :=
  ∑ X : V F L, ∑ a ∈ solutions D C X.val, ∑ u ∈ solutions D a.val h,
    ‖weighted ψ H P D C X.val h a.val u.val‖^2

def cross (ψ : AddChar F ℂ) (H L : ℕ) (P R D C h : F[X]) : ℂ :=
  ∑ X : V F L, ∑ a ∈ solutions D C X.val, ∑ u ∈ solutions D a.val h,
    weighted ψ H P D C X.val h a.val u.val *
      conj (weighted ψ H R D C X.val h a.val u.val)

lemma split_pairs {ι : Type} (S : Finset ι) (z : ℕ) (h : F[X]) (f : ι → M F z → ℂ) :
    (∑ i ∈ S, ‖∑ P ∈ primes z h, f i P‖^2) =
      (∑ P ∈ primes z h, ∑ i ∈ S, ‖f i P‖^2) +
        (∑ p ∈ modPairs z h, ∑ i ∈ S, f i p.1 * conj (f i p.2)).re := by
  rw [split_square]
  congr 1
  apply congrArg Complex.re
  rw [modPairs,sum_filter,sum_product]
  refine sum_congr rfl fun P _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext R
  simp only [mem_erase,mem_filter,ne_comm,and_comm]

lemma split (ψ : AddChar F ℂ) (z H L : ℕ) (D C h : F[X]) :
    (∑ X : V F L, enlarged ψ z H D C X.val h) =
      (∑ P ∈ primes z h, diag ψ H L P.val D C h) +
      (∑ p ∈ modPairs z h, cross ψ H L p.1.val p.2.val D C h).re := by
  have he (X : V F L) (a : V F D.natDegree) :=
    split_pairs (solutions D a.val h) z h
      (fun u P => weighted ψ H P.val D C X.val h a.val u.val)
  unfold enlarged
  simp_rw [he,sum_add_distrib]
  congr 1
  · unfold diag
    rw [sum_comm (s := primes z h)]
    exact sum_congr rfl fun X _ => sum_comm
  · simp_rw [← Complex.re_sum]
    congr 1
    unfold cross
    rw [sum_comm (s := modPairs z h)]
    exact sum_congr rfl fun X _ => sum_comm

lemma diag_eq (hp : P.Monic) (hd : D.Monic) (hu : IsCoprime C P)
    (hc : IsCoprime P h) (ψ : AddChar F ℂ) (H L : ℕ) :
    diag ψ H L P D C h =
      ∑ X : V F L, ∑ B ∈ solutions (P*D) C X.val,
        ∑ A ∈ solutions (P*D) B.val h, ‖kernel ψ H (P*D) A.val‖^2 := by
  unfold diag
  refine sum_congr rfl fun X _ => ?_
  refine sum_change (h := X.val) hp hd C (Or.inr hu)
    (fun a => ∑ u ∈ solutions D a h, ‖weighted ψ H P D C X.val h a u.val‖^2)
    (fun B => ∑ A ∈ solutions (P*D) B h, ‖kernel ψ H (P*D) A.val‖^2)
    (fun hn => (hn hu).elim) ?_
  intro B a hB ha
  rw [← solutions_congr ha,← diagonal_lift hp hd hc]
  simp_rw [weighted_eq hp hd hu hB ha]

lemma cross_eq (hp : P.Monic) (hr : R.Monic) (hd : D.Monic)
    (hpc : IsCoprime C P) (hrc : IsCoprime C R)
    (hph : IsCoprime P h) (hrh : IsCoprime R h)
    (ψ : AddChar F ℂ) (H L : ℕ) :
    cross ψ H L P R D C h =
      ∑ X : V F L, ∑ B ∈ solutions (P*R*D) C X.val,
        ∑ A ∈ solutions (P*R*D) B.val h,
          kernel ψ H (P*D) A.val * conj (kernel ψ H (R*D) A.val) := by
  unfold cross
  refine sum_congr rfl fun X _ => ?_
  have hu := hpc.mul_right hrc
  refine sum_change (h := X.val) (hp.mul hr) hd C (Or.inr hu)
    (fun a => ∑ u ∈ solutions D a h, weighted ψ H P D C X.val h a u.val *
      conj (weighted ψ H R D C X.val h a u.val))
    (fun B => ∑ A ∈ solutions (P*R*D) B h,
      kernel ψ H (P*D) A.val * conj (kernel ψ H (R*D) A.val))
    (fun hn => (hn hu).elim) ?_
  intro B a hB ha
  have hbP := (mul_dvd_mul_right (dvd_mul_right P R) D).trans hB
  have hbR := (mul_dvd_mul_right (dvd_mul_left R P) D).trans hB
  rw [← solutions_congr ha,← cross_lift hp hr hd hph hrh]
  simp_rw [weighted_eq hp hd hpc hbP ha,weighted_eq hr hd hrc hbR ha]

lemma short_count (hm : N.Monic) (hψ : ψ ≠ 1) (hb : b+L = N.natDegree)
    (B C : F[X]) :
    (∑ X : V F L, if N ∣ B*C-X.val then (1:ℂ) else 0) =
      ((Fintype.card F:ℂ)^b)⁻¹ *
        ∑ ξ : V F b, residueChar F ψ N (C*ξ.val*B) := by
  have hq : (Fintype.card F:ℂ)^b ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [Gram.sum_small_box hm (by omega : L ≤ N.natDegree)]
  have he (ξ : V F b) : C*ξ.val*B = B*C*ξ.val := by ring
  simp_rw [he]
  rw [sum_V_residueChar_mul_eq_ite (show b ≤ N.natDegree by omega) hψ hm rfl,
    show N.natDegree-b = L by omega]
  split <;> simp [hq]

theorem complete (hm : N.Monic) (hψ : ψ ≠ 1) (hb : b+L = N.natDegree)
    (h C Δ : F[X]) :
    (∑ X : V F L, ∑ B ∈ solutions N C X.val, ∑ A ∈ solutions N B.val h,
      residueChar F ψ N (Δ*A.val)) =
      ((Fintype.card F:ℂ)^b)⁻¹ * ∑ ξ : V F b, determinant ψ N h Δ (C*ξ.val) := by
  unfold determinant solutions
  simp only [sum_filter]
  rw [sum_comm,sum_comm (s := (univ : Finset (V F b))),mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have he (X : V F L) (z : ℂ) :
      (if N ∣ B.val*C-X.val then z else 0) =
        (if N ∣ B.val*C-X.val then (1:ℂ) else 0) * z := by split <;> simp
  have he' (X : V F L) := he X (∑ A : V F N.natDegree,
    if N ∣ A.val*B.val-h then residueChar F ψ N (Δ*A.val) else 0)
  simp_rw [he']
  rw [← sum_mul,short_count hm hψ hb, mul_assoc]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun ξ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun A _ => ?_
  split
  · rw [residueChar_add,mul_comm]
  · rw [mul_zero]

lemma commute_two {ι κ μ : Type} (I : Finset ι) (J : Finset κ) (K : Finset μ)
    (f : ι → κ → μ → ℂ) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, f i j k) = ∑ j ∈ J, ∑ k ∈ K, ∑ i ∈ I, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

set_option maxHeartbeats 800000 in
theorem cross_complete (hp : P.Monic) (hr : R.Monic) (hd : D.Monic)
    (hpc : IsCoprime C P) (hrc : IsCoprime C R)
    (hph : IsCoprime P h) (hrh : IsCoprime R h)
    (hψ : ψ ≠ 1) (hb : b+L = (P*R*D).natDegree) (H : ℕ) :
    cross ψ H L P R D C h = ((Fintype.card F:ℂ)^b)⁻¹ *
      ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H, signs ψ t t' *
        ∑ ξ : V F b, determinant ψ (P*R*D) h (delta P R t.val t'.val) (C*ξ.val) := by
  rw [cross_eq hp hr hd hpc hrc hph hrh]
  simp_rw [kernel_pair hp hr hd]
  simp_rw [commute_two _ (frequencies F H) (frequencies F H)]
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t' _ => ?_
  simp_rw [← mul_sum]
  rw [complete ((hp.mul hr).mul hd) hψ hb]
  ring

/- The erased set in split_square uses equality on an arbitrary index type. -/
lemma erase_ne {ι : Type} {s : Finset ι} {t t' : ι} (ht : t' ∈ s.erase t) : t' ≠ t :=
  (mem_erase.mp ht).1

set_option maxHeartbeats 800000 in
lemma kernel_l2 (hn : N.Monic) (hψ : ψ ≠ 1) (hs : H ≤ N.natDegree) :
    (∑ u : V F N.natDegree, ‖kernel ψ H N u.val‖^2) ≤
      (Fintype.card F:ℝ)^(N.natDegree+H) := by
  let f := fun (u : V F N.natDegree) (t : V F H) =>
    ψ (-(t.val.coeff (H-1))) * residueChar F ψ N (t.val*u.val)
  have hunit (u : V F N.natDegree) (t : V F H) : ‖f u t‖^2 = 1 := by
    unfold f
    rw [norm_mul,residueChar,norm_addChar_eq_one,norm_addChar_eq_one,one_mul,one_pow]
  have hpair (t t' : V F H) (hne : t' ≠ t) :
      (∑ u : V F N.natDegree, f u t * conj (f u t')) = 0 := by
    have hnd : ¬ N ∣ t.val-t'.val := by
      intro hd
      let lift : V F H → V F N.natDegree := fun x => ⟨x.val,mem_degreeLT.mpr
        ((mem_degreeLT.mp x.property).trans_le (by exact_mod_cast hs))⟩
      have he : lift t = lift t' := eq_of_mod hn hd
      exact hne (Subtype.ext (congrArg (fun u : V F N.natDegree => u.val) he.symm))
    have he (u : V F N.natDegree) : f u t * conj (f u t') =
        signs ψ t t' * residueChar F ψ N (u.val*(t.val-t'.val)) := by
      simp only [f,signs,map_mul,conj_residueChar]
      rw [show u.val*(t.val-t'.val) = t.val*u.val + -(t'.val*u.val) by ring,
        residueChar_add]
      ring
    simp_rw [he]
    rw [← mul_sum,sum_V_residueChar_eq_ite ψ hψ ⟨hn,rfl⟩,ite_eq_right hnd,mul_zero]
  change (∑ u : V F N.natDegree, ‖∑ t ∈ frequencies F H, f u t‖^2) ≤ _
  rw [split_square]
  refine le_trans (b := (Fintype.card F:ℝ)^(N.natDegree+H) + 0)
    (add_le_add ?_ ?_) (le_of_eq (add_zero _))
  swap
  · apply le_of_eq
    rw [← Complex.zero_re]
    apply congrArg Complex.re
    exact sum_eq_zero fun t _ => sum_eq_zero fun t' ht' => hpair t t' (erase_ne ht')
  simp only [hunit,sum_const,nsmul_eq_mul,card_univ,card_V,Nat.cast_pow,mul_one]
  rw [pow_add,mul_comm ((Fintype.card F:ℝ)^N.natDegree)]
  have hc := card_le_univ (frequencies F H)
  rw [card_V] at hc
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma count_short (hn : N.Monic) (C B : F[X]) (L : ℕ) :
    ((univ.filter (fun X : V F L => N ∣ B*C-X.val)).card : ℝ) ≤
      (Fintype.card F:ℝ)^(L-N.natDegree) := by
  have he (X : V F L) : N ∣ B*C-X.val ↔ N ∣ X.val-B*C := dvd_sub_comm
  simp_rw [he]
  exact_mod_cast card_V_dvd_sub_le hn.ne_zero (B*C) L

lemma diag_majorize (hn : N.Monic) (C h : F[X]) (L : ℕ) (f : F[X] → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ X : V F L, ∑ B ∈ solutions N C X.val, ∑ A ∈ solutions N B.val h, f A.val) ≤
      (Fintype.card F:ℝ)^(L-N.natDegree) *
        ∑ A : V F N.natDegree, ((solutions N A.val h).card:ℝ) * f A.val := by
  let g (B : F[X]) := ∑ A ∈ solutions N B h, f A.val
  have hg (B : F[X]) : 0 ≤ g B := sum_nonneg fun A _ => hf A.val
  have he : (∑ B : V F N.natDegree, g B.val) =
      ∑ A : V F N.natDegree, ((solutions N A.val h).card:ℝ) * f A.val := by
    unfold g solutions
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    simp_rw [mul_comm A.val]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [← he,mul_sum]
  change (∑ X : V F L, ∑ B ∈ (univ : Finset (V F N.natDegree)).filter
    (fun B => N ∣ B.val*C-X.val), g B.val) ≤ _
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun B _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (count_short hn C B.val L) (hg _)

lemma sum_content_real (hn : N.Monic) (f : F[X] → ℝ) :
    (∑ A : V F N.natDegree, f A.val) =
      ∑ G ∈ monicDivisors N,
        ∑ x ∈ (univ : Finset (V F (N/G).natDegree)).filter (fun x => IsCoprime x.val (N/G)),
          f (G*x.val) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  exact sum_by_content hn (fun x => (f x:ℂ))

lemma fiber_bound {G R x : F[X]} (hg : G.Monic) (hr : R.Monic)
    (hx : IsCoprime x R) (h : F[X]) :
    ((solutions (G*R) (G*x) h).card:ℝ) ≤
      if G ∣ h then (Fintype.card F:ℝ)^G.natDegree else 0 := by
  by_cases hh : G ∣ h
  · have he (y : V F (G*R).natDegree) :
        G*R ∣ y.val*(G*x)-h ↔ R ∣ y.val-(h/G)*polyModInv R x := by
      rw [show y.val*(G*x)-h = G*(y.val*x-h/G) by
        rw [mul_sub,EuclideanDomain.mul_div_cancel' hg.ne_zero hh]; ring,
        mul_dvd_mul_iff_left hg.ne_zero,solve_linear hx]
    rw [ite_eq_left hh,solutions]
    simp_rw [he]
    have ht := card_V_dvd_sub_le hr.ne_zero ((h/G)*polyModInv R x) (G*R).natDegree
    rw [show (G*R).natDegree-R.natDegree = G.natDegree by
      rw [hg.natDegree_mul hr,Nat.add_sub_cancel]] at ht
    exact_mod_cast ht
  · have he : solutions (G*R) (G*x) h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hs := (dvd_mul_right G R).trans (mem_filter.mp hy).2
      exact hh ((dvd_sub_right (dvd_mul_of_dvd_right (dvd_mul_right G x) y.val)).mp hs)
    rw [ite_eq_right hh,he,card_empty,Nat.cast_zero]

lemma layer_bound {G R : F[X]} (hg : G.Monic) (hr : R.Monic)
    (hψ : ψ ≠ 1) (hpn : P ∣ G*R) (hph : IsCoprime P h) (hz : H ≤ P.natDegree) :
    (∑ x ∈ (univ : Finset (V F R.natDegree)).filter (fun x => IsCoprime x.val R),
      ((solutions (G*R) (G*x.val) h).card:ℝ) * ‖kernel ψ H (G*R) (G*x.val)‖^2) ≤
      if G ∣ h then (Fintype.card F:ℝ)^((G*R).natDegree+H) else 0 := by
  apply (sum_le_sum (fun x hx =>
    mul_le_mul_of_nonneg_right (fiber_bound hg hr (mem_filter.mp hx).2 h)
      (sq_nonneg ‖kernel ψ H (G*R) (G*x.val)‖))).trans
  by_cases hh : G ∣ h
  · have hc := hph.of_isCoprime_of_dvd_right hh
    have hs := hz.trans (natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hpn) hr.ne_zero)
    have he (x : V F R.natDegree) : kernel ψ H (G*R) (G*x.val) = kernel ψ H R x.val := by
      unfold kernel
      exact sum_congr rfl fun t _ => by
        rw [show t.val*(G*x.val) = G*(t.val*x.val) by ring,char_scale ψ hg hr]
    simp only [hh,ite_true,he,← mul_sum]
    rw [hg.natDegree_mul hr,add_assoc,pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)).trans (kernel_l2 hr hψ hs)
  · simp [hh]

lemma total_bound (hn : N.Monic) (hh : h ≠ 0) (hψ : ψ ≠ 1)
    (hpn : P ∣ N) (hph : IsCoprime P h) (hz : H ≤ P.natDegree) :
    (∑ A : V F N.natDegree, ((solutions N A.val h).card:ℝ) * ‖kernel ψ H N A.val‖^2) ≤
      ((monicDivisors h).card:ℝ)*(Fintype.card F:ℝ)^(N.natDegree+H) := by
  rw [sum_content_real hn (fun A => ((solutions N A h).card:ℝ) * ‖kernel ψ H N A‖^2)]
  let K := (Fintype.card F:ℝ)^(N.natDegree+H)
  refine le_trans (b := ∑ G ∈ monicDivisors N, if G ∣ h then K else 0) ?_ ?_
  · refine sum_le_sum fun G hG => ?_
    have hg := ((mem_monicDivisors_iff hn.ne_zero).mp hG).1
    obtain ⟨hr,he,_⟩ := div_monic_of_mem_monicDivisors hn hG
    unfold K
    generalize N/G = R at hr he ⊢
    subst N
    exact layer_bound hg hr hψ hpn hph hz
  · have hs : (monicDivisors N).filter (fun G => G ∣ h) ⊆ monicDivisors h := by
      intro G hG
      obtain ⟨hg,hd⟩ := mem_filter.mp hG
      exact (mem_monicDivisors_iff hh).mpr ⟨((mem_monicDivisors_iff hn.ne_zero).mp hg).1,hd⟩
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by unfold K; positivity)

theorem diag_bound (hp : P.Monic) (hd : D.Monic) (hu : IsCoprime C P)
    (hph : IsCoprime P h) (hh : h ≠ 0) (hψ : ψ ≠ 1)
    (hz : H ≤ P.natDegree) (hl : (P*D).natDegree ≤ L) :
    diag ψ H L P D C h ≤ ((monicDivisors h).card:ℝ)*(Fintype.card F:ℝ)^(L+H) := by
  rw [diag_eq hp hd hu hph]
  apply (diag_majorize (hp.mul hd) C h L (fun x => ‖kernel ψ H (P*D) x‖^2)
    (fun _ => sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left
    (total_bound (hp.mul hd) hh hψ (dvd_mul_right P D) hph hz) (by positivity :
      0 ≤ (Fintype.card F:ℝ)^(L-(P*D).natDegree))).trans
  rw [mul_left_comm,← pow_add,← Nat.add_assoc,Nat.sub_add_cancel hl]

set_option maxHeartbeats 800000 in
lemma sum_cross {W : F[X]} (hw : W.Monic) (hψ : ψ ≠ 1)
    (hkz : k < z) {Y : ℕ} (hb : b+L = 2*z+Y+W.natDegree)
    (C : M F k) (h : F[X]) (H : ℕ) :
    (∑ U : M F Y, ∑ p ∈ modPairs z h,
       cross ψ H L p.1.val p.2.val (U.val*W) C.val h) =
      ((Fintype.card F:ℂ)^b)⁻¹ * off ψ z Y H b W h C := by
  rw [sum_comm,off,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  have he (U : M F Y) :
      cross ψ H L p.1.val p.2.val (U.val*W) C.val h =
        ((Fintype.card F:ℂ)^b)⁻¹ *
        ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H, signs ψ t t' *
          ∑ ξ : V F b, determinant ψ (p.1.val*p.2.val*W*U.val) h
            (delta p.1.val p.2.val t.val t'.val) (C.val*ξ.val) := by
    have hd : b+L = (p.1.val*p.2.val*(U.val*W)).natDegree := by
      rw [(p.1.property.1.mul p.2.property.1).natDegree_mul (U.property.1.mul hw),
        p.1.property.1.natDegree_mul p.2.property.1,U.property.1.natDegree_mul hw,
        p.1.property.2,p.2.property.2,U.property.2]
      omega
    rw [cross_complete p.1.property.1 p.2.property.1 (U.property.1.mul hw)
      (short_unit hkz h₁ C) (short_unit hkz h₂ C)
      (mem_filter.mp h₁).2.2 (mem_filter.mp h₂).2.2 hψ hd]
    rw [mul_comm U.val W,← mul_assoc _ W U.val]
  simp_rw [he]
  rw [← mul_sum]
  congr 1
  rw [commute_two]
  refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
  rw [← mul_sum,sum_comm]

lemma sum_diag {W : F[X]} (hw : W.Monic) (hh : h ≠ 0) (hψ : ψ ≠ 1)
    (hz : H ≤ z) (hkz : k < z) {Y : ℕ} (hv : z+Y+W.natDegree ≤ L) (C : M F k) :
    (∑ U : M F Y, ∑ P ∈ primes z h, diag ψ H L P.val (U.val*W) C.val h) ≤
      ((monicDivisors h).card:ℝ)*(Fintype.card F:ℝ)^(z+Y+L+H) := by
  let K := ((monicDivisors h).card:ℝ)*(Fintype.card F:ℝ)^(L+H)
  have he (U : M F Y) (P : M F z) (hp : P ∈ primes z h) :
      diag ψ H L P.val (U.val*W) C.val h ≤ K := by
    refine diag_bound P.property.1 (U.property.1.mul hw) (short_unit hkz hp C)
      (mem_filter.mp hp).2.2 hh hψ (by rwa [P.property.2]) ?_
    rw [P.property.1.natDegree_mul (U.property.1.mul hw),U.property.1.natDegree_mul hw,
      U.property.2,P.property.2]
    omega
  apply (sum_le_sum (fun U _ => sum_le_sum (he U))).trans
  simp only [sum_const,nsmul_eq_mul,card_univ,card_M,Nat.cast_pow]
  have hc := card_le_univ (primes z h)
  rw [card_M] at hc
  have hk : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ (Fintype.card F:ℝ)^Y * ((Fintype.card F:ℝ)^z * K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hk)
        (by positivity)
    _ = _ := by unfold K; simp only [pow_add]; ring

theorem energy_bound {z Y H v g b k : ℕ} {W h : F[X]} (hw : W.Monic)
    (hh : h ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (hH : 0 < H) (hz : H < z) (hg : k < g) (hkz : k < z)
    (hv : z+Y+W.natDegree ≤ v+g)
    (hb : b+v+g = 2*z+Y+W.natDegree) (C : M F k) :
    Dispersion.energy ψ z Y H v W h ≤
      ((monicDivisors h).card : ℝ) * (Fintype.card F:ℝ)^(z+Y+(v+g)+H) +
        ((Fintype.card F:ℝ)^b)⁻¹ * (off ψ z Y H b W h C).re := by
  have hle := expand_energy (v := v) hw hg hkz ψ Y H h C
  simp_rw [split ψ z H (v+g)] at hle
  rw [sum_add_distrib,← Complex.re_sum,sum_cross hw hψ hkz (L := v+g)
    (by omega : b+(v+g) = 2*z+Y+W.natDegree) C h H] at hle
  apply hle.trans
  apply add_le_add (sum_diag hw hh hψ (le_of_lt hz) hkz hv C)
  have he : ((Fintype.card F:ℂ)^b)⁻¹ = (((Fintype.card F:ℝ)^b)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [he,Complex.re_ofReal_mul]

end FruitG1Affine.CommonEnergy
end
end
