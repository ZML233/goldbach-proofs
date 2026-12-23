import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Selberg
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure02
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.AnalyticCore

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.Horizontal

variable {ι κ : Type*}

lemma sum_on_fibers_le [DecidableEq κ] (S : Finset ι) (T : Finset κ) (p : ι → κ) (g : κ → ℝ)
    (hmap : ∀ i ∈ S, p i ∈ T) (hg : ∀ t ∈ T, 0 ≤ g t)
    {D : ℝ} (hD : ∀ t ∈ T, ((S.filter fun i => p i = t).card : ℝ) ≤ D) :
    ∑ i ∈ S, g (p i) ≤ D * ∑ t ∈ T, g t := by
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine sum_le_sum fun t ht => ?_
  calc
    _ = ∑ _i ∈ S.filter (fun i => p i = t), g t :=
      sum_congr rfl fun i hi => congrArg g (mem_filter.mp hi).2
    _ ≤ D * g t := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hD t ht) (hg t ht)

lemma cauchy_card (S : Finset ι) (w : ι → ℝ) :
    (∑ x ∈ S, w x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, w x ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w

variable {F : Type*} [Field F] [Fintype F] {N : F[X]} {ψ : AddChar F ℂ}

def fourierSum (ψ : AddChar F ℂ) (N : F[X]) (S : Finset ι)
    (g : ι → F[X]) (f : ι → ℂ) (a : F[X]) : ℂ :=
  ∑ x ∈ S, f x * residueChar F ψ N (a * g x)

omit [Fintype F] in
lemma fourierSum_congr (hm : N.Monic) (S : Finset ι) (g : ι → F[X])
    (f : ι → ℂ) {a b : F[X]} (hab : N ∣ a - b) :
    fourierSum ψ N S g f a = fourierSum ψ N S g f b := by
  refine sum_congr rfl fun x _ => congrArg (f x * ·) (residueChar_eq_of_dvd_sub ψ hm ?_)
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left hab _

theorem parseval (hm : N.Monic) (hψ : ψ ≠ 1) (w : V F N.natDegree → ℂ) :
    (∑ a : V F N.natDegree, ‖∑ u : V F N.natDegree,
        w u * residueChar F ψ N (a.val * u.val)‖ ^ 2) =
      (Fintype.card F : ℝ) ^ N.natDegree * ∑ u, ‖w u‖ ^ 2 := by
  have hexpand (a : V F N.natDegree) :
      ((‖∑ u : V F N.natDegree, w u * residueChar F ψ N (a.val * u.val)‖ ^ 2 : ℝ) : ℂ) =
        ∑ u, ∑ v, w u * conj (w v) * residueChar F ψ N (a.val * (u.val - v.val)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [map_mul, conj_residueChar, mul_mul_mul_comm, ← residueChar_add, mul_sub, sub_eq_add_neg]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp_rw [hexpand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, sum_eq_single u]
  · rw [← mul_sum, sum_V_residueChar_eq_ite ψ hψ ⟨hm, rfl⟩, sub_self, ite_eq_left (dvd_zero _),
      mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  · intro v _ hv
    have hne : ¬ N ∣ u.val - v.val := fun h => hv (eq_of_mod hm h).symm
    rw [← mul_sum, sum_V_residueChar_eq_ite ψ hψ ⟨hm, rfl⟩, ite_eq_right hne, mul_zero]
  · exact fun h => (h (mem_univ _)).elim

theorem complete_energy (hm : N.Monic) (hψ : ψ ≠ 1)
    (S : Finset ι) (g : ι → F[X]) (f : ι → ℂ) :
    (∑ a : V F N.natDegree, ‖fourierSum ψ N S g f a.val‖ ^ 2) =
      (Fintype.card F : ℝ) ^ N.natDegree *
        ∑ u : V F N.natDegree, ‖∑ x ∈ S.filter (fun x => rep hm (g x) = u), f x‖ ^ 2 := by
  rw [← parseval hm hψ]
  refine sum_congr rfl fun a _ => ?_
  have hmap : ∀ x ∈ S, rep hm (g x) ∈ (univ : Finset (V F N.natDegree)) :=
    fun _ _ => mem_univ _
  unfold fourierSum
  rw [← sum_fiberwise_of_maps_to hmap]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun x hx => congrArg (f x * ·) ?_
  symm
  apply residueChar_eq_of_dvd_sub ψ hm
  rw [← mul_sub, ← (mem_filter.mp hx).2]
  exact dvd_mul_of_dvd_right (rep_mod hm (g x)) _

theorem complete_energy_le (hm : N.Monic) (hψ : ψ ≠ 1)
    (S : Finset ι) (g : ι → F[X]) (f : ι → ℂ) {D : ℝ}
    (hD : ∀ x ∈ S, ((S.filter fun y => N ∣ g x - g y).card : ℝ) ≤ D)
    (hD0 : 0 ≤ D) :
    (∑ a : V F N.natDegree, ‖fourierSum ψ N S g f a.val‖ ^ 2) ≤
      (Fintype.card F : ℝ) ^ N.natDegree * (D * ∑ x ∈ S, ‖f x‖ ^ 2) := by
  have hmap : ∀ x ∈ S, rep hm (g x) ∈ (univ : Finset (V F N.natDegree)) :=
    fun _ _ => mem_univ _
  rw [complete_energy hm hψ, ← sum_fiberwise_of_maps_to hmap (fun x => ‖f x‖ ^ 2), mul_sum _ _ D]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by positivity)
  let T := S.filter fun x => rep hm (g x) = u
  have hcard : (T.card : ℝ) ≤ D := by
    rcases T.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simpa [he] using hD0
    refine le_trans ?_ (hD x (mem_filter.mp hx).1)
    apply Nat.cast_le.mpr
    refine card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
    have heq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have h := rep_mod hm (g x)
    rw [heq] at h
    simpa only [sub_sub_sub_cancel_left] using dvd_sub (rep_mod hm (g y)) h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T f) 2).trans
    ((cauchy_card T (fun x => ‖f x‖)).trans
      (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _)))

end FruitG1Affine.Horizontal
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.Horizontal

variable {F : Type*} [Field F] {N R D E : F[X]}

/-- Degree of the largest monic B such that the square of B divides N. -/
def squareDegree (N : F[X]) : ℕ :=
  ((monicDivisors N).filter fun B => B ^ 2 ∣ N).sup Polynomial.natDegree

lemma le_squareDegree (hn : N ≠ 0) (hd : D.Monic) (hs : D ^ 2 ∣ N) :
    D.natDegree ≤ squareDegree N := by
  have hdiv : D ∣ N := (dvd_pow_self D (by decide : 2 ≠ 0)).trans hs
  exact Finset.le_sup (f := Polynomial.natDegree)
    (mem_filter.mpr ⟨(mem_monicDivisors_iff hn).mpr ⟨hd,hdiv⟩,hs⟩)

lemma squareDegree_spec (hn : N ≠ 0) :
    ∃ B : F[X], B.Monic ∧ B ^ 2 ∣ N ∧ B.natDegree = squareDegree N := by
  let S := (monicDivisors N).filter fun B => B ^ 2 ∣ N
  have hone : (1 : F[X]) ∈ S := mem_filter.mpr
    ⟨(mem_monicDivisors_iff hn).mpr ⟨monic_one, one_dvd _⟩, by simp⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image S Polynomial.natDegree ⟨1,hone⟩
  obtain ⟨hdiv,hs⟩ := mem_filter.mp hB
  have hb := ((mem_monicDivisors_iff hn).mp hdiv).1
  exact ⟨B,hb,hs,le_antisymm (le_squareDegree hn hb hs) (Finset.sup_le hmax)⟩

/-- Remove the common divisor with the first factor of a product congruence. -/
lemma strip_content (hm : N.Monic) {u v : F[X]} (h : N ∣ u * v) :
    N / content N u ∣ v := by
  obtain ⟨hc,_,a,b,hbez⟩ := content_spec hm u
  have hcm := ((mem_monicDivisors_iff hm.ne_zero).mp hc).1
  have hv : N ∣ content N u * v := by
    rw [hbez, add_mul, mul_assoc, mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right h a) (dvd_mul_of_dvd_right (dvd_mul_right N v) b)
  apply (mul_dvd_mul_iff_left hcm.ne_zero).mp
  rw [(div_monic_of_mem_monicDivisors hm hc).2.1]
  exact hv

def reciprocalSum (N x : F[X]) : F[X] := x + polyModInv N x

lemma quadratic_dvd {x y h : F[X]} (hx : IsCoprime x N) (hy : IsCoprime y N)
    (hc : N ∣ h * (reciprocalSum N x - reciprocalSum N y)) :
    N ∣ h * ((x - y) * (y - polyModInv N x)) := by
  obtain ⟨a,ha⟩ := dvd_mul_polyModInv_sub_one hx
  obtain ⟨b,hb⟩ := dvd_mul_polyModInv_sub_one hy
  obtain ⟨c,hc⟩ := hc
  unfold reciprocalSum at hc
  exact ⟨y*c + h*(b-a), by linear_combination y * hc + h * hb - h * ha⟩

-- In a fixed factorization R = D E, two solutions agree modulo R / gcd(D,E).
lemma simultaneous_dvd (he : E.Monic) (hde : D * E = R)
    {t : F[X]} (hD : D ∣ t) (hE : E ∣ t) :
    R / content E D ∣ t := by
  obtain ⟨hg,_,u,v,hbez⟩ := content_spec he D
  obtain ⟨hgm,hge⟩ := (mem_monicDivisors_iff he.ne_zero).mp hg
  have hgr : content E D ∣ R := hge.trans ((dvd_mul_left E D).trans (dvd_of_eq hde))
  apply (mul_dvd_mul_iff_left hgm.ne_zero).mp
  rw [EuclideanDomain.mul_div_cancel' hgm.ne_zero hgr, hbez, ← hde]
  obtain ⟨a,ha⟩ := hD
  obtain ⟨b,hb⟩ := hE
  exact ⟨u*b+v*a, by linear_combination u * D * hb + v * E * ha⟩

variable [Fintype F]

def xi (h N : F[X]) : ℝ :=
  Real.sqrt ((Fintype.card F : ℝ) ^ (content N h).natDegree *
    (Fintype.card F : ℝ) ^ squareDegree N)

lemma xi_nonneg (h N : F[X]) : 0 ≤ xi h N := Real.sqrt_nonneg _

lemma xi_sq (h N : F[X]) : xi h N ^ 2 =
    (Fintype.card F : ℝ) ^ (content N h).natDegree * (Fintype.card F : ℝ) ^ squareDegree N :=
  Real.sq_sqrt (by positivity)

def unitResidues (N : F[X]) : Finset (V F N.natDegree) :=
  univ.filter fun x => IsCoprime x.val N

private lemma card_quadratic_block (hm : N.Monic) {H : F[X]} (hh : H.Monic)
    (hr : R.Monic) (hn : H * R = N) (x z : F[X]) (T : Finset (V F N.natDegree))
    (hT : ∀ y ∈ T, R ∣ (x - y.val) * (y.val - z) ∧ content R (x - y.val) = D) :
    T.card ≤ Fintype.card F ^ (H.natDegree + squareDegree N) := by
  rcases T.eq_empty_or_nonempty with hempty | ⟨y₀,hy₀⟩
  · rw [hempty, card_empty]
    exact Nat.zero_le _
  have hd := (content_spec hr (x - y₀.val)).1
  rw [(hT y₀ hy₀).2] at hd
  let E := R / D
  obtain ⟨he,hde,_⟩ := div_monic_of_mem_monicDivisors hr hd
  let G := content E D
  obtain ⟨hg,hgd,_⟩ := content_spec he D
  obtain ⟨hgm,hge⟩ := (mem_monicDivisors_iff he.ne_zero).mp hg
  have hrn : R ∣ N := by rw [← hn]; exact dvd_mul_left R H
  have hg2 : G ^ 2 ∣ N := by
    rw [sq]
    exact (mul_dvd_mul hgd hge).trans ((dvd_of_eq hde).trans hrn)
  have hgr : G ∣ R := hge.trans ((dvd_mul_left E D).trans (dvd_of_eq hde))
  obtain ⟨hl,hgl,_⟩ := div_monic_of_mem_monicDivisors hr
    ((mem_monicDivisors_iff hr.ne_zero).mpr ⟨hgm,hgr⟩)
  have hdeg₁ := congrArg natDegree hn
  have hdeg₂ := congrArg natDegree hgl
  rw [hh.natDegree_mul hr] at hdeg₁
  rw [hgm.natDegree_mul hl] at hdeg₂
  have hdeg : N.natDegree - (R/G).natDegree ≤ H.natDegree + squareDegree N := by
    have hgdeg := le_squareDegree hm.ne_zero hgm hg2
    dsimp only [G, E]
    omega
  have hsplit (y : V F N.natDegree) (hy : y ∈ T) : D ∣ x - y.val ∧ E ∣ y.val - z := by
    obtain ⟨hc,heq⟩ := hT y hy
    exact ⟨heq ▸ (content_spec hr (x - y.val)).2.1, by
      dsimp only [E]
      rw [← heq]
      exact strip_content hr hc⟩
  refine le_trans ?_ ((card_V_dvd_sub_le hl.ne_zero y₀.val N.natDegree).trans
    (Nat.pow_le_pow_right Fintype.card_pos hdeg))
  refine card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _, ?_⟩
  obtain ⟨hdy,hey⟩ := hsplit y hy
  obtain ⟨hd₀,he₀⟩ := hsplit y₀ hy₀
  exact simultaneous_dvd he hde
    (by simpa only [sub_sub_sub_cancel_left] using dvd_sub hd₀ hdy)
    (by simpa only [sub_sub_sub_cancel_right] using dvd_sub hey he₀)

set_option maxHeartbeats 1000000 in
/-- Quadratic collisions cost at most the divisor count times the common
factor and the square root of the largest square divisor. -/
theorem collision_card_le (hm : N.Monic) (h : F[X]) {x : V F N.natDegree}
    (hx : x ∈ unitResidues N) :
    (((unitResidues N).filter fun y =>
      N ∣ h * (reciprocalSum N x.val - reciprocalSum N y.val)).card : ℝ) ≤
        ((monicDivisors N).card : ℝ) * xi h N ^ 2 := by
  let H := content N h
  let R := N / H
  have hc := (content_spec hm h).1
  have hh : H.Monic := ((mem_monicDivisors_iff hm.ne_zero).mp hc).1
  obtain ⟨hr,hn,_⟩ := div_monic_of_mem_monicDivisors hm hc
  let T := (unitResidues N).filter fun y =>
    N ∣ h * (reciprocalSum N x.val - reciprocalSum N y.val)
  let p (y : V F N.natDegree) := content R (x.val - y.val)
  have hmap : ∀ y ∈ T, p y ∈ monicDivisors N := by
    intro y _
    obtain ⟨hd,hdr⟩ := (mem_monicDivisors_iff hr.ne_zero).mp (content_spec hr (x.val - y.val)).1
    exact (mem_monicDivisors_iff hm.ne_zero).mpr
      ⟨hd,hdr.trans ((dvd_mul_left R H).trans (dvd_of_eq hn))⟩
  have hcard : T.card ≤ (monicDivisors N).card * Fintype.card F ^ (H.natDegree + squareDegree N) := by
    calc
      T.card = ∑ _y ∈ T, (1 : ℕ) := by simp
      _ = ∑ D ∈ monicDivisors N, (T.filter fun y => p y = D).card := by
        rw [← sum_fiberwise_of_maps_to hmap]
        simp
      _ ≤ ∑ _D ∈ monicDivisors N, Fintype.card F ^ (H.natDegree + squareDegree N) := by
        refine sum_le_sum fun D _ => card_quadratic_block (D := D) hm hh hr hn x.val
          (polyModInv N x.val) _ ?_
        intro y hy
        obtain ⟨hyT,heq⟩ := mem_filter.mp hy
        obtain ⟨hyU,hcol⟩ := mem_filter.mp hyT
        exact ⟨strip_content hm (quadratic_dvd (mem_filter.mp hx).2 (mem_filter.mp hyU).2 hcol),heq⟩
      _ = _ := by rw [sum_const, smul_eq_mul]
  rw [xi_sq, ← pow_add, ← Nat.cast_pow, ← Nat.cast_mul]
  exact Nat.cast_le.mpr hcard

end FruitG1Affine.Horizontal
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.Horizontal

open Conjectures.Goldbach.DswProp26Analytic

variable {F : Type*} [Field F] [Fintype F] {h : F[X]}

lemma multiple_mass (d : ℕ) {D : F[X]} (hd : D.Monic) :
    (∑ N : M F d, if D ∣ N.val then (Fintype.card F : ℝ) ^ D.natDegree else 0) ≤
      (Fintype.card F : ℝ) ^ d := by
  by_cases hle : D.natDegree ≤ d
  · rw [← sum_filter, sum_const, nsmul_eq_mul, card_M_dvd_eq hd hle,
      Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hle]
  · have hno (N : M F d) : ¬ D ∣ N.val := by
      intro hdiv
      exact hle ((natDegree_le_of_dvd hdiv N.property.1.ne_zero).trans_eq N.property.2)
    simp only [hno, ite_false, sum_const_zero]
    positivity

theorem content_mass_le (hh : h ≠ 0) (d : ℕ) :
    (∑ N : M F d, (Fintype.card F : ℝ) ^ (content N.val h).natDegree) ≤
      ((monicDivisors h).card : ℝ) * (Fintype.card F : ℝ) ^ d := by
  let q : ℝ := Fintype.card F
  calc
    _ ≤ ∑ N : M F d, ∑ D ∈ monicDivisors h, if D ∣ N.val then q ^ D.natDegree else 0 := by
      refine sum_le_sum fun N _ => ?_
      obtain ⟨hc,hch,_⟩ := content_spec N.property.1 h
      obtain ⟨hcm,hcn⟩ := (mem_monicDivisors_iff N.property.1.ne_zero).mp hc
      have hmem := (mem_monicDivisors_iff hh).mpr ⟨hcm,hch⟩
      refine le_trans ?_
        (single_le_sum (f := fun D : F[X] => if D ∣ N.val then q ^ D.natDegree else 0)
          (fun _ _ => by split <;> positivity) hmem)
      exact (ite_eq_left hcn).symm.le
    _ ≤ ∑ _D ∈ monicDivisors h, q ^ d := by
      rw [sum_comm]
      exact sum_le_sum fun D hD => multiple_mass d ((mem_monicDivisors_iff hh).mp hD).1
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private lemma square_mass_at_degree (F : Type*) [Field F] [Fintype F] (d b : ℕ) :
    (∑ N : M F d, ∑ B : M F b,
        if B.val ^ 2 ∣ N.val then (Fintype.card F : ℝ) ^ b else 0) ≤
      (Fintype.card F : ℝ) ^ d := by
  let q : ℝ := Fintype.card F
  have hpos : 0 < q := by dsimp only [q]; positivity
  apply le_of_mul_le_mul_left _ (pow_pos hpos b)
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _B : M F b, q ^ d := by
      refine sum_le_sum fun B _ => ?_
      have h := multiple_mass d (B.property.1.pow 2)
      rw [natDegree_pow, B.property.2, two_mul, pow_add] at h
      simpa only [mul_sum, mul_ite, mul_zero, q] using h
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, card_M, Nat.cast_pow]

theorem square_mass_le (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (∑ N : M F d, (Fintype.card F : ℝ) ^ squareDegree N.val) ≤
      (↑(d / 2 + 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ d := by
  let q : ℝ := Fintype.card F
  calc
    _ ≤ ∑ N : M F d, ∑ b ∈ range (d / 2 + 1), ∑ B : M F b,
        if B.val ^ 2 ∣ N.val then q ^ b else 0 := by
      refine sum_le_sum fun N _ => ?_
      obtain ⟨P,hp,hp2,hdeg⟩ := squareDegree_spec N.property.1.ne_zero
      have hle := natDegree_le_of_dvd hp2 N.property.1.ne_zero
      rw [natDegree_pow, N.property.2] at hle
      have hmem : P.natDegree ∈ range (d / 2 + 1) := mem_range.mpr (by omega)
      rw [← hdeg]
      refine le_trans ?_ (single_le_sum (f := fun b => ∑ B : M F b,
          if B.val ^ 2 ∣ N.val then q ^ b else 0)
        (fun _ _ => sum_nonneg fun _ _ => by split <;> positivity) hmem)
      have hB : (⟨P,hp,rfl⟩ : M F P.natDegree) ∈ univ := mem_univ _
      refine le_trans ?_ (single_le_sum (f := fun B : M F P.natDegree =>
        if B.val ^ 2 ∣ N.val then q ^ P.natDegree else 0)
        (fun _ _ => by split <;> positivity) hB)
      exact (ite_eq_left hp2).symm.le
    _ ≤ ∑ _b ∈ range (d / 2 + 1), q ^ d := by
      rw [sum_comm]
      exact sum_le_sum fun b _ => square_mass_at_degree F d b
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]

theorem xi_sum_le (hh : h ≠ 0) (d : ℕ) :
    (∑ N : M F d, xi h N.val) ≤ (Fintype.card F : ℝ) ^ d *
      Real.sqrt (((monicDivisors h).card : ℝ) * ↑(d / 2 + 1 : ℕ)) := by
  let q : ℝ := Fintype.card F
  let c (N : M F d) := q ^ (content N.val h).natDegree
  let s (N : M F d) := q ^ squareDegree N.val
  have hc (N : M F d) : 0 ≤ c N := by dsimp [c, q]; positivity
  have hs (N : M F d) : 0 ≤ s N := by dsimp [s, q]; positivity
  have he (N : M F d) : xi h N.val = Real.sqrt (c N) * Real.sqrt (s N) :=
    Real.sqrt_mul (hc N) (s N)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun N => Real.sqrt (c N)) (fun N => Real.sqrt (s N))
  simp_rw [show ∀ N, Real.sqrt (c N) ^ 2 = c N from fun N => Real.sq_sqrt (hc N),
    show ∀ N, Real.sqrt (s N) ^ 2 = s N from fun N => Real.sq_sqrt (hs N)] at hcs
  rw [← Real.sqrt_sq (sum_nonneg fun N _ => xi_nonneg h N.val)]
  simp_rw [he]
  refine (Real.sqrt_le_sqrt (hcs.trans (mul_le_mul (content_mass_le hh d) (square_mass_le F d)
    (sum_nonneg fun N _ => hs N) (by positivity)))).trans_eq ?_
  rw [show ((monicDivisors h).card : ℝ) * (Fintype.card F : ℝ) ^ d *
      (↑(d / 2 + 1 : ℕ) * (Fintype.card F : ℝ) ^ d) =
      ((Fintype.card F : ℝ) ^ d) ^ 2 * (((monicDivisors h).card : ℝ) * ↑(d / 2 + 1 : ℕ)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

def divisorMax (F : Type*) [Field F] [Fintype F] (d : ℕ) : ℕ :=
  (univ : Finset (M F d)).sup fun N => (monicDivisors N.val).card

lemma le_divisorMax {N : F[X]} {d : ℕ} (hn : N ∈ M F d) :
    (monicDivisors N).card ≤ divisorMax F d :=
  Finset.le_sup (f := fun P : M F d => (monicDivisors P.val).card) (mem_univ ⟨N,hn⟩)

theorem divisorMax_le {d : ℕ} {C : ℝ}
    (hC : ∀ N : M F d, ((monicDivisors N.val).card : ℝ) ≤ C) :
    (divisorMax F d : ℝ) ≤ C := by
  have hne : (univ : Finset (M F d)).Nonempty :=
    ⟨⟨X ^ d, monic_X_pow d, natDegree_X_pow d⟩,mem_univ _⟩
  obtain ⟨N,_,hN⟩ := exists_max_image _ (fun P : M F d => (monicDivisors P.val).card) hne
  exact (Nat.cast_le.mpr (show divisorMax F d ≤ (monicDivisors N.val).card
    from Finset.sup_le hN)).trans (hC N)

theorem sum_products_le (a k : ℕ) (g : F[X] → ℝ) (hg : ∀ N : M F (a + k), 0 ≤ g N.val) :
    (∑ A : M F a, ∑ s : M F k, g (A.val * s.val)) ≤
      (divisorMax F (a + k) : ℝ) * ∑ N : M F (a + k), g N.val := by
  let p (t : M F a × M F k) : M F (a + k) :=
    ⟨t.1.val * t.2.val, t.1.property.1.mul t.2.property.1, by
      rw [t.1.property.1.natDegree_mul t.2.property.1, t.1.property.2, t.2.property.2]⟩
  have hcard (N : M F (a + k)) :
      (univ.filter fun t => p t = N).card ≤ divisorMax F (a + k) := by
    refine le_trans ?_ (le_divisorMax N.property)
    refine card_le_card_of_injOn (fun t => t.1.val) ?_ ?_
    · intro t ht
      have htN : p t = N := (mem_filter.mp ht).2
      have he : t.1.val * t.2.val = N.val := congrArg Subtype.val htN
      exact (mem_monicDivisors_iff N.property.1.ne_zero).mpr ⟨t.1.property.1, t.2.val, he.symm⟩
    · intro t ht u hu he
      have heq : t.1.val * t.2.val = u.1.val * u.2.val :=
        congrArg Subtype.val ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
      have hA : t.1.val = u.1.val := he
      rw [hA] at heq
      exact Prod.ext (Subtype.ext hA) (Subtype.ext (mul_left_cancel₀ u.1.property.1.ne_zero heq))
  rw [← Fintype.sum_prod_type' (fun A : M F a => fun s : M F k => g (A.val * s.val))]
  exact sum_on_fibers_le univ univ p (fun N => g N.val) (fun _ _ => mem_univ _)
    (fun N _ => hg N) (fun N _ => Nat.cast_le.mpr (hcard N))

theorem xi_sum_products_le (hh : h ≠ 0) (a k : ℕ) :
    (∑ A : M F a, ∑ s : M F k, xi h (A.val * s.val)) ≤
      (divisorMax F (a + k) : ℝ) * ((Fintype.card F : ℝ) ^ (a + k) *
        Real.sqrt (((monicDivisors h).card : ℝ) * ↑((a + k) / 2 + 1 : ℕ))) :=
  (sum_products_le a k (xi h) (fun _ => xi_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left (xi_sum_le hh (a + k)) (by positivity))

end FruitG1Affine.Horizontal
end
end
