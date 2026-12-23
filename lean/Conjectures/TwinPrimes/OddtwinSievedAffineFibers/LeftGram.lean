import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.CuspBase
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.SharpWeight
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Selberg
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final03

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure CGU
open FruitG1Affine.Cusp FruitG1Affine.Dispersion

noncomputable section
namespace FruitG1Affine.LeftGram

variable {F : Type} [Field F]


/-- The two high parts of the translation, in integral coordinates. -/
def Link (c : F[X]) {f : ℕ} (y y' : Fin f → F) (E A : F[X]) : Prop :=
  c ∣ A * E - 1 ∧
    let u := c * PP f 1 y + (E - 1) * X^f
    let v := c * PP f 1 y' - (A - 1) * X^f
    u ∈ degreeLT F f ∧ v ∈ degreeLT F f ∧
      (u - v) * X^f - u * v ∈ degreeLT F (f + c.natDegree)

def Rel (c : F[X]) {f : ℕ} (y y' : Fin f → F) : Prop :=
  ∃ E A : F[X], Link c y y' E A

lemma mem_lt_iff {p : F[X]} (hp : p ≠ 0) {k : ℕ} :
    p ∈ degreeLT F k ↔ p.natDegree < k := by
  rw [mem_degreeLT, degree_eq_natDegree hp, Nat.cast_lt]

lemma mul_lt_iff {c : F[X]} (hc : c ≠ 0) (p : F[X]) (k : ℕ) :
    c * p ∈ degreeLT F (k + c.natDegree) ↔ p ∈ degreeLT F k := by
  by_cases hp : p = 0
  · simp [hp]
  rw [mem_lt_iff (mul_ne_zero hc hp), mem_lt_iff hp, natDegree_mul hc hp]
  omega

lemma mul_short_iff {c : F[X]} (hc : c ≠ 0) (p : F[X]) (k : ℕ) :
    c * p ∈ degreeLT F k ↔ p ∈ degreeLT F (k - c.natDegree) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [mem_lt_iff (mul_ne_zero hc hp), mem_lt_iff hp, natDegree_mul hc hp]
  omega

lemma eq_of_small_mul {p q : F[X]} {k : ℕ}
    (h : (p - q) * X^k ∈ degreeLT F k) : p = q := by
  apply sub_eq_zero.mp
  exact (mem_V_zero_iff F).mp (LT_of_X_pow_mul _ 0 k (by simpa using h))

lemma eq_of_shift {p q a : F[X]} {k : ℕ}
    (hp : a + (p - 1) * X^k ∈ degreeLT F k)
    (hq : a + (q - 1) * X^k ∈ degreeLT F k) : p = q := by
  apply eq_of_small_mul (k := k)
  convert (degreeLT F k).sub_mem hp hq using 1
  ring

lemma PP_inj {f : ℕ} {y z : Fin f → F} (h : PP f 1 y = PP f 1 z) : y = z := by
  funext i
  rw [← qb_PP_coeff_at f y i, h, qb_PP_coeff_at]

lemma link_uniq {f : ℕ} {c E A E' A' : F[X]} {y y' : Fin f → F}
    (h : Link c y y' E A) (h' : Link c y y' E' A') : E = E' ∧ A = A' := by
  refine ⟨eq_of_shift h.2.1 h'.2.1, eq_of_small_mul (k := f) ?_⟩
  convert (degreeLT F f).sub_mem h'.2.2.1 h.2.2.1 using 1
  ring

private lemma inv_test {f : ℕ} (y : Fin f → F) :
    (test f (-1) y)⁻¹ =
      !![algebraMap F[X] (RatFunc F) (X^f), algebraMap F[X] (RatFunc F) (PP f 1 y);
         0, 1] := by
  apply Matrix.inv_eq_left_inv
  unfold test
  rw [ed_y_eq, ed_PP_neg, map_neg, map_pow]
  have ut := ed_ut (F := F) f
  rw [RatFunc.algebraMap_X] at ut
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ut]
  linear_combination -(algebraMap F[X] (RatFunc F) (PP f 1 y)) * ut

/-- The four entries after clearing the common denominator. -/
def Fits (c E A b : F[X]) {f : ℕ} (y y' : Fin f → F) : Prop :=
  c ∈ degreeLT F f ∧
  c * PP f 1 y + (E - 1) * X^f ∈ degreeLT F f ∧
  c * PP f 1 y' - (A - 1) * X^f ∈ degreeLT F f ∧
  b * X^f * X^f + PP f 1 y' * (c * PP f 1 y + E * X^f) -
    A * PP f 1 y * X^f ∈ degreeLT F f

set_option maxHeartbeats 4000000 in
lemma fits_iff {f : ℕ} (g : Matrix (Fin 2) (Fin 2) F[X]) (y y' : Fin f → F) :
    qK ((test f (-1) y')⁻¹ * (g.map (algebraMap F[X] (RatFunc F))) * test f (-1) y) ↔
      Fits (-g 1 0) (g 1 1) (g 0 0) (g 0 1) y y' := by
  let a := algebraMap F[X] (RatFunc F)
  let M := (test f (-1) y')⁻¹ * (g.map a) * test f (-1) y - 1
  let c := -g 1 0
  let u := c * PP f 1 y + (g 1 1 - 1) * X^f
  let v := c * PP f 1 y' - (g 0 0 - 1) * X^f
  let J := g 0 1 * X^f * X^f + PP f 1 y' * (c * PP f 1 y + g 1 1 * X^f) -
    g 0 0 * PP f 1 y * X^f
  have ut : a X ^ f * tt^f = 1 := ed_ut f
  have h00 : M 0 0 = a (-v) * tt^f := by
    unfold M v c
    rw [inv_test]
    simp only [test, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    simp [a] at ut ⊢
    linear_combination ut
  have h10 : M 1 0 = a (-c) * tt^f := by
    unfold M c
    rw [inv_test]
    simp only [test, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    simp
  have h11 : M 1 1 = a u * tt^f := by
    unfold M u c
    rw [inv_test]
    unfold test
    rw [ed_y_eq, ed_PP_neg]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    simp [a] at ut ⊢
    linear_combination -(algebraMap F[X] (RatFunc F) (g 1 1) - 1) * ut
  have h01 : M 0 1 = a J * tt^f := by
    unfold M J c
    rw [inv_test]
    unfold test
    rw [ed_y_eq, ed_PP_neg]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    simp [a] at ut ⊢
    linear_combination -(algebraMap F[X] (RatFunc F) (g 0 1) * RatFunc.X^f +
      algebraMap F[X] (RatFunc F) (PP f 1 y') * algebraMap F[X] (RatFunc F) (g 1 1)) * ut
  change (∀ i j, qsm (M i j)) ↔ _
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two, h00, h01, h10, h11]
  change (qsm (algebraMap F[X] (RatFunc F) (-v) * tt^f) ∧
    qsm (algebraMap F[X] (RatFunc F) J * tt^f)) ∧
    (qsm (algebraMap F[X] (RatFunc F) (-c) * tt^f) ∧
    qsm (algebraMap F[X] (RatFunc F) u * tt^f)) ↔
    c ∈ degreeLT F f ∧ u ∈ degreeLT F f ∧ v ∈ degreeLT F f ∧ J ∈ degreeLT F f
  simp only [qsm, ed_sm_iff, Submodule.neg_mem_iff]
  tauto

lemma fits_link {f : ℕ} {c E A b : F[X]} {y y' : Fin f → F}
    (hc : c ≠ 0) (hd : A * E + b * c = 1) :
    Fits c E A b y y' ↔ c ∈ degreeLT F f ∧ Link c y y' E A := by
  have he : A * E - 1 = c * (-b) := by linear_combination hd
  let u := c * PP f 1 y + (E - 1) * X^f
  let v := c * PP f 1 y' - (A - 1) * X^f
  let J := b * X^f * X^f + PP f 1 y' * (c * PP f 1 y + E * X^f) -
    A * PP f 1 y * X^f
  have heq : (u - v) * X^f - u * v = c * (-J) := by
    unfold u v J
    linear_combination (X^f)^2 * hd
  unfold Fits Link
  dsimp only
  rw [he, heq, mul_lt_iff hc, Submodule.neg_mem_iff]
  simp only [dvd_mul_right, true_and]
  rfl

lemma fits_zero {f : ℕ} {E A b : F[X]} {y y' : Fin f → F} :
    Fits 0 E A b y y' ↔ E = 1 ∧ A = 1 ∧ b = 0 ∧ y = y' := by
  constructor
  · rintro ⟨_,h₁,h₂,h₃⟩
    have e : E = 1 := eq_of_small_mul (k := f) (by simpa using h₁)
    have a : A = 1 := eq_of_small_mul (k := f) (by simpa using h₂)
    subst E A
    have h : b * X^f + PP f 1 y' - PP f 1 y = 0 := by
      apply (mem_V_zero_iff F).mp
      apply LT_of_X_pow_mul _ 0 f
      rw [zero_add]
      convert h₃ using 1
      ring
    have hb : b = 0 := by
      apply (mem_V_zero_iff F).mp
      apply LT_of_X_pow_mul _ 0 f
      rw [zero_add, show b * X^f = PP f 1 y - PP f 1 y' by linear_combination h]
      exact (V F f).sub_mem (PP_mem' _ _ _) (PP_mem' _ _ _)
    subst b
    simp only [zero_mul, zero_add, sub_eq_zero] at h
    exact ⟨rfl,rfl,rfl,PP_inj h.symm⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    simp [Fits]

end FruitG1Affine.LeftGram
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure CGU
open FruitG1Affine.Cusp FruitG1Affine.Dispersion

noncomputable section
namespace FruitG1Affine.LeftGram

variable {F : Type} [Field F]


variable {f : ℕ} {y y' : Fin f → F} {L Q : F[X]}

private lemma sg_prop (g : Sg L (test f (-1) y') (test f (-1) y)) :
    g.val 0 0 * g.val 1 1 + g.val 0 1 * (-g.val 1 0) = 1 ∧
    L ∣ -g.val 1 0 ∧ Fits (-g.val 1 0) (g.val 1 1) (g.val 0 0) (g.val 0 1) y y' := by
  refine ⟨?_,dvd_neg.mpr g.property.2.1, (fits_iff _ _ _).mp g.property.2.2⟩
  simpa only [Matrix.det_fin_two, mul_neg, sub_eq_add_neg] using g.property.1

private lemma sg_unique (g g' : Sg L (test f (-1) y') (test f (-1) y))
    (he : -g.val 1 0 = -g'.val 1 0) : g = g' := by
  obtain ⟨hd,_,hg⟩ := sg_prop g
  obtain ⟨hd',_,hg'⟩ := sg_prop g'
  rw [he] at hd hg
  have h10 := neg_inj.mp he
  obtain ⟨h11,h00,h01⟩ : g.val 1 1 = g'.val 1 1 ∧ g.val 0 0 = g'.val 0 0 ∧
      g.val 0 1 = g'.val 0 1 := by
    by_cases hc : -g'.val 1 0 = 0
    · rw [hc, fits_zero] at hg hg'
      exact ⟨hg.1.trans hg'.1.symm,hg.2.1.trans hg'.2.1.symm,
        hg.2.2.1.trans hg'.2.2.1.symm⟩
    have hh := link_uniq ((fits_link hc hd).mp hg).2 ((fits_link hc hd').mp hg').2
    refine ⟨hh.1,hh.2,mul_right_cancel₀ hc ?_⟩
    rw [hh.1,hh.2] at hd
    exact add_left_cancel (hd.trans hd'.symm)
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma sg_exists {c : F[X]} (h : L ∣ c) (hlt : c ∈ degreeLT F f)
    (hr : if c = 0 then y = y' else Rel c y y') :
    ∃ g : Sg L (test f (-1) y') (test f (-1) y), -g.val 1 0 = c := by
  obtain ⟨A,b,E,hd,hf⟩ : ∃ A b E : F[X], A * E + b * c = 1 ∧ Fits c E A b y y' := by
    split at hr
    · subst c
      exact ⟨1,0,1,by ring,fits_zero.mpr ⟨rfl,rfl,rfl,hr⟩⟩
    · rename_i hc
      obtain ⟨E,A,hEA⟩ := hr
      obtain ⟨r,hr⟩ := hEA.1
      have hd : A * E + -r * c = 1 := by linear_combination hr
      exact ⟨A,-r,E,hd,(fits_link hc hd).mpr ⟨hlt,hEA⟩⟩
  let g : Matrix (Fin 2) (Fin 2) F[X] := !![A,b;-c,E]
  have ht : -g 1 0 = c := neg_neg c
  refine ⟨⟨g,?_,dvd_neg.mpr h,(fits_iff _ _ _).mpr ?_⟩, ht⟩
  · simp [g,Matrix.det_fin_two,hd]
  · rw [ht]
    exact hf

variable [Fintype F]

private def slots (L Q : F[X]) (y y' : Fin f → F) : Finset (V F (f-Q.natDegree)) :=
  univ.filter fun s =>
    if s.val = 0 then y = y' else L ∣ Q * s.val ∧ Rel (Q * s.val) y y'

private lemma mem_slots (hQ : Q ≠ 0) {s : V F (f-Q.natDegree)} :
    s ∈ slots L Q y y' ↔ L ∣ Q * s.val ∧
      (if Q * s.val = 0 then y = y' else Rel (Q * s.val) y y') := by
  by_cases hs : s = 0
  · simp [slots, hs]
  · have hn : s.val ≠ 0 := fun e => hs (Subtype.ext e)
    simp [slots, hs, hn, hQ]

theorem card_sg (L Q : F[X]) (hQ : Q ≠ 0) (hQL : Q ∣ L)
    {f : ℕ} (y y' : Fin f → F) :
    Nat.card (Sg L (test f (-1) y') (test f (-1) y)) =
      (if y = y' then 1 else 0) +
      ∑ S ∈ frequencies F (f - Q.natDegree),
        if L ∣ Q * S.val ∧ Rel (Q * S.val) y y' then 1 else 0 := by
  let G := Sg L (test f (-1) y') (test f (-1) y)
  let T := slots L Q y y'
  have assign (g : G) : ∃ s : T, -g.val 1 0 = Q * s.val.val := by
    obtain ⟨hd,hl,hg⟩ := sg_prop g
    obtain ⟨a,ha⟩ := hQL.trans hl
    have hm : a ∈ V F (f-Q.natDegree) := (mul_short_iff hQ a f).mp (ha ▸ hg.1)
    refine ⟨⟨⟨a,hm⟩,(mem_slots hQ).mpr ?_⟩,ha⟩
    change L ∣ Q * a ∧ (if Q * a = 0 then y = y' else Rel (Q * a) y y')
    rw [← ha]
    refine ⟨hl,?_⟩
    split
    · rename_i he
      rw [he, fits_zero] at hg
      exact hg.2.2.2
    · rename_i hn
      exact ⟨_,_,((fits_link hn hd).mp hg).2⟩
  choose φ hφ using assign
  have bij : Function.Bijective φ := by
    constructor
    · intro g g' he
      exact sg_unique g g' (by rw [hφ, hφ, he])
    · intro s
      have hs := (mem_slots hQ).mp s.property
      obtain ⟨g,hg⟩ := sg_exists hs.1 ((mul_short_iff hQ _ _).mpr s.val.property) hs.2
      exact ⟨g,Subtype.ext (Subtype.ext (mul_left_cancel₀ hQ ((hφ g).symm.trans hg)))⟩
  rw [Nat.card_congr (Equiv.ofBijective φ bij), Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [show T.card = ∑ _s ∈ T, (1:ℕ) by simp]
  unfold T slots frequencies
  rw [sum_filter, sum_filter]
  conv_lhs => rw [← add_sum_erase _ _ (mem_univ (0 : V F (f-Q.natDegree)))]
  have he : (univ : Finset (V F (f-Q.natDegree))).erase 0 =
      univ.filter (fun s => s.val ≠ 0) := by
    ext s
    simp
  rw [he, sum_filter]
  simp only [Submodule.coe_zero, ↓reduceIte]
  refine congrArg ((if y = y' then 1 else 0) + ·) ?_
  apply sum_congr rfl
  intro s _
  by_cases hs : s.val = 0 <;> simp [hs]

theorem leftGram_eq (L Q : F[X]) (hQ : Q ≠ 0) (hQL : Q ∣ L)
    {f : ℕ} (w : (Fin f → F) → ℂ) :
    leftGram L w = (∑ y, conj (w y) * w y) +
      ∑ S ∈ frequencies F (f - Q.natDegree), ∑ y, ∑ y',
        if L ∣ Q * S.val ∧ Rel (Q * S.val) y y'
          then conj (w y') * w y else 0 := by
  unfold leftGram
  rw [sum_comm]
  simp_rw [card_sg L Q hQ hQL, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, add_mul, sum_mul, sum_add_distrib, ite_mul, zero_mul, one_mul]
  congr 1
  · simp
  · simp_rw [show ∀ y : Fin f → F,
      (∑ y', ∑ S ∈ frequencies F (f-Q.natDegree),
        if L ∣ Q * S.val ∧ Rel (Q * S.val) y y' then conj (w y') * w y else 0) =
      ∑ S ∈ frequencies F (f-Q.natDegree), ∑ y',
        if L ∣ Q * S.val ∧ Rel (Q * S.val) y y' then conj (w y') * w y else 0 from
      fun _ => sum_comm]
    exact sum_comm

omit [Fintype F] in
lemma small_dvd {c a : F[X]} (h : a ∈ degreeLT F c.natDegree) (hd : c ∣ a) : a = 0 := by
  by_contra ha
  exact (not_lt_of_ge (natDegree_le_of_dvd hd ha)) ((mem_lt_iff ha).mp h)

omit [Fintype F] in
lemma link_degs {c E A : F[X]} (hc : c ≠ 0) (h : Link c y y' E A) :
    E - 1 ∈ degreeLT F c.natDegree ∧ A - 1 ∈ degreeLT F c.natDegree := by
  have m (z : Fin f → F) : c * PP f 1 z ∈ degreeLT F (c.natDegree + f) := by
    rw [add_comm]
    exact (mul_lt_iff hc _ f).mpr (PP_mem' _ _ _)
  constructor
  · apply LT_of_X_pow_mul _ _ f
    simpa using (degreeLT F _).sub_mem
      (LT_mono (Nat.le_add_left _ c.natDegree) h.2.1) (m y)
  · apply LT_of_X_pow_mul _ _ f
    simpa using (degreeLT F _).sub_mem (m y')
      (LT_mono (Nat.le_add_left _ c.natDegree) h.2.2.1)

omit [Fintype F] in
lemma link_sameA {c E A B : F[X]} (hc : c ≠ 0) {z z' : Fin f → F}
    (h : Link c y y' E A) (h' : Link c z z' E B) : A = B := by
  apply sub_eq_zero.mp
  apply small_dvd (c := c)
  · simpa only [sub_sub_sub_cancel_right] using
      (degreeLT F _).sub_mem (link_degs hc h).2 (link_degs hc h').2
  have h₁ := dvd_mul_of_dvd_right h.1 B
  have h₂ := dvd_mul_of_dvd_right h'.1 A
  convert dvd_sub h₁ h₂ using 1
  ring

omit [Fintype F] in
lemma rel_symm {c : F[X]} (h : Rel c y y') : Rel (-c) y' y := by
  obtain ⟨E,A,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨A,E,?_,?_,?_,?_⟩
  · rw [neg_dvd, mul_comm]
    exact h₁
  · convert (degreeLT F f).neg_mem h₃ using 1
    ring
  · convert (degreeLT F f).neg_mem h₂ using 1
    ring
  · rw [natDegree_neg]
    convert h₄ using 1
    ring

omit [Fintype F] in
lemma rel_unique {c : F[X]} (hc : c ≠ 0) {z : Fin f → F}
    (h : Rel c y y') (h' : Rel c y z) : y' = z := by
  obtain ⟨E,A,h⟩ := h
  obtain ⟨E',A',h'⟩ := h'
  have he : E = E' := eq_of_shift h.2.1 h'.2.1
  subst E'
  have ha := link_sameA hc h h'
  subst A'
  let u := c * PP f 1 y + (E - 1) * X^f
  obtain ⟨hm,hd⟩ := monic_of_sub f (X^f + u) (by simpa using h.2.1)
  have hv : c * (PP f 1 y' - PP f 1 z) ∈ degreeLT F c.natDegree := by
    apply LT_of_monic_mul _ _ _ _ hm hd
    convert (degreeLT F _).sub_mem h'.2.2.2 h.2.2.2 using 1
    unfold u
    ring
  exact PP_inj (sub_eq_zero.mp ((mul_eq_zero.mp (small_dvd hv (dvd_mul_right _ _))).resolve_left hc))

def corr (c : F[X]) (w : (Fin f → F) → ℂ) : ℝ :=
  ∑ y, ∑ y', if Rel c y y' then ‖w y‖ * ‖w y'‖ else 0

theorem leftGram_norm_le (L Q : F[X]) (hQ : Q ≠ 0) (hQL : Q ∣ L)
    (w : (Fin f → F) → ℂ) :
    ‖leftGram L w‖ ≤ (∑ y, ‖w y‖ ^ 2) +
      ∑ S ∈ frequencies F (f - Q.natDegree), corr (Q * S.val) w := by
  rw [leftGram_eq L Q hQ hQL]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (norm_sum_le _ _).trans
    simp [sq]
  · apply (norm_sum_le _ _).trans
    refine sum_le_sum fun s _ => (norm_sum_le _ _).trans ?_
    refine sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
    refine sum_le_sum fun b _ => ?_
    by_cases he : Rel (Q * s.val) a b
    · by_cases h : L ∣ Q * s.val <;> simp [he,h,mul_comm]
      positivity
    · simp [he]

omit [Fintype F] in
private lemma unique_sum {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p]
    (hu : ∀ i j, p i → p j → i = j) {a : ℝ} (ha : 0 ≤ a) :
    (∑ i, if p i then a else 0) ≤ a := by
  by_cases h : ∃ i, p i
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i, ite_eq_left hi]
    · intro j _ hn
      exact ite_eq_right fun hj => hn (hu _ _ hj hi)
    · simp
  · simp [not_exists.mp h,ha]

lemma corr_le {c : F[X]} (hc : c ≠ 0) (w : (Fin f → F) → ℂ) :
    corr c w ≤ ∑ y, ‖w y‖ ^ 2 := by
  have h₁ : (∑ y, ∑ y', if Rel c y y' then ‖w y‖ ^ 2 else 0) ≤
      ∑ y, ‖w y‖ ^ 2 :=
    sum_le_sum fun y _ => unique_sum _ (fun _ _ => rel_unique hc) (sq_nonneg _)
  have h₂ : (∑ y, ∑ y', if Rel c y y' then ‖w y'‖ ^ 2 else 0) ≤
      ∑ y, ‖w y‖ ^ 2 := by
    rw [sum_comm]
    exact sum_le_sum fun y _ => unique_sum _
      (fun _ _ h h' => rel_unique (neg_ne_zero.mpr hc) (rel_symm h) (rel_symm h')) (sq_nonneg _)
  suffices 2 * corr c w ≤ (∑ y, ‖w y‖ ^ 2) + ∑ y, ‖w y‖ ^ 2 by linarith
  refine le_trans ?_ (add_le_add h₁ h₂)
  unfold corr
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => sum_le_sum fun y' _ => ?_
  by_cases he : Rel c y y'
  · simp only [he, ite_true]
    nlinarith [sq_nonneg (‖w y‖ - ‖w y'‖)]
  · simp [he]

theorem leftGram_le (L Q : F[X]) (hQ : Q ≠ 0) (hQL : Q ∣ L)
    {f : ℕ} (w : (Fin f → F) → ℂ) :
    ‖leftGram L w‖ ≤ (Fintype.card F : ℝ) ^ (f - Q.natDegree) * ∑ y, ‖w y‖ ^ 2 := by
  apply (leftGram_norm_le L Q hQ hQL w).trans
  let d := f-Q.natDegree
  let B := ∑ y, ‖w y‖ ^ 2
  have he : frequencies F d = univ.erase 0 := by
    ext s
    simp [frequencies]
  refine le_trans (b := B + ∑ _s ∈ frequencies F d, B) ?_ ?_
  · exact add_le_add le_rfl (sum_le_sum fun s hs =>
      corr_le (mul_ne_zero hQ (mem_filter.mp hs).2) w)
  · rw [he, add_sum_erase _ (fun _ => B) (mem_univ _), sum_const,
      card_univ,card_V,nsmul_eq_mul,Nat.cast_pow]

end FruitG1Affine.LeftGram

namespace FruitG1Affine.LeftGram

variable {F : Type} [Field F]


variable {n k f : ℕ} {c E A : F[X]} {y y' : Fin f → F}

lemma xrem (z : F[X]) (d : ℕ) :
    z - z /ₘ X^d * X^d ∈ degreeLT F d := by
  have he := modByMonic_add_div z (X^d)
  rw [mul_comm, ← eq_sub_of_add_eq he, mem_degreeLT]
  simpa only [degree_X_pow] using degree_modByMonic_lt z (monic_X_pow d)

lemma high_lt {z : F[X]} (h : z ∈ degreeLT F (k + n)) :
    z /ₘ X^n ∈ degreeLT F k := by
  apply LT_of_X_pow_mul _ k n
  simpa only [sub_sub_cancel] using
    (degreeLT F (k+n)).sub_mem h (LT_mono (Nat.le_add_left _ k) (xrem z n))

/-- Tail data for equal-width truncations. Here n is the degree of the lower-left entry. -/
def Tail (f n : ℕ) (e v : F[X]) : Prop :=
  ∃ u : F[X], u ∈ degreeLT F f ∧ v ∈ degreeLT F f ∧ u - e * X^n ∈ degreeLT F n ∧
    (u - v) * X^f - u * v ∈ degreeLT F (f+n)

def mate (f n : ℕ) (e : F[X]) : F[X] :=
  if h : ∃ v, Tail f n e v then h.choose else 0

lemma mate_mem (f n : ℕ) (e : F[X]) : mate f n e ∈ degreeLT F f := by
  unfold mate
  split
  · rename_i h
    obtain ⟨_,_,hv,_⟩ := h.choose_spec
    exact hv
  · exact (degreeLT F f).zero_mem

lemma tail_unique {e v v' : F[X]} (h : Tail f n e v) (h' : Tail f n e v') :
    v - v' ∈ degreeLT F n := by
  obtain ⟨u,hu,_,he,huv⟩ := h
  obtain ⟨u',_,hv',he',huv'⟩ := h'
  have hd : u - u' ∈ degreeLT F n := by
    simpa only [sub_sub_sub_cancel_right] using (V F n).sub_mem he he'
  have hb : X^f - v' ∈ degreeLT F (f+1) :=
    (degreeLT F _).sub_mem (by rw [mem_degreeLT, degree_X_pow, Nat.cast_lt]; omega)
      (LT_mono (Nat.le_succ f) hv')
  obtain ⟨hm,hdeg⟩ := monic_of_sub f (X^f + u) (by simpa using hu)
  apply LT_of_monic_mul _ _ _ _ hm hdeg
  convert (V F (f+n)).sub_mem (mul_mem_LT _ _ _ _ hb hd) ((V F _).sub_mem huv huv') using 1
  ring

lemma tail_mate {e v : F[X]} (h : Tail f n e v) :
    v - mate f n e ∈ degreeLT F n := by
  have he : ∃ v, Tail f n e v := ⟨v,h⟩
  rw [mate,dite_eq_left he]
  exact tail_unique h he.choose_spec

def Trunc (c : F[X]) {f : ℕ} (y y' : Fin f → F) (E A e : F[X]) : Prop :=
  Link c y y' E A ∧
    c * PP f 1 y + (E - 1) * X^f - e * X^c.natDegree ∈ degreeLT F c.natDegree

lemma trunc_exists (h : Rel c y y') (hf : k + c.natDegree = f) :
    ∃ (e : V F k) (E A : F[X]), Trunc c y y' E A e.val := by
  obtain ⟨E,A,h⟩ := h
  let u := c * PP f 1 y + (E - 1) * X^f
  have hu : u ∈ degreeLT F (k + c.natDegree) := by rw [hf]; exact h.2.1
  exact ⟨⟨_,high_lt hu⟩,E,A,h,xrem u c.natDegree⟩

lemma trunc_inj {e : F[X]} {z z' : Fin f → F} (hc : c ≠ 0)
    (h : Trunc c y y' E A e) (h' : Trunc c z z' E A e) :
    y = z ∧ y' = z' := by
  have hs : c * (PP f 1 y - PP f 1 z) ∈ degreeLT F c.natDegree := by
    simpa only [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub, mul_sub] using
      (V F _).sub_mem h.2 h'.2
  have he : y = z := PP_inj (sub_eq_zero.mp
    ((mul_eq_zero.mp (small_dvd hs (dvd_mul_right _ _))).resolve_left hc))
  subst z
  exact ⟨rfl,rel_unique hc ⟨_,_,h.1⟩ ⟨_,_,h'.1⟩⟩

lemma link_mem {p : F[X]} (hn : 0 < n) (h : p - 1 ∈ degreeLT F n) :
    p ∈ degreeLT F n := by
  have h1 : (1:F[X]) ∈ degreeLT F n := by rw [mem_lt_iff one_ne_zero,natDegree_one]; exact hn
  simpa using (V F n).add_mem h h1

def plusShift (f n : ℕ) (e a : F[X]) : F[X] :=
  a + (a * (e * X^n)) /ₘ X^f

def minusShift (f n : ℕ) (e a : F[X]) : F[X] :=
  a - (a * mate f n e) /ₘ X^f

lemma shift_degs {m : ℕ} {a e : F[X]} (ha : a ∈ V F m) (he : e ∈ V F k)
    (hf : k+n = f) :
    plusShift f n e a ∈ V F m ∧ minusShift f n e a ∈ V F m := by
  have hu : e * X^n ∈ degreeLT F f := hf ▸ X_pow_mul_LT e k n he
  have shift (v : F[X]) (hv : v ∈ degreeLT F f) : (a*v) /ₘ X^f ∈ V F m :=
    high_lt (mul_mem_LT _ _ _ _ (LT_mono (Nat.le_succ m) ha) hv)
  exact ⟨(V F m).add_mem ha (shift _ hu), (V F m).sub_mem ha (shift _ (mate_mem _ _ _))⟩

/-- With m = b-r, the top allowed degree is m-1. Only k=m-l-1
digits of the tail are needed for the two approximate identities. -/
lemma shift_err {m l : ℕ} {a v v₀ : F[X]} (ha : a ∈ V F m)
    (hv : v - v₀ ∈ degreeLT F n) (hs : m+n ≤ f+l+1) :
    a*v - (a*v₀) /ₘ X^f * X^f ∈ degreeLT F (l+1+f) := by
  have ha' : a ∈ degreeLT F (m-1+1) := LT_mono (by omega) ha
  have h := mul_mem_LT _ _ _ _ ha' hv
  by_cases hm : m = 0
  · subst m
    have hz := (mem_V_zero_iff F).mp ha
    simp [hz]
  convert (V F (l+1+f)).add_mem (LT_mono (by omega) h)
    (LT_mono (Nat.le_add_left _ _) (xrem (a*v₀) f)) using 1
  ring

lemma shift_pair {m l : ℕ} {a a' e : F[X]} (h : Trunc c y y' E A e)
    (ha : a ∈ V F m) (ha' : a' ∈ V F m) (hs : m+c.natDegree ≤ f+l+1) :
    c * (a * PP f 1 y) - (plusShift f c.natDegree e a - a * E) * X^f ∈ V F (l+1+f) ∧
    c * (a' * PP f 1 y') - (a' * A - minusShift f c.natDegree e a') * X^f ∈ V F (l+1+f) := by
  let v := c * PP f 1 y' - (A - 1) * X^f
  have hv : Tail f c.natDegree e v := ⟨_, h.1.2.1, h.1.2.2.1, h.2, h.1.2.2.2⟩
  constructor
  · unfold plusShift
    convert shift_err ha h.2 hs using 1
    ring
  · unfold minusShift
    convert shift_err ha' (tail_mate hv) hs using 1
    unfold v
    ring

end FruitG1Affine.LeftGram
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure CGU
open FruitG1Affine.Cusp FruitG1Affine.Dispersion FruitG1Affine.Selberg FruitG1Affine.SharpWeight FruitG1Affine.Collapse
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Final

noncomputable section
namespace FruitG1Affine.LeftGram

variable {F : Type} [Field F]


variable {f H r : ℕ}

lemma evalHead_eq (ψ : AddChar F ℂ) (hf : 0 < f) (A : F[X]) (y : Fin f → F) :
    evalHead ψ A y = residueChar F ψ (X^f) (A * PP f 1 y) := by
  unfold evalHead residueChar residueCoeff
  rw [natDegree_X_pow]
  have he (z : F[X]) : (z %ₘ X^f).coeff (f-1) = z.coeff (f-1) := by
    obtain ⟨a,ha⟩ := dvd_modByMonic_sub z (X^f)
    apply sub_eq_zero.mp
    rw [← coeff_sub, ha, mul_comm, coeff_mul_X_pow', ite_eq_right (by omega)]
  rw [he, PP, mul_sum, finsetSum_coeff]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, coeff_mul_X_pow', ite_eq_left (by omega),
    show f-1-(f-1-i.val) = i.val by omega, coeff_mul_C, one_mul]

def Mark (N : F[X]) (H : ℕ) (z : F[X]) : Prop :=
  (z - X^(N.natDegree-H)) %ₘ N ∈ V F (N.natDegree-H)

def Both (P R D : F[X]) (H : ℕ) (a t : F[X]) (y : Fin f → F) : Prop :=
  let N := D * X^f
  let W := a * PP f 1 y + t * X^f
  Mark N H (P * W) ∧ Mark N H (R * W)

lemma mark_small {N z : F[X]} (h : Mark N H z) :
    ∃ u ∈ degreeLT F (N.natDegree-H+1), N ∣ z - u := by
  let d := N.natDegree-H
  let v := (z - X^d) %ₘ N
  refine ⟨v + X^d, (degreeLT F _).add_mem (LT_mono (Nat.le_succ d) h) ?_, ?_⟩
  · rw [mem_degreeLT,degree_X_pow,Nat.cast_lt]
    exact Nat.lt_succ_self _
  · rw [add_comm, ← sub_sub]
    exact dvd_sub_comm.mp (dvd_modByMonic_sub _ _)

variable [Fintype F] {ψ : AddChar F ℂ}

private lemma mark_sum (hψ : ψ ≠ 1) {N : F[X]} (hm : N.Monic) (hH : 0 < H)
    (h : H ≤ N.natDegree) (z : F[X]) :
    (∑ t : V F H, ψ (-(t.val.coeff (H-1))) * residueChar F ψ N (z*t.val)) =
      if Mark N H z then (Fintype.card F:ℂ)^H else 0 := by
  unfold Mark
  rw [← sum_V_residueChar_mul_eq_ite h hψ hm rfl]
  refine sum_congr rfl fun t _ => ?_
  let d := N.natDegree-H
  rw [sub_mul,sub_eq_neg_add, residueChar_add]
  congr 1
  have ht : (-t.val * X^d).degree < N.degree := by
    rw [degree_eq_natDegree hm.ne_zero, ← mem_degreeLT]
    have hx := X_pow_mul_LT _ H d ((V F H).neg_mem t.property)
    rwa [show H+d = N.natDegree by unfold d; omega] at hx
  rw [mul_comm (X^_), ← neg_mul]
  change _ = residueChar F ψ N (-t.val * X^d)
  rw [residueChar, residueCoeff, (modByMonic_eq_self_iff hm).mpr ht,
    coeff_mul_X_pow',ite_eq_left (by unfold d; omega), coeff_neg,
    show N.natDegree-1-d = H-1 by unfold d; omega]

private lemma lift_divisor (hψ : ψ ≠ 1) {D : F[X]} (hm : D.Monic)
    (hr : D.natDegree = r) (hf : 0 < f) (a Z : F[X]) (y : Fin f → F) :
    (Fintype.card F:ℂ)^r * (if D ∣ Z then evalHead ψ (a * (Z / D)) y else 0) =
    ∑ t : V F r, residueChar F ψ (D*X^f) (Z * (a * PP f 1 y + t.val * X^f)) := by
  have he (t : F[X]) : residueChar F ψ (D*X^f) (Z * (a * PP f 1 y + t * X^f)) =
      residueChar F ψ D (t * Z) * residueChar F ψ (D*X^f) (Z * (a * PP f 1 y)) := by
    rw [show Z * (a * PP f 1 y + t * X^f) = X^f * (t * Z) + Z * (a * PP f 1 y) by ring,
      residueChar_add, mul_comm D, char_scale ψ (monic_X_pow f) hm, mul_comm (X^f) D]
  simp_rw [he]
  rw [← sum_mul, sum_V_residueChar_eq_ite ψ hψ ⟨hm, hr⟩]
  split
  · rename_i hd
    rw [evalHead_eq ψ hf, show Z * (a * PP f 1 y) = D * (a * (Z / D) * PP f 1 y) by
      linear_combination -(a * PP f 1 y) * EuclideanDomain.mul_div_cancel' hm.ne_zero hd,
      char_scale ψ hm (monic_X_pow f)]
  · simp

private lemma pair_sum (hψ : ψ ≠ 1) {N : F[X]} (hm : N.Monic) (hH : 0 < H)
    (h : H ≤ N.natDegree) (P R W : F[X]) :
    (∑ t : V F H, ∑ t' : V F H, signs ψ t t' *
      residueChar F ψ N (delta P R t.val t'.val * W)) =
      if Mark N H (P*W) ∧ Mark N H (R*W) then (Fintype.card F:ℂ)^(2*H) else 0 := by
  let g := fun (z : F[X]) (t : V F H) =>
    ψ (-(t.val.coeff (H-1))) * residueChar F ψ N (z * t.val)
  calc
    _ = (∑ t, g (R*W) t) * conj (∑ t', g (P*W) t') := by
      rw [map_sum,sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t' _ => ?_
      unfold g signs
      rw [map_mul, conj_residueChar, show delta P R t.val t'.val * W =
        R*W*t.val + -(P*W*t'.val) by unfold delta; ring, residueChar_add]
      ring
    _ = _ := by
      unfold g
      rw [mark_sum hψ hm hH h, mark_sum hψ hm hH h]
      by_cases hp : Mark N H (P * W) <;> by_cases hr : Mark N H (R * W) <;>
        simp [hp, hr, two_mul, pow_add]

/-- The two marked conditions after completing both slots, including the two zeros. -/
theorem weightPlus_eq (hψ : ψ ≠ 1) (P R : F[X]) {D : F[X]} (hm : D.Monic)
    (hr : D.natDegree = r) (b : ℕ) (hH : 0 < H) (hf : H ≤ f+r) (hf0 : 0 < f)
    (y : Fin f → F) :
    (Fintype.card F:ℂ)^r * weightPlus ψ P R D H b f y =
      ∑ a ∈ frequencies F (b-r), ∑ t : V F r,
        if Both P R D H a.val t.val y then (Fintype.card F:ℂ)^(2*H) else 0 := by
  have hh : H ≤ (D*X^f).natDegree := by
    rw [hm.natDegree_mul (monic_X_pow _),hr,natDegree_X_pow]
    omega
  unfold weightPlus
  rw [hr, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ l : V F H, ∑ l' : V F H, ∑ t : V F r,
        signs ψ l l' * residueChar F ψ (D*X^f)
          (delta P R l.val l'.val * (a.val * PP f 1 y + t.val * X^f)) := by
      simp only [mul_sum]
      refine sum_congr rfl fun l _ => sum_congr rfl fun l' _ => ?_
      rw [← mul_sum, ← lift_divisor hψ hm hr hf0]
      split <;> ring
    _ = _ := by
      simp_rw [show ∀ l : V F H,
        (∑ l' : V F H, ∑ t : V F r, signs ψ l l' * residueChar F ψ (D*X^f)
          (delta P R l.val l'.val * (a.val * PP f 1 y + t.val * X^f))) =
        ∑ t : V F r, ∑ l' : V F H, signs ψ l l' * residueChar F ψ (D*X^f)
          (delta P R l.val l'.val * (a.val * PP f 1 y + t.val * X^f)) from fun _ => sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [pair_sum hψ (hm.mul (monic_X_pow f)) hH hh]
      by_cases h : Both P R D H a.val t.val y
      · rw [ite_eq_left h]
        exact ite_eq_left h
      · rw [ite_eq_right h]
        exact ite_eq_right h

theorem norm_weightPlus (hψ : ψ ≠ 1) (P R : F[X]) {D : F[X]} (hm : D.Monic)
    (hr : D.natDegree = r) (b : ℕ) (hH : 0 < H) (hf : H ≤ f+r) (hf0 : 0 < f)
    (y : Fin f → F) :
    (Fintype.card F:ℝ)^r * ‖weightPlus ψ P R D H b f y‖ =
      (Fintype.card F:ℝ)^(2*H) * ∑ a ∈ frequencies F (b-r), ∑ t : V F r,
        if Both P R D H a.val t.val y then (1:ℝ) else 0 := by
  let U := (Fintype.card F:ℝ)^(2*H) * ∑ a ∈ frequencies F (b-r), ∑ t : V F r,
    if Both P R D H a.val t.val y then (1:ℝ) else 0
  have hu : 0 ≤ U := by
    unfold U
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp
  have he : (Fintype.card F:ℂ)^r * weightPlus ψ P R D H b f y = (U : ℂ) := by
    rw [weightPlus_eq hψ P R hm hr b hH hf hf0]
    unfold U
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
    split <;> simp
  change _ = U
  simpa [norm_mul,Real.norm_eq_abs,abs_of_nonneg hu] using congrArg norm he

end FruitG1Affine.LeftGram

namespace FruitG1Affine.LeftGram

variable {F : Type} [Field F]

variable {H b f r z s k : ℕ} {P R D S : F[X]}

/-- After the cancellation of one of the two level factors, the other
factor and the full product D S occur in the divisibility condition. -/
private lemma short_residue {a t B : F[X]} {y : Fin f → F}
    (hr : D.natDegree = r) (hD : D.Monic)
    (hP : P ∈ M F z) (hs : S.natDegree = s) (hS : S ≠ 0)
    (hH : H ≤ z) (hf : H ≤ f+r)
    (hm : Mark (D * X^f) H (R * (a * PP f 1 y + t * X^f)))
    (he : P * R * S * (a * PP f 1 y) - B * X^f ∈ V F (z-H+r+s+1+f)) :
    ∃ U : V F (z-H+r+s+1), P*D*S ∣ B + t * (P*R*S) - U.val := by
  obtain ⟨u,hu,w,hw⟩ := mark_small hm
  rw [hD.natDegree_mul (monic_X_pow _),hr,natDegree_X_pow] at hu
  let U := B + t * (P*R*S) - (P*D*S) * w
  have hps : P * S ∈ V F (z+s+1) := by
    rw [mem_lt_iff (mul_ne_zero hP.1.ne_zero hS), natDegree_mul hP.1.ne_zero hS, hP.2, hs]
    omega
  have hu' := mul_mem_LT _ _ _ _ hps hu
  rw [show z+s+(r+f-H+1) = z-H+r+s+1+f by omega] at hu'
  have hU : U ∈ V F (z-H+r+s+1) := by
    apply LT_of_X_pow_mul _ _ f
    convert (V F _).sub_mem hu' he using 1
    unfold U
    linear_combination (P*S) * hw
  exact ⟨⟨U,hU⟩, w, by change _ - U = _; unfold U; ring⟩

set_option maxHeartbeats 1600000 in
private lemma make_point [Fintype F] {a a' e E A : F[X]} {y y' : Fin f → F}
    (t t' : V F r)
    (hr : D.natDegree = r) (hD : D.Monic) (hP : P ∈ M F z) (hR : R ∈ M F z)
    (hs : S.natDegree = s) (hS : S ≠ 0)
    (hH : 0 < H) (hHz : H < z) (hf : f+2*r+1 = z+H+b) (hrb : r < b)
    (ha : a ∈ V F (b-r)) (ha' : a' ∈ V F (b-r))
    (hy : Both P R D H a t.val y) (hy' : Both P R D H a' t'.val y')
    (ht : Trunc (P*R*S) y y' E A e) :
    ∃ x ∈ points z (z-H) r s P R D S a a' (plusShift f (2*z+s) e a)
        (minusShift f (2*z+s) e a'),
      x.1.1.val = E ∧ x.1.2.val = A ∧ x.2 = (t,t') := by
  have hc := mul_ne_zero (mul_ne_zero hP.1.ne_zero hR.1.ne_zero) hS
  have hd : (P*R*S).natDegree = 2*z+s := by
    rw [natDegree_mul (mul_ne_zero hP.1.ne_zero hR.1.ne_zero) hS,
      hP.1.natDegree_mul hR.1,hP.2,hR.2,hs,two_mul]
  have hm := link_degs hc ht.1
  rw [hd] at hm
  have he := shift_pair (l := z-H+r+s) ht ha ha' (by omega)
  rw [hd] at he
  obtain ⟨u,hu⟩ := short_residue hr hD hP hs hS hHz.le (by omega) hy.2 he.1
  obtain ⟨v,hv⟩ := short_residue hr hD hP hs hS hHz.le (by omega) hy'.2 he.2
  have hrw := he
  rw [mul_comm P R] at hrw
  obtain ⟨u',hu'⟩ := short_residue hr hD hR hs hS hHz.le (by omega) hy.1 hrw.1
  obtain ⟨v',hv'⟩ := short_residue hr hD hR hs hS hHz.le (by omega) hy'.1 hrw.2
  rw [mul_comm R P] at hu' hv'
  have hn : 0 < 2*z+s := by omega
  refine ⟨((⟨E,link_mem hn hm.1⟩,⟨A,link_mem hn hm.2⟩),t,t'),?_,rfl,rfl,rfl⟩
  rw [points,mem_filter]
  have hdet : P*R*S ∣ E*A-1 := by rw [mul_comm E A]; exact ht.1.1
  exact ⟨mem_univ _,hdet,⟨u,v,hu,hv⟩,⟨u',v',hu',hv'⟩⟩

private lemma count_by {I J : Type} [Fintype I] (p : I → Prop) [DecidablePred p]
    (T : Finset J) (u : I → J → Prop) (h : ∀ x, p x → ∃ y ∈ T, u x y)
    (hu : ∀ x x' y, u x y → u x' y → x = x') :
    (∑ x, if p x then (1:ℝ) else 0) ≤ T.card := by
  choose g hg hrel using fun x : {x // p x} => h x.val x.property
  let φ : {x // p x} → T := fun x => ⟨g x,hg x⟩
  have hin : Function.Injective φ := by
    intro x x' he
    have he' : g x = g x' := congrArg Subtype.val he
    exact Subtype.ext (hu _ _ _ (hrel x) (he'.symm ▸ hrel x'))
  have hh := Fintype.card_le_of_injective _ hin
  rw [Fintype.card_subtype, Fintype.card_coe] at hh
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr hh

variable [Fintype F]

abbrev Input (F : Type) [Field F] (f r : ℕ) :=
  ((Fin f → F) × (Fin f → F)) × (V F r × V F r)

def selected (P R D S a a' : F[X]) (H : ℕ) (x : Input F f r) : Prop :=
  Rel (P*R*S) x.1.1 x.1.2 ∧ Both P R D H a x.2.1.val x.1.1 ∧ Both P R D H a' x.2.2.val x.1.2

def cost (z H r s f : ℕ) (P R D S a a' e : F[X]) : ℝ :=
  (points z (z-H) r s P R D S a a' (plusShift f (2*z+s) e a)
     (minusShift f (2*z+s) e a')).card

set_option maxHeartbeats 1600000 in
theorem count_selected (hr : D.natDegree = r) (hD : D.Monic)
    (hP : P ∈ M F z) (hR : R ∈ M F z) (hs : S.natDegree = s) (hS : S ≠ 0)
    (hH : 0 < H) (hHz : H < z) (hf : f+2*r+1 = z+H+b) (hrb : r < b)
    (hk : k + (2*z+s) = f) (a a' : V F (b-r)) :
    (∑ x : Input F f r, if selected P R D S a.val a'.val H x then (1:ℝ) else 0) ≤
    ∑ e : V F k, cost z H r s f P R D S a.val a'.val e.val := by
  let T := fun e : V F k => points z (z-H) r s P R D S a.val a'.val
    (plusShift f (2*z+s) e.val a.val) (minusShift f (2*z+s) e.val a'.val)
  let u := fun (x : Input F f r) (p : Σ _ : V F k, Point F z s r) =>
    Trunc (P*R*S) x.1.1 x.1.2 p.2.1.1.val p.2.1.2.val p.1.val ∧ p.2.2 = x.2
  refine (count_by _ (univ.sigma T) u ?_ ?_).trans ?_
  · rintro ⟨⟨y,y'⟩,t,t'⟩ ⟨hy,hy₁,hy₂⟩
    have hdeg : (P*R*S).natDegree = 2*z+s := by
      rw [natDegree_mul (mul_ne_zero hP.1.ne_zero hR.1.ne_zero) hS,
        hP.1.natDegree_mul hR.1,hP.2,hR.2,hs,two_mul]
    obtain ⟨e,E,A,ht⟩ := trunc_exists (k := k) hy (by rw [hdeg]; exact hk)
    obtain ⟨p,hp,he,ha,heq⟩ := make_point t t' hr hD hP hR hs hS hH hHz hf hrb
      a.property a'.property hy₁ hy₂ ht
    refine ⟨⟨e,p⟩, mem_sigma.mpr ⟨mem_univ _,hp⟩,?_,heq⟩
    change Trunc (P*R*S) y y' p.1.1.val p.1.2.val e.val
    rw [he,ha]
    exact ht
  · intro x x' p hx hx'
    have h := trunc_inj (mul_ne_zero (mul_ne_zero hP.1.ne_zero hR.1.ne_zero) hS) hx.1 hx'.1
    exact Prod.ext (Prod.ext h.1 h.2) (hx.2.symm.trans hx'.2)
  · rw [card_sigma,Nat.cast_sum]
    exact le_rfl

private lemma sum_reshuffle {I J : Type} [Fintype I] [Fintype J]
    {A : Type} (s : Finset A) (p : I → I → Prop) [DecidableRel p]
    (u : I → A → J → Prop) [∀ i a, DecidablePred (u i a)] :
    (∑ i, ∑ i', if p i i' then
      (∑ a ∈ s, ∑ t, if u i a t then (1:ℝ) else 0) *
      (∑ a' ∈ s, ∑ t', if u i' a' t' then (1:ℝ) else 0) else 0) =
    ∑ a ∈ s, ∑ a' ∈ s, ∑ x : (I × I) × (J × J),
      if p x.1.1 x.1.2 ∧ u x.1.1 a x.2.1 ∧ u x.1.2 a' x.2.2 then (1:ℝ) else 0 := by
  let g := fun (i : I × I) (a : A × A) =>
    ∑ t : J × J, if p i.1 i.2 ∧ u i.1 a.1 t.1 ∧ u i.2 a.2 t.2 then (1:ℝ) else 0
  calc
    _ = ∑ i, ∑ a ∈ s ×ˢ s, g i a := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
      rw [sum_product]
      by_cases hp : p i i'
      · rw [ite_eq_left hp, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a' _ => ?_
        unfold g
        rw [Fintype.sum_prod_type, sum_mul]
        refine sum_congr rfl fun t _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t' _ => ?_
        by_cases ht : u i a t <;> simp [hp,ht]
      · simp [g,hp]
    _ = _ := by
      rw [sum_comm,sum_product]
      refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
      symm
      exact Fintype.sum_prod_type _

set_option maxHeartbeats 1600000 in
theorem corr_cost {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (hr : D.natDegree = r) (hD : D.Monic) (hP : P ∈ M F z) (hR : R ∈ M F z)
    (hs : S.natDegree = s) (hS : S ≠ 0)
    (hH : 0 < H) (hHz : H < z) (hf : f+2*r+1 = z+H+b) (hrb : r < b)
    (hk : k + (2*z+s) = f) :
    (Fintype.card F:ℝ)^(2*r) * corr (P*R*S) (weightPlus ψ P R D H b f) ≤
    (Fintype.card F:ℝ)^(4*H) * ∑ e : V F k, ∑ a ∈ frequencies F (b-r),
      ∑ a' ∈ frequencies F (b-r), cost z H r s f P R D S a.val a'.val e.val := by
  let q : ℝ := Fintype.card F
  let w := weightPlus ψ P R D H b f
  let u := fun (y : Fin f → F) (a : V F (b-r)) (t : V F r) => Both P R D H a.val t.val y
  let N := fun (y : Fin f → F) => ∑ a ∈ frequencies F (b-r), ∑ t,
    if u y a t then (1:ℝ) else 0
  have he (y : Fin f → F) : q^r * ‖w y‖ = q^(2*H) * N y :=
    norm_weightPlus hψ P R hD hr b hH (by omega) (by omega) y
  calc
    _ = q^(4*H) * (∑ y, ∑ y', if Rel (P*R*S) y y' then N y * N y' else 0) := by
      unfold corr
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun y' _ => ?_
      split
      · change q^(2*r)*(‖w y‖ * ‖w y'‖) = _
        rw [two_mul, pow_add, mul_mul_mul_comm, he, he,
          show 4*H = 2*H + 2*H by omega, pow_add]
        ring
      · simp
    _ ≤ _ := by
      unfold N
      rw [sum_reshuffle (frequencies F (b-r)) (Rel (P*R*S)) u]
      apply mul_le_mul_of_nonneg_left _ (by unfold q; positivity)
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun a' _ => le_trans ?_
        (count_selected hr hD hP hR hs hS hH hHz hf hrb hk a a')
      refine sum_le_sum fun x _ => ?_
      by_cases hx : selected P R D S a.val a'.val H x
      · rw [ite_eq_left hx]
        exact le_of_eq (ite_eq_left hx)
      · rw [ite_eq_right hx]
        exact le_of_eq (ite_eq_right hx)

theorem corr_level (hc : CountBound F) {n B : ℕ} {ε : ℝ} (bud : Budget F n ε B)
    (hz : z ≤ n) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (h : F[X])
    (hr : D.natDegree = r) (hD : D.Monic) (hs : S.natDegree = s) (hS : S ≠ 0)
    (hH : 0 < H) (hHz : H < z) (hf : f+2*r+1 = z+H+b) (hb : b < z) (hrb : r < b)
    (hk : k + (2*z+s) = f) :
    (Fintype.card F:ℝ)^(2*r) * (∑ p ∈ modPairs z h,
      corr (p.1.val*p.2.val*S) (weightPlus ψ p.1.val p.2.val D H b f)) ≤
    (Fintype.card F:ℝ)^(4*H) * ((Fintype.card F:ℝ)^k *
      (Fintype.card F:ℝ)^(((2*(b-r) + max (s+4*(z-H+r)) (z+max z (2*(z-H+r))) : ℕ) : ℝ)
      + 12*ε + 8)) := by
  rw [mul_sum]
  apply (sum_le_sum (s := modPairs z h) fun p _ => corr_cost hψ hr hD p.1.property p.2.property hs hS
    hH hHz hf hrb hk).trans
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_pow, ← card_V F k, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e _ => ?_
  apply hc bud hz (Nat.sub_le z H) (by omega : r < z) (by omega : s < z)
    ((Nat.sub_le b r).trans hb.le) h hD hr hS hs (plusShift f (2*z+s) e.val)
    (minusShift f (2*z+s) e.val)
  · intro a ha
    by_cases hm : plusShift f (2*z+s) e.val a.val = 0
    · simp [hm]
    exact le_trans ((mem_lt_iff hm).mp (shift_degs a.property e.property hk).1).le (by omega)
  · intro a ha
    by_cases hm : minusShift f (2*z+s) e.val a.val = 0
    · simp [hm]
    exact le_trans ((mem_lt_iff hm).mp (shift_degs a.property e.property hk).2).le (by omega)

def mainExp (z H b f r : ℕ) : ℕ := 2*z+f+2*H+b-r+(b-2*(z-H))

lemma cost_exp (hHz : H < z) (hf : f+2*r+1 = z+H+b) (hb : b < z) (hrb : r < b)
    (hbH : 2*b ≤ z+H) (hk : k + (2*z+s) = f) :
    (s+1) + (4*H + (k + (2*(b-r) + max (s+4*(z-H+r)) (z+max z (2*(z-H+r)))))) + r ≤
      2*r + mainExp z H b f r + 1 := by
  unfold mainExp
  omega

set_option maxHeartbeats 4000000 in
lemma card_at_degree (F : Type) [Field F] [Fintype F] (w s : ℕ) :
    ((frequencies F w).filter fun S => S.val.natDegree = s).card ≤ Fintype.card F ^ (s+1) := by
  let T := (univ : Finset (V F (s+1))).image Subtype.val
  have ht : T.card ≤ Fintype.card F ^ (s+1) := by
    exact card_image_le.trans (by rw [card_univ,card_V])
  refine le_trans ?_ ht
  refine card_le_card_of_injOn (fun a => a.val) ?_ (fun _ _ _ _ he => Subtype.ext he)
  intro a ha
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  have hm : a.val ∈ V F (s+1) := by
    rw [mem_lt_iff (mem_filter.mp ha).2,h]
    omega
  exact mem_image.mpr ⟨⟨a.val,hm⟩,mem_univ _,rfl⟩

set_option maxHeartbeats 1600000 in
theorem corr_layer (hc : CountBound F) {n B : ℕ} {ε : ℝ} (bud : Budget F n ε B)
    (hz : z ≤ n) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (h : F[X]) (D : M F r)
    (hH : 0 < H) (hHz : H < z) (hf : f+2*r+1 = z+H+b) (hb : b < z) (hrb : r < b)
    (hbH : 2*b ≤ z+H) (hs : s < f-2*z) :
    (∑ S ∈ (frequencies F (f-2*z)).filter (fun S => S.val.natDegree = s),
       ∑ p ∈ modPairs z h, corr (p.1.val*p.2.val*S.val)
         (weightPlus ψ p.1.val p.2.val D.val H b f)) ≤
    (Fintype.card F:ℝ)^((mainExp z H b f r:ℝ)-r+12*ε+9) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 := zero_lt_one.trans hq
  let k := f-(2*z+s)
  have hk : k + (2*z+s) = f := by unfold k; omega
  apply le_of_mul_le_mul_left _ (pow_pos hq0 (2*r))
  rw [mul_sum]
  refine (sum_le_sum (s := (frequencies F (f-2*z)).filter (fun S => S.val.natDegree = s))
    fun S hS => corr_level hc bud hz hψ h D.property.2 D.property.1
    (mem_filter.mp hS).2 (mem_filter.mp (mem_filter.mp hS).1).2 hH hHz hf hb hrb hk).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc' : (((frequencies F (f-2*z)).filter (fun S => S.val.natDegree = s)).card:ℝ) ≤
      q^(s+1) := by unfold q; exact_mod_cast card_at_degree F (f-2*z) s
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
  rw [← Real.rpow_natCast q k, ← Real.rpow_natCast (Fintype.card F:ℝ) (4*H),
      ← Real.rpow_natCast q (s+1), ← Real.rpow_natCast q (2*r),
      ← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  have he := cost_exp hHz hf hb hrb hbH hk
  have he' := (Nat.cast_le (α := ℝ)).mpr he
  push_cast at he' ⊢
  linarith

theorem corr_all (hc : CountBound F) {n B : ℕ} {ε : ℝ} (bud : Budget F n ε B)
    (hz : z ≤ n) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (h : F[X])
    (hH : 0 < H) (hHz : H < z) (hf : f+2*r+1 = z+H+b) (hb : b < z) (hrb : r < b)
    (hbH : 2*b ≤ z+H) :
    (∑ p ∈ modPairs z h, ∑ D : M F r, ∑ S ∈ frequencies F (f-2*z),
      corr (p.1.val*p.2.val*S.val) (weightPlus ψ p.1.val p.2.val D.val H b f)) ≤
    (Fintype.card F:ℝ)^((mainExp z H b f r:ℝ)+13*ε+9) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 := zero_lt_one.trans hq
  have hmap : ∀ S ∈ frequencies F (f-2*z), S.val.natDegree ∈ range (f-2*z) :=
    fun S hS => mem_range.mpr ((mem_lt_iff (mem_filter.mp hS).2).mp S.property)
  have hl : ((f-2*z:ℕ) : ℝ) ≤ q^ε := (Nat.cast_le.mpr (by omega : f-2*z ≤ n)).trans bud.count
  rw [sum_comm]
  refine le_trans (b := ∑ _D : M F r, (f-2*z:ℕ) * q^((mainExp z H b f r:ℝ)-r+12*ε+9)) ?_ ?_
  · refine sum_le_sum fun D _ => ?_
    rw [sum_comm, ← sum_fiberwise_of_maps_to hmap]
    apply (sum_le_sum (s := range (f-2*z)) fun s hs => corr_layer hc bud hz hψ h D hH hHz hf hb hrb hbH
      (mem_range.mp hs)).trans
    rw [sum_const,card_range,nsmul_eq_mul]
  · rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (by positivity))
      (by positivity)).trans ?_
    rw [← Real.rpow_add hq0, ← Real.rpow_natCast, ← Real.rpow_add hq0]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    linarith

end FruitG1Affine.LeftGram

namespace FruitG1Affine.LeftGram

variable {F : Type} [Field F] [Fintype F]


variable {f z b H r : ℕ}

private def form (L : F[X]) (w v : (Fin f → F) → ℂ) : ℂ :=
  ∑ i, ∑ j, (Nat.card (Sg L (test f (-1) i) (test f (-1) j)) : ℂ) * conj (w i) * v j

private lemma form_le (L : F[X]) (w v : (Fin f → F) → ℂ) :
    2 * ‖form L w v‖ ≤ ‖leftGram L w‖ + ‖leftGram L v‖ := by
  have hd (y : Fin f → F) : (test f (-1) y).det ≠ 0 := by
    rw [ef_det_test]
    exact pow_ne_zero _ ef_tt_ne
  have h : ‖form L w v‖^2 ≤ ‖leftGram L w‖ * ‖leftGram L v‖ :=
    (psd_cs L (test f (-1:F)) (test f (-1:F)) hd hd w v).trans (mul_le_mul (Complex.abs_re_le_norm _)
      (Complex.abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (‖leftGram L w‖ - ‖leftGram L v‖)]

lemma gram_add (L : F[X]) (w v : (Fin f → F) → ℂ) :
    ‖leftGram L (w+v)‖ ≤ 2 * (‖leftGram L w‖ + ‖leftGram L v‖) := by
  have he : leftGram L (w+v) =
      (leftGram L w + form L w v) + (form L v w + leftGram L v) := by
    simp only [leftGram,form,Pi.add_apply,map_add,mul_add,add_mul,sum_add_distrib]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
  linarith [form_le L w v,form_le L v w]

lemma gram_err (L Q : F[X]) (hQ : Q ≠ 0) (hd : Q.natDegree = 2*z) (hl : Q ∣ L)
    (w v : (Fin f → F) → ℂ) :
    ‖leftGram L w‖ ≤
    4 * (∑ y, ‖w y‖^2) +
      6 * ((Fintype.card F:ℝ)^(f-2*z) * ∑ y, ‖w y - v y‖^2) +
      2 * ∑ S ∈ frequencies F (f-2*z), corr (Q*S.val) v := by
  have h := gram_add L v (w-v)
  rw [show v+(w-v) = w by abel] at h
  have he := leftGram_le L Q hQ hl (w-v)
  have hu := leftGram_norm_le L Q hQ hl v
  rw [hd] at he hu
  simp only [Pi.sub_apply] at he
  have hdv : (∑ y, ‖v y‖^2) ≤ 2*(∑ y, ‖w y‖^2) + 2*(∑ y, ‖w y-v y‖^2) := by
    rw [mul_sum,mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have hy := norm_sub_le (w y) (w y - v y)
    rw [sub_sub_cancel] at hy
    have hs := pow_le_pow_left₀ (norm_nonneg _) hy 2
    nlinarith [sq_nonneg (‖w y‖ - ‖w y-v y‖)]
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have hb := le_mul_of_one_le_left (show 0 ≤ ∑ y, ‖w y-v y‖^2 from
    sum_nonneg fun _ _ => sq_nonneg _) (one_le_pow₀ hq (n := f-2*z))
  linarith

set_option maxHeartbeats 1600000 in
theorem pair_bound (hp : ParsevalBound F)
    {n B : ℕ} {e : ℝ} (bud : Budget F n e B) (hz : z ≤ n) (hH : 0 < H)
    (hHz : H < z) (hb : b < z) (hr : r < b) (hf : f+2*r+1 = z+H+b) (hbH : 2*b ≤ z+H)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {h : F[X]}
    {p : M F z × M F z} (hp' : p ∈ modPairs z h)
    (L : M F r → F[X]) (hL : ∀ D, p.1.val*p.2.val ∣ L D) :
    (∑ D : M F r, ‖leftGram (L D) (weight ψ p.1.val p.2.val D.val H b f)‖) ≤
      10 * (Fintype.card F:ℝ)^(((f+2*H+b-r:ℕ):ℝ)+12*e+8) +
      2 * ∑ D : M F r, ∑ S ∈ frequencies F (f-2*z),
        corr (p.1.val*p.2.val*S.val) (weightPlus ψ p.1.val p.2.val D.val H b f) := by
  obtain ⟨hp₁,hp₂⟩ := hp bud hz hH hHz hb hr hf hbH hψ hp'
  have hq := mul_ne_zero p.1.property.1.ne_zero p.2.property.1.ne_zero
  have hdeg : (p.1.val*p.2.val).natDegree = 2*z := by
    rw [p.1.property.1.natDegree_mul p.2.property.1,p.1.property.2,p.2.property.2,two_mul]
  by_cases hbig : 2*z < f
  · apply (sum_le_sum (s := (univ : Finset (M F r))) fun D _ => gram_err (L D) _ hq hdeg (hL D)
      (weight ψ p.1.val p.2.val D.val H b f) (weightPlus ψ p.1.val p.2.val D.val H b f)).trans
    rw [sum_add_distrib,sum_add_distrib, ← mul_sum _ _ (4:ℝ),
      ← mul_sum _ _ (6:ℝ), ← mul_sum _ _ (2:ℝ)]
    linarith only [hp₁,hp₂ hbig]
  · have he : frequencies F (f-2*z) = ∅ := by
      rw [Nat.sub_eq_zero_of_le (by omega)]
      apply eq_empty_iff_forall_notMem.mpr
      exact fun S hS => (mem_filter.mp hS).2 ((mem_V_zero_iff F).mp S.property)
    rw [he]
    simp only [sum_empty,sum_const_zero,mul_zero,add_zero]
    refine le_trans (b := ∑ D : M F r, ∑ y,
      ‖weight ψ p.1.val p.2.val D.val H b f y‖^2) ?_ ?_
    · refine sum_le_sum fun D _ => ?_
      have hh := leftGram_le _ _ hq (hL D) (weight ψ p.1.val p.2.val D.val H b f)
      rwa [hdeg, Nat.sub_eq_zero_of_le (by omega),pow_zero,one_mul] at hh
    · exact hp₁.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma add_scales {q e : ℝ} (hq : 1 < q) (he : 1 ≤ e) (hq2 : 2 ≤ q)
    (z f H b r : ℕ) (hr : r < b) :
    q^(2*z) * (10 * q^(((f+2*H+b-r : ℕ):ℝ)+12*e+8)) +
      2 * q^((mainExp z H b f r:ℝ)+13*e+9) ≤
    q^((mainExp z H b f r:ℝ)+32*e+16) := by
  have hp := zero_lt_one.trans hq
  have hnat : 2*z + (f+2*H+b-r) ≤ mainExp z H b f r := by
    unfold mainExp
    omega
  have hc := (Nat.cast_le (α := ℝ)).mpr hnat
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hc
  let t := (mainExp z H b f r:ℝ)+13*e+9
  have hbase : q^(2*z) * q^(((f+2*H+b-r : ℕ):ℝ)+12*e+8) ≤ q^t := by
    rw [← Real.rpow_natCast,← Real.rpow_add hp, Nat.cast_mul,Nat.cast_ofNat]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith
  have hconst : (12:ℝ) ≤ q^(4:ℕ) :=
    le_trans (by norm_num : (12:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) hq2 4)
  calc
    _ ≤ 12 * q^t := by
      rw [mul_left_comm]
      change 10 * _ + 2 * q^t ≤ _
      linarith
    _ ≤ q^(4:ℕ)*q^t := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast,← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      unfold t
      norm_num
      linarith

set_option maxHeartbeats 1600000 in
theorem left_bound_of (hc : CountBound F) (hp : ParsevalBound F)
    {n z H b f r B : ℕ} {e : ℝ} (bud : Budget F n e B)
    (hz : z ≤ n) (hH : 0 < H) (hHz : H < z) (hb : b < z) (hr : r < b)
    (hf : f + 2*r + 1 = z + H + b) (hbH : 2*b ≤ z+H)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (h : F[X])
    (L : M F z × M F z → M F r → F[X])
    (hL : ∀ p ∈ modPairs z h, ∀ D, p.1.val * p.2.val ∣ L p D) :
    (∑ p ∈ modPairs z h, ∑ D : M F r,
      ‖leftGram (L p D) (weight ψ p.1.val p.2.val D.val H b f)‖) ≤
      (Fintype.card F : ℝ) ^ (((2*z+f+2*H+b-r+(b-2*(z-H)) : ℕ) : ℝ) + 32*e + 16) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq2 : 2 ≤ q := by
    have htwo : 2 ≤ Fintype.card F := Fintype.one_lt_card
    unfold q
    exact_mod_cast htwo
  apply (sum_le_sum (s := modPairs z h) fun p hp' =>
    pair_bound hp bud hz hH hHz hb hr hf hbH hψ hp' (L p) (hL p hp')).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  apply le_trans _ (add_scales hq bud.unit hq2 z f H b r hr)
  exact add_le_add (mul_le_mul_of_nonneg_right (modPairs_card z h) (by positivity))
    (mul_le_mul_of_nonneg_left (corr_all hc bud hz hψ h hH hHz hf hb hr hbH) (by norm_num))

end FruitG1Affine.LeftGram
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure CGU
open FruitG1Affine.Cusp FruitG1Affine.Collapse FruitG1Affine.SharpWeight

noncomputable section
namespace FruitG1Affine.LeftGram

variable {F : Type} [Field F] [Fintype F]

theorem left_bound
    {n z H b f r B : ℕ} {e : ℝ} (bud : Budget F n e B)
    (hz : z ≤ n) (hH : 0 < H) (hHz : H < z) (hb : b < z) (hr : r < b)
    (hf : f + 2*r + 1 = z + H + b) (hbH : 2*b ≤ z+H)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (h : F[X])
    (L : M F z × M F z → M F r → F[X])
    (hL : ∀ p ∈ modPairs z h, ∀ D, p.1.val * p.2.val ∣ L p D) :
    (∑ p ∈ modPairs z h, ∑ D : M F r,
      ‖leftGram (L p D) (weight ψ p.1.val p.2.val D.val H b f)‖) ≤
      (Fintype.card F : ℝ) ^ (((2*z+f+2*H+b-r+(b-2*(z-H)) : ℕ) : ℝ) + 32*e + 16) := by
  exact left_bound_of (SharpWeight.bound F) (SharpWeight.parseval F)
    bud hz hH hHz hb hr hf hbH hψ h L hL

end FruitG1Affine.LeftGram
end
end
