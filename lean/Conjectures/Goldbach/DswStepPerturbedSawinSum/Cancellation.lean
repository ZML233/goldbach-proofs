import Conjectures.Goldbach.DswStepPerturbedSawinSum.Bounds
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.TgfqtShort.TraceSeries
import Mathlib
import Conjectures.Goldbach.TgfqtShort.ToricWeight
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.RieszMultiplicity
import Conjectures.Goldbach.TgfqtShort.SymmetricPowers

/- MobiusRecurrence -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit
open OddTwin OddTwin.Char3ReflectionEngine

variable {K : Type} [Field K] [Fintype K]

def signed (n : ℕ) (W : K[X] → ℤ) : ℤ :=
  ∑ A : M K n, moebius K A.val * W A.val

lemma sum_monomial {R : Type} [AddCommMonoid R] (n : ℕ) (W : K[X] → R) :
    (∑ D : M K n, W D.val) = ∑ v : Fin n → K, W (OddMonic10.M v) :=
  (Equiv.sum_comp (monicEquiv K n) (fun D => W D.val)).symm

lemma sum_constant {R : Type} [AddCommMonoid R] (W : K[X] → R) :
    (∑ D : M K 0, W D.val) = W 1 := by
  rw [sum_monomial]
  simp [OddMonic10.M,OddMonic10.V]

lemma signed_zero (W : K[X] → ℤ) : signed 0 W = W 1 := by
  rw [signed,sum_constant (fun z => moebius K z * W z)]
  simp [moebius]

def extend (n : ℕ) (W : K[X] → ℤ) (z : K[X]) :=
  ∑ v : Fin n → K, W (z * OddMonic10.M v)

lemma signed_recurrence {n : ℕ} (hn : 0 < n) (W : K[X] → ℤ) :
    signed n W = -∑ i ∈ range n, signed i (extend (n-i) W) := by
  have h : (∑ A : M K n, dirConv (moebiusM (F:=K) (R:=ℤ)) monicInd A.val * W A.val) = 0 := by
    rw [dirConv_moebiusM_monicInd]
    refine sum_eq_zero fun A _ => ?_
    have he : A.val ≠ 1 := by
      intro e
      have h' := A.2.2
      rw [e,natDegree_one] at h'
      omega
    simp [dirDelta,he]
  rw [sum_M_dirConv_mul] at h
  have e (i : ℕ) : (∑ A : M K i, ∑ B : M K (n-i),
      moebiusM (F:=K) (R:=ℤ) A.val * monicInd B.val * W (A.val*B.val)) =
      signed i (extend (n-i) W) := by
    refine sum_congr rfl fun A _ => ?_
    rw [extend,← sum_monomial (n-i) (fun z => W (A.val*z)),mul_sum]
    exact sum_congr rfl fun B _ => by simp [moebiusM,monicInd,A.2.1,B.2.1]
  simp_rw [e] at h
  have e₀ : extend 0 W = W := by
    ext z
    rw [extend,← sum_monomial 0 (fun x => W (z*x)),sum_constant (fun x => W (z*x))]
    simp
  rw [sum_range_succ,Nat.sub_self,e₀,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

def signedClass (r d : ℕ) (g a : K[X]) :=
  signed (r-d) (fun X => ∑ v : Fin d → K, if g ∣ X*OddMonic10.M v-a then (1:ℤ) else 0)

lemma cast_signedClass (ho : Odd (Fintype.card K)) {r d : ℕ} (hd : d ≤ r) (g a : K[X]) :
    (signedClass r d g a : ℝ) = ap r d g a := by
  rw [ap_eq ho hd,weighted,signedClass,signed,← Equiv.sum_comp (monicEquiv K (r-d))]
  push_cast
  refine sum_congr rfl fun C _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  change (UniqueFactorizationMonoid.moebius (OddMonic10.M C) : ℝ) *
      (if g ∣ OddMonic10.M C * OddMonic10.M J - a then 1 else 0) =
    if g ∣ OddMonic10.M C * OddMonic10.M J - a then
      (UniqueFactorizationMonoid.moebius (OddMonic10.M C) : ℝ) else 0
  rw [mul_ite,mul_one,mul_zero]

end Fruit
end
end

/- FiberTotal -/
section
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Fruit.Fiber
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.AsymmetricRough

variable {K : Type} [Field K] [Fintype K] {g : K[X]} {m : ℕ}

omit [Fintype K] in
private lemma factor_count_degree (Y : K[X]) :
    (normalizedFactors Y).card ≤ Y.natDegree := by
  calc
    _ = ((normalizedFactors Y).map (fun _ => (1 : ℕ))).sum := by simp
    _ ≤ ((normalizedFactors Y).map natDegree).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun p hp => ?_
      exact (irreducible_of_normalized_factor p hp).natDegree_pos
    _ = _ := Y.sum_natDegree_normalizedFactors

/-- A smooth monic is determined by the multiplicities of the distinct primes of g. -/
lemma smooth_count_le (hg : g ≠ 0) (k : ℕ) :
    smoothCount g k ≤ (k + 1) ^ g.natDegree := by
  let code (A : M K k) (P : ↥(factorSet g)) : Fin (k + 1) :=
    ⟨(normalizedFactors A.val).count P.val, Nat.lt_succ_of_le
      ((Multiset.count_le_card _ _).trans ((factor_count_degree A.val).trans_eq A.2.2))⟩
  have outside (A : M K k) (ha : isSmooth g A.val) (P : K[X]) (hP : P ∉ factorSet g) :
      (normalizedFactors A.val).count P = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro h
    have hf : P ∈ factorSet A.val := Multiset.mem_toFinset.mpr h
    obtain ⟨hi,hm,_⟩ := (mem_factorSet A.2.1.ne_zero).mp hf
    exact hP ((mem_factorSet hg).mpr ⟨hi,hm,ha.2 P hf⟩)
  have hcard : (factorSet g).card ≤ g.natDegree :=
    (Multiset.toFinset_card_le (normalizedFactors g)).trans (factor_count_degree g)
  calc
    smoothCount g k ≤ (univ : Finset (↥(factorSet g) → Fin (k + 1))).card := by
      unfold smoothCount
      refine Finset.card_le_card_of_injOn code (fun _ _ => mem_univ _) ?_
      intro A hA B hB he
      have hfac : normalizedFactors A.val = normalizedFactors B.val := by
        refine Multiset.ext.mpr fun P => ?_
        by_cases hp : P ∈ factorSet g
        · exact congrArg Fin.val (congrFun he ⟨P,hp⟩)
        · rw [outside A (mem_filter.mp hA).2 P hp,outside B (mem_filter.mp hB).2 P hp]
      apply Subtype.ext
      have heq := congrArg Multiset.prod hfac
      rw [prod_normalizedFactors_eq A.2.1.ne_zero,prod_normalizedFactors_eq B.2.1.ne_zero,
        A.2.1.normalize_eq_self,B.2.1.normalize_eq_self] at heq
      exact heq
    _ = (k + 1) ^ (factorSet g).card := by
      rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos k) hcard

lemma signed_coprime_eq (hg : g ≠ 0) (k : ℕ) :
    (Fruit.signed k (fun X => if IsCoprime X g then 1 else 0) : ℝ) =
      radicalSmoothWeight (R := ℝ) g k := by
  rw [← sum_M_moebius_coprime_eq_smooth_sub (R := ℝ) hg k,Finset.sum_filter,
    Fruit.signed,Int.cast_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : IsCoprime A.val g <;> simp [h]

/-- Both nonnegative terms in the exact difference satisfy the same bound. -/
theorem signed_coprime_bound (hg : g ≠ 0) (k : ℕ) :
    |(Fruit.signed k (fun X => if IsCoprime X g then 1 else 0) : ℝ)| ≤
      ((k : ℝ) + 1) ^ g.natDegree * (Fintype.card K : ℝ) := by
  rw [signed_coprime_eq hg,radicalSmoothWeight]
  have hq : (1 : ℝ) ≤ Fintype.card K := Nat.one_le_cast.mpr Fintype.card_pos
  have hj (j : ℕ) (hle : j ≤ k) :
      (smoothCount g j : ℝ) ≤ ((k : ℝ) + 1) ^ g.natDegree := by
    exact_mod_cast (smooth_count_le hg j).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ hle) g.natDegree)
  have hu := (hj k le_rfl).trans (le_mul_of_one_le_right (by positivity) hq)
  refine abs_sub_le_iff.mpr ⟨(sub_le_self _ ?_).trans hu,
    (sub_le_self _ (by positivity)).trans ?_⟩
  · split <;> positivity
  · split
    · positivity
    · rw [mul_comm (Fintype.card K : ℝ)]
      exact mul_le_mul_of_nonneg_right (hj _ (Nat.sub_le ..)) (by positivity)

theorem signed_coprime_total (k : ℕ) (hg : g ∈ monics K m) :
    |(Fruit.signed k (fun X => if IsCoprime X g then 1 else 0) : ℝ)| ≤
      (2 : ℝ) * ((k : ℝ) + 1) ^ m * (Fintype.card K : ℝ) := by
  obtain ⟨hm,he⟩ := mem_monics.mp hg
  have h := signed_coprime_bound hm.ne_zero k
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity))

end Fruit.Fiber
end
end

/- WordCopSum -/
section
open Finset Polynomial OddTwin
open scoped Classical
noncomputable section
namespace Fruit.Word

variable {K : Type} [Field K] [Fintype K]

def copSum (r d : ℕ) (g : K[X]) : ℤ :=
  signed (r - d) (fun X => ∑ v : Fin d → K,
    if IsCoprime (X * OddMonic10.M v) g then (1 : ℤ) else 0)

end Fruit.Word
end
end

/- FiberMark -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit.Fiber

variable {K : Type} [Field K] [Fintype K]

lemma restrict_mul {P : K[X]} {p n : ℕ} (hP : P ∈ monics K p) (hpn : p ≤ n)
    (test : K[X] → Prop) [DecidablePred test] (w : K[X] → ℝ) :
    (∑ Z ∈ ((monics K n).filter test).filter (fun Z => P ∣ Z), w Z) =
      ∑ Y ∈ (monics K (n-p)).filter (fun Y => test (P*Y)), w (P*Y) := by
  obtain ⟨hp,he⟩ := mem_monics.mp hP
  refine (sum_bij (fun Y _ => P*Y) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro Y hY
    obtain ⟨hY,ht⟩ := mem_filter.mp hY
    obtain ⟨hy,hd⟩ := mem_monics.mp hY
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_monics.mpr ⟨hp.mul hy,?_⟩,ht⟩,dvd_mul_right _ _⟩
    rw [hp.natDegree_mul hy,he,hd,Nat.add_sub_of_le hpn]
  · exact fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h
  · intro Z hZ
    obtain ⟨hZ,Y,rfl⟩ := mem_filter.mp hZ
    obtain ⟨hZ,ht⟩ := mem_filter.mp hZ
    obtain ⟨hz,hd⟩ := mem_monics.mp hZ
    have hy := hp.of_mul_monic_left hz
    rw [hp.natDegree_mul hy,he] at hd
    exact ⟨Y,mem_filter.mpr ⟨mem_monics.mpr ⟨hy,by omega⟩,ht⟩,rfl⟩

omit [Fintype K] in
lemma mob_mul_prime {P : K[X]} (hi : Irreducible P) (Y : K[X]) :
    mob (P*Y) = if P ∣ Y then 0 else -mob Y := by
  by_cases h : P ∣ Y
  · rw [ite_eq_left h]
    obtain ⟨Z,rfl⟩ := h
    have hs : ¬ Squarefree (P*(P*Z)) :=
      fun hsf => hi.not_isUnit (hsf P ⟨Z,by ring⟩)
    exact ite_eq_right hs
  · have hr := hi.isRelPrime_iff_not_dvd.mpr h
    rw [ite_eq_right h,mob_eq,mob_eq,hr.moebius_mul,hi.moebius_eq]
    simp

lemma mark_multiple {P : K[X]} (hp : P.Monic) (Y : K[X]) (d : ℕ) :
    (∑ J ∈ ((monics K d).filter (fun J => J ∣ P*Y)).filter (fun J => P ∣ J),
        mob (P*Y / J)) =
      if P.natDegree ≤ d then mark (d-P.natDegree) Y else 0 := by
  by_cases hd : P.natDegree ≤ d
  · rw [ite_eq_left hd,restrict_mul (mem_monics.mpr ⟨hp,rfl⟩) hd]
    simp only [mul_dvd_mul_iff_left hp.ne_zero,mark]
    refine sum_congr rfl fun J hJ => ?_
    rw [EuclideanDomain.mul_div_mul_cancel hp.ne_zero (mem_filter.mp hJ).2]
  · rw [ite_eq_right hd]
    refine sum_eq_zero fun J hJ => ?_
    obtain ⟨hj,hdiv⟩ := mem_filter.mp hJ
    obtain ⟨hm,he⟩ := mem_monics.mp (mem_filter.mp hj).1
    exact (hd ((natDegree_le_of_dvd hdiv hm.ne_zero).trans_eq he)).elim

lemma mark_other {P : K[X]} (hi : Irreducible P) (Y : K[X]) (d : ℕ) :
    (∑ J ∈ ((monics K d).filter (fun J => J ∣ P*Y)).filter (fun J => ¬ P ∣ J),
        mob (P*Y / J)) =
      if P ∣ Y then 0 else -mark d Y := by
  have cancel (J : K[X]) (hn : ¬ P ∣ J) : J ∣ P*Y ↔ J ∣ Y :=
    ⟨(hi.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left,
      fun h => dvd_mul_of_dvd_right h P⟩
  by_cases hy : P ∣ Y
  · rw [ite_eq_left hy]
    refine sum_eq_zero fun J hJ => ?_
    obtain ⟨hj,hn⟩ := mem_filter.mp hJ
    obtain ⟨hm,hd⟩ := mem_filter.mp hj
    have hv := (cancel J hn).mp hd
    have he := EuclideanDomain.mul_div_cancel' (mem_monics.mp hm).1.ne_zero hv
    have hq : P ∣ Y / J := (hi.prime.dvd_or_dvd (show P ∣ J * (Y / J) by
      rw [he]; exact hy)).resolve_left hn
    rw [EuclideanDomain.mul_div_assoc P hv,mob_mul_prime hi,ite_eq_left hq]
  · rw [ite_eq_right hy,mark,← sum_neg_distrib]
    refine sum_congr ?_ ?_
    · ext J
      simp only [mem_filter]
      constructor
      · exact fun h => ⟨h.1.1,(cancel J h.2).mp h.1.2⟩
      · exact fun h => ⟨⟨h.1,dvd_mul_of_dvd_right h.2 P⟩,fun hj => hy (hj.trans h.2)⟩
    · intro J hJ
      obtain ⟨hj,hv⟩ := mem_filter.mp hJ
      have hq : ¬ P ∣ Y / J := by
        intro h
        have hm := (mem_monics.mp hj).1
        exact hy ((dvd_mul_of_dvd_right h J).trans
          (dvd_of_eq (EuclideanDomain.mul_div_cancel' hm.ne_zero hv)))
      rw [EuclideanDomain.mul_div_assoc P hv,mob_mul_prime hi,ite_eq_right hq]

lemma mark_mul_prime {P : K[X]} (hp : P.Monic) (hi : Irreducible P)
    (Y : K[X]) (d : ℕ) :
    mark d (P*Y) = (if P.natDegree ≤ d then mark (d-P.natDegree) Y else 0) +
      (if P ∣ Y then 0 else -mark d Y) := by
  change (∑ J ∈ (monics K d).filter (fun J => J ∣ P*Y), mob (P*Y / J)) = _
  rw [← sum_filter_add_sum_filter_not _ (fun J => P ∣ J),mark_multiple hp,mark_other hi]

lemma mark_linear (t : K) (Y : K[X]) (d : ℕ) :
    mark d ((X-C t)*Y) = (if d = 0 then 0 else mark (d-1) Y) -
      (if Y.eval t = 0 then 0 else mark d Y) := by
  rw [mark_mul_prime (monic_X_sub_C t) (irreducible_X_sub_C t),
    natDegree_X_sub_C,dvd_iff_isRoot,IsRoot.def]
  by_cases hd : d = 0
  · by_cases he : Y.eval t = 0 <;> simp [hd,he]
  · by_cases he : Y.eval t = 0 <;> simp [hd,he,show 1 ≤ d by omega,sub_eq_add_neg]

lemma mark_one (d : ℕ) : |mark d (1 : K[X])| ≤ 1 := by
  have ht : ((monics K d).filter (fun J => J ∣ (1 : K[X]))) ⊆ {1} := by
    intro J hJ
    obtain ⟨hj,hd⟩ := mem_filter.mp hJ
    exact mem_singleton.mpr ((mem_monics.mp hj).1.isUnit_iff.mp (isUnit_of_dvd_one hd))
  unfold mark
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _)).trans ?_
  simp [mob_eq]

lemma abs_mark (d : ℕ) (Y : K[X]) (hy : Y.Monic) :
    |mark d Y| ≤ (2:ℝ)^Y.natDegree := by
  induction Y using WellFounded.induction
      (measure (fun P : K[X] => P.natDegree)).wf generalizing d with
  | h Y ih =>
    by_cases hu : IsUnit Y
    · rw [hy.isUnit_iff.mp hu,natDegree_one,pow_zero]
      exact mark_one d
    obtain ⟨P,hp,hi,Z,rfl⟩ := exists_monic_irreducible_factor Y hu
    have hz := hp.of_mul_monic_left hy
    have hpos : 0 < P.natDegree := by
      by_contra! h
      exact hi.not_isUnit (hp.isUnit_iff.mpr (eq_one_of_monic_natDegree_zero hp (by omega)))
    have hlt : Z.natDegree < (P*Z).natDegree := by rw [hp.natDegree_mul hz]; omega
    have bound (j : ℕ) : |mark j Z| ≤ (2:ℝ)^Z.natDegree := ih Z hlt j hz
    have hstep : (2:ℝ)^(Z.natDegree+1) ≤ 2^(P*Z).natDegree :=
      pow_le_pow_right₀ (by norm_num) hlt
    rw [mark_mul_prime hp hi]
    refine (abs_add_le _ _).trans (le_trans ?_ hstep)
    rw [pow_succ]
    split_ifs <;> simp only [abs_neg,abs_zero] <;>
      linarith [bound (d-P.natDegree),bound d,show (0:ℝ) ≤ 2^Z.natDegree by positivity]

end Fruit.Fiber
end
end

/- FiberSplit -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit.Fiber

variable {K : Type} [Field K] [Fintype K] {r m d : ℕ} {g a : K[X]} {t z : K}

/-- Sum on the original class with one prescribed evaluation. -/
def valueSum (r d : ℕ) (g a : K[X]) (t z : K) : ℝ :=
  ∑ Y ∈ ((monics K r).filter (fun Y => g ∣ Y-a)).filter (fun Y => Y.eval t = z), mark d Y

lemma sum_values (r d : ℕ) (g a : K[X]) (t : K) :
    ∑ z : K, valueSum r d g a t z = ap r d g a :=
  sum_fiberwise _ (fun Y : K[X] => Y.eval t) (mark d)

/-- A representative in the joint class. No degree condition is imposed on a. -/
def liftValue (g a : K[X]) (t z : K) : K[X] :=
  a + g * C ((z - a.eval t) / g.eval t)

omit [Fintype K] in
lemma lift_eval (ht : g.eval t ≠ 0) (a : K[X]) (z : K) :
    (liftValue g a t z).eval t = z := by
  rw [liftValue,eval_add,eval_mul,eval_C,mul_div_cancel₀ _ ht]
  ring

omit [Fintype K] in
lemma linear_unit (ht : g.eval t ≠ 0) : IsCoprime (X-C t) g :=
  (irreducible_X_sub_C t).coprime_iff_not_dvd.mpr (by
    rwa [dvd_iff_isRoot,IsRoot.def])

omit [Fintype K] in
lemma lift_unit (ha : IsCoprime a g) (ht : g.eval t ≠ 0) (hz : z ≠ 0) :
    IsCoprime (liftValue g a t z) (g*(X-C t)) := by
  apply IsCoprime.mul_right
  · exact IsCoprime.add_mul_left_left_iff.mpr ha
  · apply IsCoprime.symm
    apply linear_unit
    rwa [lift_eval ht]

lemma append_monic (hg : g ∈ monics K m) (t : K) :
    g*(X-C t) ∈ monics K (m+1) := by
  obtain ⟨hp,he⟩ := mem_monics.mp hg
  refine mem_monics.mpr ⟨hp.mul (monic_X_sub_C t),?_⟩
  rw [hp.natDegree_mul (monic_X_sub_C t),he,natDegree_X_sub_C]

omit [Fintype K] in
lemma append_squarefree (hs : Squarefree g) (ht : g.eval t ≠ 0) :
    Squarefree (g*(X-C t)) :=
  squarefree_mul_iff.mpr ⟨(linear_unit ht).symm.isRelPrime,hs,
    (irreducible_X_sub_C t).squarefree⟩

omit [Fintype K] in
lemma lift_dvd (ht : g.eval t ≠ 0) (a Y : K[X]) (z : K) :
    g*(X-C t) ∣ Y-liftValue g a t z ↔ g ∣ Y-a ∧ Y.eval t = z := by
  have h₁ : g ∣ Y-liftValue g a t z ↔ g ∣ Y-a := by
    rw [liftValue,← sub_sub,dvd_sub_left (dvd_mul_right _ _)]
  have h₂ : X-C t ∣ Y-liftValue g a t z ↔ Y.eval t = z := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,lift_eval ht,sub_eq_zero]
  rw [← h₁,← h₂]
  exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
    fun h => (linear_unit ht).symm.mul_dvd h.1 h.2⟩

lemma value_eq_ap (ht : g.eval t ≠ 0) (r d : ℕ) (a : K[X]) (z : K) :
    valueSum r d g a t z = ap r d (g*(X-C t)) (liftValue g a t z) := by
  unfold valueSum ap
  refine sum_congr ?_ (fun _ _ => rfl)
  ext Y
  simp only [mem_filter,lift_dvd ht,and_assoc]

/-- Strip one copy of the added linear prime. The last summand retains all higher orders. -/
lemma zero_step (hr : 1 ≤ r) (ha : IsCoprime a g) (ht : g.eval t ≠ 0) (d : ℕ) :
    ∃ b : K[X], IsCoprime b g ∧
      valueSum r d g a t 0 =
        (if d = 0 then 0 else ap (r-1) (d-1) g b) -
          ap (r-1) d g b + valueSum (r-1) d g b t 0 := by
  obtain ⟨b,hb,he⟩ := progression_class ha (linear_unit ht)
  refine ⟨b,hb,?_⟩
  have hp : X-C t ∈ monics K 1 := mem_monics.mpr ⟨monic_X_sub_C t,natDegree_X_sub_C t⟩
  have hdiv (Y : K[X]) : Y.eval t = 0 ↔ X-C t ∣ Y := by rw [dvd_iff_isRoot,IsRoot.def]
  have hmul : valueSum r d g a t 0 =
      ∑ Y ∈ (monics K (r-1)).filter (fun Y => g ∣ Y-b), mark d ((X-C t)*Y) := by
    unfold valueSum
    simp only [hdiv]
    rw [restrict_mul hp hr]
    simp only [he]
  rw [hmul]
  have hmark (Y : K[X]) :
      mark d ((X-C t)*Y) = (if d = 0 then 0 else mark (d-1) Y) -
          mark d Y + (if Y.eval t = 0 then mark d Y else 0) := by
    rw [mark_linear]
    by_cases h : Y.eval t = 0 <;> simp [h]
  simp_rw [hmark]
  rw [sum_add_distrib,sum_sub_distrib]
  unfold ap valueSum
  rw [sum_filter (s := (monics K (r-1)).filter (fun Y => g ∣ Y-b))
    (fun Y => Y.eval t = 0) (mark d)]
  by_cases hd : d = 0 <;> simp only [hd,↓reduceIte,sum_const_zero]

lemma class_unique (hm : 0 < m) (hg : g ∈ monics K m)
    {Y Z : K[X]} (hY : Y ∈ monics K m) (hZ : Z ∈ monics K m)
    (hy : g ∣ Y-a) (hz : g ∣ Z-a) : Y = Z := by
  have hdiv := dvd_sub hy hz
  rw [sub_sub_sub_cancel_right] at hdiv
  obtain ⟨hym,hyd⟩ := mem_monics.mp hY
  obtain ⟨hzm,hzd⟩ := mem_monics.mp hZ
  have hsmall : (Y-Z).natDegree < m :=
    IsMonicOfDegree.natDegree_sub_lt hm.ne' ⟨hyd,hym⟩ ⟨hzd,hzm⟩
  by_contra hn
  exact hsmall.not_ge ((mem_monics.mp hg).2.ge.trans (natDegree_le_of_dvd hdiv (sub_ne_zero.mpr hn)))

lemma base_sum (hm : 0 < m) (hg : g ∈ monics K m) (d : ℕ) (a : K[X])
    (s : Finset K[X]) (hs : s ⊆ (monics K m).filter (fun Y => g ∣ Y-a)) :
    |∑ Y ∈ s, mark d Y| ≤ (2:ℝ)^m := by
  rcases s.eq_empty_or_nonempty with he | ⟨Y,hy⟩
  · rw [he,sum_empty,abs_zero]
    positivity
  obtain ⟨hY,hya⟩ := mem_filter.mp (hs hy)
  rw [sum_eq_single_of_mem Y hy]
  · obtain ⟨hym,hyd⟩ := mem_monics.mp hY
    exact (abs_mark d Y hym).trans_eq (by rw [hyd])
  · intro Z hz hne
    obtain ⟨hZ,hza⟩ := mem_filter.mp (hs hz)
    exact (hne (class_unique hm hg hZ hY hza hya)).elim

lemma trivial_ap (r d : ℕ) (g a : K[X]) :
    |ap r d g a| ≤ q K ^ r * (2:ℝ)^r := by
  rw [ap,sum_filter,sum_monics]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin r → K, (2:ℝ)^r := by
      refine sum_le_sum fun v _ => ?_
      split
      · obtain ⟨hm,he⟩ := OddMonic10.spec v
        exact (abs_mark d _ hm).trans_eq (by rw [he])
      · rw [abs_zero]
        positivity
    _ = _ := by simp [q]

end Fruit.Fiber
end
end

/- FiberBound -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit.Fiber

variable {K : Type} [Field K] [Fintype K] {r m d : ℕ} {g a : K[X]} {t : K}

/-- Good nonzero values after appending a linear factor. The exceptional set may vary
with the field, modulus, representative and point. -/
def GoodAt (K : Type) [Field K] [Fintype K] (r m d H : ℕ) (A : ℝ) : Prop :=
  ∀ g ∈ monics K m, Squarefree g → ∀ a : K[X], IsCoprime a g →
    ∀ t : K, g.eval t ≠ 0 → ∃ bad : Finset K, bad.card ≤ H ∧
      ∀ z : K, z ≠ 0 → z ∉ bad →
        |ap r d (g*(X-C t)) (liftValue g a t z)| ≤ A * Real.sqrt (q K)^(r-m-1)

/-- One may restrict the allowed characteristics, for example to a fixed prime. -/
def GoodValues (allow : ℕ → Prop) : Prop :=
  ∀ r m d : ℕ, 2 ≤ m → m < r → d < m →
    ∃ (N H : ℕ) (A : ℝ), 0 ≤ A ∧
      ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) → allow (ringChar K) →
        N ≤ Fintype.card K → GoodAt K r m d H A

/-- Keep zero slices for every fresh point in the induction invariant. -/
def Estimate (K : Type) [Field K] [Fintype K] (r m d : ℕ) (B : ℝ) : Prop :=
  ∀ g ∈ monics K m, Squarefree g → ∀ a : K[X], IsCoprime a g →
    |ap r d g a| ≤ B * Real.sqrt (q K)^(r-m+1) ∧
      ∀ t : K, g.eval t ≠ 0 →
        |valueSum r d g a t 0| ≤ B * Real.sqrt (q K)^(r-m+1)

lemma sqrt_one_le (K : Type) [Field K] [Fintype K] : 1 ≤ Real.sqrt (q K) :=
  Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)

lemma estimate_base (K : Type) [Field K] [Fintype K] (hm : 0 < m) (d : ℕ) :
    Estimate K m m d ((2:ℝ)^m) := by
  intro g hg _ a _
  have h : (2:ℝ)^m ≤ 2^m * Real.sqrt (q K)^(m-m+1) :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (sqrt_one_le K))
  exact ⟨(base_sum hm hg d a _ (Finset.Subset.refl _)).trans h,
    fun _ _ => (base_sum hm hg d a _ (filter_subset _ _)).trans h⟩

lemma zero_bound {B D : ℝ} (hr : m < r) (hD : 0 ≤ D)
    (prev : Estimate K (r-1) m d B) (lower : Estimate K (r-1) m (d-1) D)
    (hg : g ∈ monics K m) (hs : Squarefree g) (ha : IsCoprime a g) (ht : g.eval t ≠ 0) :
    |valueSum r d g a t 0| ≤ (D+2*B) * Real.sqrt (q K)^(r-m) := by
  obtain ⟨b,hb,he⟩ := zero_step (by omega : 1 ≤ r) ha ht d
  obtain ⟨hmain,hrest⟩ := prev g hg hs b hb
  have hz := hrest t ht
  have hj := (lower g hg hs b hb).1
  rw [show r-1-m+1=r-m by omega] at hmain hz hj
  have hfirst :
      |if d = 0 then (0:ℝ) else ap (r-1) (d-1) g b| ≤ D * Real.sqrt (q K)^(r-m) := by
    split
    · rw [abs_zero]
      positivity
    · exact hj
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add hfirst hmain)) hz).trans ?_)
  exact le_of_eq (by ring)

/-- The two powers of the square root pay for the full set of values. -/
lemma sum_bound {A B : ℝ} {H s : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpos : 0 < s) (bad : Finset K) (hbad : bad.card ≤ H) (f : K → ℝ)
    (hex : ∀ z ∈ bad, |f z| ≤ B * Real.sqrt (q K)^s)
    (hgood : ∀ z ∉ bad, |f z| ≤ A * Real.sqrt (q K)^(s-1)) :
    |∑ z : K, f z| ≤ ((H:ℝ)*B+A)*Real.sqrt (q K)^(s+1) := by
  have hq : 1 ≤ Real.sqrt (q K) := sqrt_one_le K
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ bad),add_mul]
  apply add_le_add
  · have h : univ.filter (fun z => z ∈ bad) = bad := by ext; simp
    rw [h]
    refine (sum_le_card_nsmul _ _ _ hex).trans ?_
    rw [nsmul_eq_mul,mul_assoc (H:ℝ)]
    exact mul_le_mul (by exact_mod_cast hbad)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) hB)
      (by positivity) (by positivity)
  · refine (sum_le_card_nsmul _ _ _ (fun z hz => hgood z (mem_filter.mp hz).2)).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (show (((univ : Finset K).filter (fun z => z ∉ bad)).card:ℝ) ≤ q K by
        unfold q
        exact_mod_cast card_le_univ _) (by positivity)).trans ?_
    rw [show s+1=s-1+2 by omega,pow_add,Real.sq_sqrt (by unfold q; positivity)]
    exact le_of_eq (by ring)

lemma estimate_step {A B D E : ℝ} {H N : ℕ}
    (hr : m < r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (prev : Estimate K (r-1) m d B) (lower : Estimate K (r-1) m (d-1) D)
    (extra : Estimate K r (m+1) d E)
    (good : N ≤ Fintype.card K → GoodAt K r m d H A) :
    Estimate K r m d
      ((((H:ℝ)+1)*(D+2*B+E)+A) + ((N:ℝ)+m)^r * 2^r) := by
  intro g hg hs a ha
  let F := D+2*B+E
  let L := ((H:ℝ)+1)*F+A
  let T := ((N:ℝ)+m)^r * 2^r
  have hF : 0 ≤ F := by unfold F; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hq := sqrt_one_le K
  have hz (u : K) (hu : g.eval u ≠ 0) :
      |valueSum r d g a u 0| ≤ F * Real.sqrt (q K)^(r-m) :=
    (zero_bound hr hD prev lower hg hs ha hu).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) (by positivity))
  constructor
  · by_cases hsize : N ≤ Fintype.card K ∧ m < Fintype.card K
    · obtain ⟨hp,he⟩ := mem_monics.mp hg
      have fresh : ∃ u : K, g.eval u ≠ 0 := not_forall.mp fun h =>
        hp.ne_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero g Function.injective_id h
          (he.trans_lt hsize.2))
      obtain ⟨u,hu⟩ := fresh
      obtain ⟨bad,hbad,hreg⟩ := good hsize.1 g hg hs a ha u hu
      rw [← sum_values r d g a u]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hT)
        (show 0 ≤ Real.sqrt (q K)^(r-m+1) by positivity))
      have hcard : (insert 0 bad).card ≤ H+1 :=
        (card_insert_le 0 bad).trans (Nat.succ_le_succ hbad)
      have all (z : K) (_hzbad : z ∈ insert 0 bad) :
          |valueSum r d g a u z| ≤ F * Real.sqrt (q K)^(r-m) := by
        by_cases hez : z = 0
        · subst z
          exact hz u hu
        rw [value_eq_ap hu]
        have h := (extra _ (append_monic hg u) (append_squarefree hs hu) _
          (lift_unit ha hu hez)).1
        rw [show r-(m+1)+1=r-m by omega] at h
        exact h.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity : 0 ≤ D+2*B)) (by positivity))
      have regular (z : K) (hne : z ∉ insert 0 bad) :
          |valueSum r d g a u z| ≤ A * Real.sqrt (q K)^(r-m-1) := by
        rw [mem_insert,not_or] at hne
        rw [value_eq_ap hu]
        exact hreg z hne.1 hne.2
      simpa only [Nat.cast_add,Nat.cast_one,F] using
        sum_bound hA hF (by omega : 0 < r-m) _ hcard (valueSum r d g a u) all regular
    · have hsmall : q K ≤ (N:ℝ)+m := by
        unfold q
        exact_mod_cast (show Fintype.card K ≤ N+m by omega)
      have hb : q K ^ r * (2:ℝ)^r ≤ T := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by unfold q; positivity) hsmall r) (by positivity)
      exact (trivial_ap r d g a).trans (hb.trans ((le_add_of_nonneg_left hL).trans
        (le_mul_of_one_le_right (add_nonneg hL hT) (one_le_pow₀ hq))))
  · intro u hu
    have hFL : F ≤ L :=
      (le_mul_of_one_le_left hF (by simp : (1:ℝ) ≤ (H:ℝ)+1)).trans
        (le_add_of_nonneg_right hA)
    exact (hz u hu).trans (mul_le_mul (hFL.trans (le_add_of_nonneg_right hT))
      (pow_le_pow_right₀ hq (by omega)) (by positivity) (add_nonneg hL hT))

variable {allow : ℕ → Prop}

/-- All three recursive calls have strictly smaller free length.
Small fields are included in the conclusion. -/
theorem simultaneous (good : GoodValues allow) (hm : 2 ≤ m) (hmr : m ≤ r) (hd : d < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [Fintype K],
      Odd (Fintype.card K) → allow (ringChar K) → Estimate K r m d B := by
  induction he : r-m using Nat.strong_induction_on generalizing r m d with
  | ind s ih =>
    rcases hmr.eq_or_lt with h | h
    · subst r
      exact ⟨2^m,by positivity,fun K _ _ _ _ => estimate_base K (by omega) d⟩
    have shorter := @ih (s-1) (by omega)
    obtain ⟨B,hB,prev⟩ := shorter (r:=r-1) (m:=m) (d:=d)
      hm (by omega) hd (by omega)
    obtain ⟨D,hD,lower⟩ := shorter (r:=r-1) (m:=m) (d:=d-1)
      hm (by omega) (by omega) (by omega)
    obtain ⟨E,hE,extra⟩ := shorter (r:=r) (m:=m+1) (d:=d)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨N,H,A,hA,hgood⟩ := good r m d hm h hd
    refine ⟨(((H:ℝ)+1)*(D+2*B+E)+A) + ((N:ℝ)+m)^r * 2^r,by positivity,?_⟩
    intro K _ _ ho hp
    exact estimate_step h hA hB hD hE (prev K ho hp) (lower K ho hp)
      (extra K ho hp) (hgood K ho hp)

theorem ap_bound (good : GoodValues allow) (hm : 2 ≤ m) (hmr : m ≤ r) (hd : d < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [Fintype K],
      Odd (Fintype.card K) → allow (ringChar K) →
      ∀ g ∈ monics K m, Squarefree g → ∀ a : K[X], IsCoprime a g →
        |ap r d g a| ≤ B * Real.sqrt (q K)^(r-m+1) := by
  obtain ⟨B,hB,h⟩ := simultaneous good hm hmr hd
  exact ⟨B,hB,fun K _ _ ho hp g hg hs a ha => (h K ho hp g hg hs a ha).1⟩

theorem signedClass_bound (good : GoodValues allow) (hm : 2 ≤ m) (hmr : m ≤ r) (hd : d < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [Fintype K],
      Odd (Fintype.card K) → allow (ringChar K) →
      ∀ g ∈ monics K m, Squarefree g → ∀ a : K[X], IsCoprime a g →
        |(signedClass r d g a : ℝ)| ≤ B * Real.sqrt (q K)^(r-m+1) := by
  obtain ⟨B,hB,h⟩ := ap_bound good hm hmr hd
  refine ⟨B,hB,?_⟩
  intro K _ _ ho hp g hg hs a ha
  rw [cast_signedClass ho (hd.le.trans hmr)]
  exact h K ho hp g hg hs a ha

theorem all_odd (good : GoodValues (fun _ => True)) (hm : 2 ≤ m) (hmr : m ≤ r) (hd : d < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [Fintype K],
      Odd (Fintype.card K) → ∀ g ∈ monics K m, Squarefree g →
      ∀ a : K[X], IsCoprime a g →
        |ap r d g a| ≤ B * Real.sqrt (Fintype.card K)^(r-m+1) := by
  obtain ⟨B,hB,h⟩ := ap_bound good hm hmr hd
  exact ⟨B,hB,fun K _ _ ho => h K ho trivial⟩

end Fruit.Fiber
end
end

/- Orbit -/
section
open Dwork Finset Function Polynomial TgfqtShortProof
open scoped Classical
noncomputable section
namespace Fruit.Orbit

variable {K L : Type} [Field K] [Field L] [Fintype L] {I : Type} [Fintype I]

lemma agree {A : Type} {u v : Fintype A} :
    @Finset.univ A u = @Finset.univ A v := by
  rw [Subsingleton.elim u v]

def test (f : K →+* L) (g a : K[X]) (W : Polynomial (MvPolynomial I K)) (z : L[X]) : ℤ :=
  ∑ u : I → L, if g.map f ∣ z * W.map (MvPolynomial.eval₂Hom f u) - a.map f
    then (1:ℤ) else 0

def addFactor (j : ℕ) (W : Polynomial (MvPolynomial I K)) :
    Polynomial (MvPolynomial (Fin j ⊕ I) K) :=
  stdMon (n:=j) (fun i => MvPolynomial.X (Sum.inl i)) *
    W.map (MvPolynomial.rename (R:=K) Sum.inr).toRingHom

lemma test_add (f : K →+* L) (g a : K[X]) (j : ℕ) (W : Polynomial (MvPolynomial I K)) :
    extend j (test f g a W) = test f g a (addFactor j W) := by
  funext z
  unfold extend test
  rw [← Fintype.sum_prod_type']
  symm
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin j) I L)]
  apply Finset.sum_congr agree
  intro u _
  have hc : (MvPolynomial.eval₂Hom f u).comp
      (MvPolynomial.rename (R:=K) (@Sum.inr (Fin j) I)).toRingHom =
      MvPolynomial.eval₂Hom f (u ∘ Sum.inr) :=
    RingHom.ext (fun x => MvPolynomial.eval₂Hom_rename _ _ _ _)
  rw [addFactor,Polynomial.map_mul,map_stdMon,Polynomial.map_map,hc]
  simp only [MvPolynomial.eval₂Hom_X',← mul_assoc]
  rfl

def equations (g a : K[X]) (W : Polynomial (MvPolynomial I K)) (i : ℕ) :=
  (Polynomial.modByMonic (W - a.map MvPolynomial.C) (g.map MvPolynomial.C)).coeff i

lemma test_one (f : K →+* L) {g : K[X]} (hg : g.Monic) (a : K[X])
    (W : Polynomial (MvPolynomial I K)) :
    test f g a W 1 = (Nat.card (solutionSet f (equations g a W)) : ℤ) := by
  have h (u : I → L) :
      (∀ i, MvPolynomial.eval₂Hom f u (equations g a W i) = 0) ↔
      g.map f ∣ W.map (MvPolynomial.eval₂Hom f u) - a.map f := by
    have hf : (MvPolynomial.eval₂Hom f u).comp MvPolynomial.C = f :=
      RingHom.ext fun x => MvPolynomial.eval₂Hom_C f u x
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hg.map f),Polynomial.ext_iff]
    simp only [equations,← Polynomial.coeff_map,
      Polynomial.map_modByMonic _ (hg.map MvPolynomial.C),Polynomial.map_sub,
      Polynomial.map_map,hf,Polynomial.coeff_zero]
  rw [Nat.card_eq_fintype_card]
  unfold solutionSet
  rw [Fintype.card_subtype]
  simp only [test,one_mul,Finset.sum_boole,h]

variable {p b j : ℕ} [Fact p.Prime]

lemma dilated {A : Type} (P : A → MvPolynomial I (FExt p b 1)) (hb : 1 ≤ b)
    (hj : 1 ≤ j) : integerOrbits (fun s => geoCount P (j*s)) := by
  let V (s : ℕ) := univ.image (toGeometric P (j*s))
  apply orbits_of_fixed ((geoFrob P hb)^[j]) V
  · intro s hs x
    unfold IsPeriodicPt
    rw [← Function.iterate_mul]
    change _ ↔ IsPeriodicPt (geoFrob P hb) (j*s) x
    rw [← periodic_iff P hb (Nat.mul_pos hj hs)]
    simp [V,Set.mem_range]
  intro s _
  have h : Injective (toGeometric P (j*s)) :=
    pushPoint_injective (f:=fqSubfieldIncl p b (j*s)) (P:=P)
      (FqSubfield p b (j*s)).subtype rfl
  dsimp only [V,geoCount]
  rw [Finset.card_image_of_injective _ h,card_univ,Nat.card_eq_fintype_card]

def push (e : K ≃+* FExt p b 1) (g a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K))
    (s : ℕ) : ℤ :=
  signed n (test ((fqSubfieldIncl p b s).comp e.toRingHom) g a W)

lemma integral_push (e : K ≃+* FExt p b 1) (hb : 1 ≤ b) (hj : 1 ≤ j)
    {g : K[X]} (hg : g.Monic) (a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K)) :
    IntegralTrace (fun s => push e g a n W (j*s)) := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      let P := equations g a W
      refine (show IntegralTrace (fun s => geoCount (fun i => (P i).map e.toRingHom) (j*s))
        from integral_zeta (dilated _ hb hj)).congr ?_
      intro s _
      rw [push,signed_zero,test_one _ hg]
      exact (geoCount_congr (s:=j*s) P e.toRingHom
        ((fqSubfieldIncl p b (j*s)).comp e.toRingHom) (RingEquiv.refl _) rfl).symm
    have h := IntegralTrace.sum (range n) (fun i s => push e g a i (addFactor (n-i) W) (j*s))
      (fun i hi => ih i (mem_range.mp hi) _)
    refine h.neg.congr ?_
    intro s _
    simp only [push,signed_recurrence (Nat.pos_of_ne_zero hn),test_add]

lemma push_one [Fintype K] (e : K ≃+* FExt p b 1) {g : K[X]} (hg : g.Monic)
    (a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K)) :
    push e g a n W 1 = signed n (test (RingHom.id K) g a W) := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      let P := equations g a W
      rw [push,signed_zero,signed_zero,test_one _ hg,test_one _ hg]
      rw [← geoCount_congr (s:=1) P e.toRingHom
        ((fqSubfieldIncl p b 1).comp e.toRingHom) (RingEquiv.refl _) rfl]
      exact geoCount_congr P e.toRingHom (RingHom.id K) e rfl
    rw [push,signed_recurrence (Nat.pos_of_ne_zero hn),signed_recurrence
      (Nat.pos_of_ne_zero hn) (test (RingHom.id K) g a W)]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [test_add,test_add]
    exact ih i (mem_range.mp hi) _

def sequence (e : K ≃+* FExt p b 1) (r d : ℕ) (g a : K[X]) : ℕ → ℤ :=
  push e g a (r-d) (stdMon (n:=d) (MvPolynomial.X (R:=K)))

theorem integral (e : K ≃+* FExt p b 1) (hb : 1 ≤ b) (hj : 1 ≤ j)
    {g : K[X]} (hg : g.Monic) (a : K[X]) (r d : ℕ) :
    IntegralTrace (fun s => sequence e r d g a (j*s)) :=
  integral_push e hb hj hg a _ _

theorem value (e : K ≃+* FExt p b 1) (r d : ℕ) (g a : K[X]) (s : ℕ) :
    sequence e r d g a s =
      let f := (fqSubfieldIncl p b s).comp e.toRingHom
      signedClass r d (g.map f) (a.map f) := by
  unfold sequence push signedClass test
  simp only [map_stdMon,MvPolynomial.eval₂Hom_X']
  apply congrArg (signed (r-d))
  funext z
  exact sum_congr agree fun _ _ => rfl

theorem base [Fintype K] (e : K ≃+* FExt p b 1) {g : K[X]} (hg : g.Monic)
    (a : K[X]) (r d : ℕ) :
    sequence e r d g a 1 = signedClass r d g a := by
  rw [sequence,push_one _ hg]
  unfold signedClass test
  simp only [map_stdMon,MvPolynomial.eval₂Hom_X',Polynomial.map_id]
  apply congrArg (signed (r-d))
  funext z
  exact sum_congr agree fun _ _ => rfl

end Fruit.Orbit
end
end

/- Decimation -/
section
open Finset Filter
open scoped Classical
noncomputable section
namespace Fruit.Decimation

lemma period (s : Finset ℂ) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ k : ℕ,
      x^(m*k+1)=y^(m*k+1) → x=y := by
  have chooseOne (p : ℂ × ℂ) :
      ∃ n : ℕ, 0 < n ∧ ((∃ j : ℕ, 0 < j ∧ p.1^j=p.2^j) → p.1^n=p.2^n) := by
    by_cases h : ∃ j : ℕ, 0 < j ∧ p.1^j=p.2^j
    · obtain ⟨j,hj,he⟩ := h
      exact ⟨j,hj,fun _ => he⟩
    exact ⟨1,one_pos,fun e => (h e).elim⟩
  choose n hn hc using chooseOne
  let m := ∏ p ∈ s ×ˢ s, n p
  refine ⟨m,prod_pos (fun p _ => hn p),?_⟩
  intro x hx y hy k h
  by_cases hz : x = 0
  · rw [hz,zero_pow (by omega)] at h
    exact hz.trans (eq_zero_of_pow_eq_zero h.symm).symm
  have hd : n (x,y) ∣ m := dvd_prod_of_mem n (mem_product.mpr ⟨hx,hy⟩)
  have he : x ^ n (x,y) = y ^ n (x,y) := hc (x,y) ⟨_,Nat.succ_pos _,h⟩
  have hmul : x ^ (m*k) = y ^ (m*k) := by
    obtain ⟨a,ha⟩ := hd.trans (dvd_mul_right m k)
    rw [ha,pow_mul,pow_mul,he]
  rw [pow_succ,pow_succ,← hmul] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hz) h

lemma identify (s : Finset ℂ) (w : ℂ → ℂ)
    (h : ∀ n : ℕ, 1 ≤ n → ∑ z ∈ s, w z * z ^ n = 0) :
    ∀ a ∈ s, a ≠ 0 → w a = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert b s hb ih =>
    have hnew : ∀ n : ℕ, 1 ≤ n → ∑ z ∈ s, w z * (z-b) * z ^ n = 0 := by
      intro n hn
      have h₁ := h (n+1) (by omega)
      have h₂ := h n hn
      rw [sum_insert hb] at h₁ h₂
      simp_rw [show ∀ z : ℂ, w z * (z-b) * z^n = w z * z^(n+1) - b * (w z * z^n)
        from fun z => by rw [pow_succ]; ring]
      rw [sum_sub_distrib,← mul_sum]
      rw [pow_succ] at h₁
      linear_combination h₁ - b*h₂
    have hw (a : ℂ) (ha : a ∈ s) (hna : a ≠ 0) : w a = 0 := by
      have hh := ih (fun z => w z*(z-b)) hnew a ha hna
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (by rintro rfl; contradiction))
    intro a ha hna
    rcases mem_insert.mp ha with rfl | hmem
    · have h₁ := h 1 le_rfl
      rw [sum_insert hb,sum_eq_zero (by
        intro z hz
        by_cases h0 : z = 0
        · simp [h0]
        rw [hw z hz h0,zero_mul]),add_zero,pow_one] at h₁
      exact (mul_eq_zero.mp h₁).resolve_right hna
    exact hw a hmem hna

lemma compare {s t : Finset ℂ} (c f : ℂ → ℂ)
    (h₀ : 0 ∉ s)
    (he : ∀ n : ℕ, 1 ≤ n → ∑ z ∈ s, c z*z^n = ∑ z ∈ t, f z*z^n) :
    ∑ z ∈ s, ‖c z‖ ≤ ∑ z ∈ t, ‖f z‖ := by
  let w (z : ℂ) := (if z ∈ s then c z else 0) - (if z ∈ t then f z else 0)
  have hh (n : ℕ) (hn : 1 ≤ n) : ∑ z ∈ s ∪ t, w z*z^n = 0 := by
    simp only [w,sub_mul,ite_mul,zero_mul,sum_sub_distrib,← sum_filter]
    rw [show (s ∪ t).filter (· ∈ s) = s by ext; simp,
      show (s ∪ t).filter (· ∈ t) = t by ext; simp,he n hn,sub_self]
  have eq (z : ℂ) (hz : z ∈ s) : c z = if z ∈ t then f z else 0 := by
    have hz0 : z ≠ 0 := by rintro rfl; contradiction
    have e := identify _ w hh z (mem_union_left t hz) hz0
    simpa only [w,ite_eq_left hz,sub_eq_zero] using e
  rw [sum_congr rfl (fun z hz => congrArg norm (eq z hz))]
  simp only [apply_ite (fun x : ℂ => ‖x‖),norm_zero,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.mp hz).2)
    (fun _ _ _ => norm_nonneg _)

end Fruit.Decimation
end
end

/- TraceDescent -/
section
open Finset Filter TgfqtShortProof Dwork
open scoped Classical
noncomputable section
namespace Fruit.Decimation

lemma simple_expansion {T : ℕ → ℝ} {M : ℝ} (h : expansion T M) :
    ∃ (s : Finset ℂ) (c : ℂ → ℂ), 0 ∉ s ∧ (∑ z ∈ s, ‖c z‖) ≤ M ∧
    ∀ n, 1 ≤ n → (T n : ℂ) = ∑ z ∈ s, c z * z ^ n := by
  obtain ⟨ι,u,α,w,hw,he⟩ := h
  refine ⟨roots u α,coeff u α w,by simp [roots],(merge_mass u α w).trans hw,?_⟩
  intro n hn
  exact (he n hn).trans (merge_sum u α w hn).symm

theorem descend {T : ℕ → ℝ} {M B : ℝ} (h : expansion T M)
    (hall : ∀ᶠ j : ℕ in atTop, expansion (fun i => T (j*i)) B) : expansion T B := by
  obtain ⟨s,c,h₀,_,he⟩ := simple_expansion h
  obtain ⟨m,hm,hperiod⟩ := period s
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  let j := m*N+1
  have hj : 0 < j := Nat.succ_pos _
  have hNj : N ≤ j := (Nat.le_mul_of_pos_left N hm).trans (Nat.le_succ _)
  obtain ⟨t,f,_,hf,hf'⟩ := simple_expansion (hN j hNj)
  let p (z : ℂ) := z^j
  have hi : Set.InjOn p s := fun x hx y hy => hperiod x hx y hy N
  let u := s.image p
  have hu : 0 ∉ u := by
    intro hz
    obtain ⟨x,hx,hpx⟩ := mem_image.mp hz
    exact h₀ ((eq_zero_of_pow_eq_zero (show x^j=0 from hpx)) ▸ hx)
  let g (a : ℂ) := ∑ x ∈ s, if p x = a then c x else 0
  have hg (z : ℂ) (hz : z ∈ s) : g (p z) = c z := by
    unfold g
    rw [sum_eq_single_of_mem z hz]
    · simp
    intro x hx hne
    exact ite_eq_right (fun h' => hne (hi hx hz h'))
  have hcmp (n : ℕ) (hn : 1 ≤ n) :
      ∑ a ∈ u, g a*a^n = ∑ z ∈ t, f z*z^n := by
    rw [← hf' n hn,he _ (Nat.mul_pos hj hn),sum_image hi]
    exact sum_congr rfl fun z hz => by rw [hg z hz,pow_mul]
  refine ⟨ℂ,s,id,c,?_,he⟩
  have hh := (compare g f hu hcmp).trans hf
  rw [show u = s.image p from rfl, sum_image hi] at hh
  exact le_trans (le_of_eq (sum_congr rfl fun x hx => congrArg norm (hg x hx).symm)) hh

lemma gap {S : ℝ} (hS : 4 < S) {s L m : ℕ} (hm : 4*(s+3)*L < m) :
    ((m:ℝ)+1)*(S^(s+2))^m * ((S^(s+3))^L)^2 < (S^(s+3))^m := by
  have hs : 1 < S := by linarith
  have h2 : (m:ℝ)+1 ≤ 2^m := by
    have h : m+1 ≤ 2^m := Nat.lt_two_pow_self
    exact_mod_cast h
  have h4 : ((m:ℝ)+1)^2 < S^m := by
    refine (pow_le_pow_left₀ (by positivity) h2 2).trans_lt ?_
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_lt_pow_left₀ (by norm_num; linarith) (by norm_num) (by omega)
  have hmain : ((m:ℝ)+1)*((S^(s+3))^L)^2 < S^m := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
    refine (mul_lt_mul_of_pos_right h4
      (by positivity : 0 < S^((s+3)*(L*(2*2))))).trans_le ?_
    rw [← pow_add,← pow_mul]
    apply pow_le_pow_right₀ hs.le
    nlinarith
  rw [mul_right_comm]
  refine (mul_lt_mul_of_pos_right hmain (by positivity : 0 < (S^(s+2))^m)).trans_eq ?_
  rw [← mul_pow,← pow_succ']

variable {p : ℕ} [Fact p.Prime]

def budget (s L : ℕ) := (2:ℝ)*((4*(s+3)*L:ℕ)+1:ℝ)

lemma bound_zeta {T : ℕ → ℤ} (ht : IntegralTrace T)
    {S : ℝ} (hS : 4 < S) {s L : ℕ} (ha : ∀ i, 1 ≤ i → |(T i:ℝ)| ≤ (S^(s+2))^i)
    (hp : capped (fun i => (T i : ℂ_[p])) (S^(s+3)) ((S^(s+3))^L)) :
    expansion (fun i => (T i:ℝ)) (budget s L) := by
  obtain ⟨a,he⟩ := ht
  have h0 : (a 0:ℚ) = 1 := by
    have h := he.1
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_mk] at h
  have hf : ∀ n, |(a n:ℝ)| ≤ (S^(s+2))^n := by
    intro n
    simpa only [PowerSeries.coeff_mk,Rat.cast_intCast] using arch_zeta he ha n
  have hz : IsZeta (fun i => (T i : ℂ_[p])) (PowerSeries.mk (fun k => (a k : ℂ_[p]))) := by
    have h := he.map (algebraMap ℚ ℂ_[p])
    have hx : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.mk (fun n => (a n : ℚ))) =
        PowerSeries.mk (fun n => (a n : ℂ_[p])) := by
      ext n
      rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,map_intCast]
    simpa only [hx,map_intCast] using h
  have hs : 0 < S := by linarith
  have hd (m : ℕ) (hm : 4*(s+3)*L+1 ≤ m) :
      (hankelMatrix (fun i => (a i : ℚ)) m).det = 0 := by
    apply hankel_zero (p:=p) (by positivity) hf (by positivity) (gap hS hm)
    simpa only [PowerSeries.coeff_mk] using hp.hankel (by positivity) hz m
  obtain ⟨P,Q,hQ,hP,hq,h⟩ := rational_degree h0 hd
  apply (expansion_of_integer_zeta he hQ h).mono
  unfold budget
  exact_mod_cast (show P.natDegree+Q.natDegree ≤ 2*(4*(s+3)*L+1) by omega)

structure Input (p : ℕ) [Fact p.Prime] (S : ℝ) (s L : ℕ) (T : ℕ → ℤ) : Prop where
  qualitative : ∃ M, expansion (fun n => (T n:ℝ)) M
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ n → |(T n:ℝ)| ≤ C*(S^(s+1))^n
  integral : ∀ j : ℕ, 1 ≤ j → IntegralTrace (fun n => T (j*n))
  estimate : ∀ᶠ j : ℕ in atTop, capped (fun i => (T (j*i) : ℂ_[p]))
    ((S^j)^(s+3)) (((S^j)^(s+3))^L)

theorem bound {S : ℝ} {s L : ℕ} {T : ℕ → ℤ} (hS : 4 < S) (h : Input p S s L T) :
    |(T 1:ℝ)| ≤ budget s L * S^(s+1) := by
  obtain ⟨M,hM⟩ := h.qualitative
  obtain ⟨C,hC,hc⟩ := h.growth
  have h₁ : 1 < S := by linarith
  have h₂ : 0 < S := by linarith
  have hE : ∀ᶠ j : ℕ in atTop, expansion (fun i => (T (j*i):ℝ)) (budget s L) := by
    filter_upwards [eventually_ge_atTop 1,(tendsto_pow_atTop_atTop_of_one_lt h₁).eventually
      (eventually_ge_atTop C),h.estimate] with j hj hCj hp
    have hm : 4 < S^j := hS.trans_le (le_self_pow₀ h₁.le (by omega))
    refine bound_zeta (h.integral j hj) hm ?_ hp
    intro i hi
    refine (hc (j*i) (by exact Nat.mul_pos hj hi)).trans ?_
    have hCi : C ≤ (S^j)^i := hCj.trans (le_self_pow₀ (one_le_pow₀ h₁.le) (by omega))
    refine (mul_le_mul_of_nonneg_right hCi (by positivity)).trans ?_
    apply le_of_eq
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_mul]
    congr 1
    ring
  exact (descend hM hE).apply_poles hC (by positivity) hc

end Fruit.Decimation
end
end

/- Qualitative -/
section
open Finset Filter TgfqtShortProof Dwork
open scoped Classical
noncomputable section
namespace Fruit.Decimation

variable {p : ℕ} [Fact p.Prime] {S : ℝ} {s : ℕ} {T : ℕ → ℤ}

def Growth (S : ℝ) (s : ℕ) (T : ℕ → ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ n → |(T n:ℝ)| ≤ C*(S^(s+1))^n

def Disc (p : ℕ) [Fact p.Prime] (S : ℝ) (s L : ℕ) (T : ℕ → ℤ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → capped (fun i => (T (j*i) : ℂ_[p]))
    ((S^j)^(s+3)) (((S^j)^(s+3))^L)

lemma arch_envelope (hS : 4 < S) (hg : Growth S s T) {a : ℕ → ℤ}
    (hz : IsZeta (fun n => (T n:ℚ)) (PowerSeries.mk (fun n => (a n:ℚ)))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, |(a k:ℝ)| ≤ M * (S^(s+2))^k := by
  obtain ⟨C,hC,hc⟩ := hg
  obtain ⟨N,hN⟩ := exists_nat_gt C
  have hs : 1 < S := by linarith
  let M := ∑ i ∈ range N, |(a i:ℝ)|
  have hM : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M,hM,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < N
    · refine (single_le_sum (f:=fun i => |(a i:ℝ)|) (fun i _ => abs_nonneg _)
        (mem_range.mpr hk)).trans ?_
      exact le_mul_of_one_le_right hM (one_le_pow₀ (one_le_pow₀ hs.le))
    have hkC : C < k := hN.trans_le (by exact_mod_cast le_of_not_gt hk)
    have hk₀ := hC.trans_lt hkC
    have he := congrArg (PowerSeries.coeff k) hz.2
    rw [euler_derivative,logs_mul_coeff] at he
    have he' := congrArg (fun t : ℚ => (t:ℝ)) he
    simp only [PowerSeries.coeff_mk] at he'
    push_cast at he'
    apply le_of_mul_le_mul_left _ hk₀
    rw [← abs_of_pos hk₀,← abs_mul,he',abs_of_pos hk₀]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hgeom : ∑ j ∈ Icc 1 k, (1/2:ℝ)^j ≤ 1 := by
      rw [show Icc 1 k = Ico 1 (k+1) by ext; simp]
      refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
      norm_num
    calc
      _ ≤ ∑ j ∈ Icc 1 k, C*(M*(S^(s+2))^k)*(1/2:ℝ)^j := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
        rw [abs_mul]
        apply (mul_le_mul (hc j hj₁) (ih (k-j) (by omega))
          (abs_nonneg _) ((abs_nonneg _).trans (hc _ hj₁))).trans
        have hstep : S^(s+1) ≤ S^(s+2) * (1/2:ℝ) := by
          rw [pow_succ S (s+1),mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (by linarith)
        have hstep' := pow_le_pow_left₀ (by positivity) hstep j
        rw [mul_pow] at hstep'
        apply (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hstep' hC) (by positivity : 0 ≤ M*(S^(s+2))^(k-j))).trans_eq
        conv_rhs => rw [← Nat.add_sub_of_le hj₂, pow_add]
        ring
      _ = C*(M*(S^(s+2))^k) * ∑ j ∈ Icc 1 k, (1/2:ℝ)^j := by rw [mul_sum]
      _ ≤ _ := (mul_le_of_le_one_right (by positivity) hgeom).trans
        (mul_le_mul_of_nonneg_right hkC.le (by positivity))

lemma arch_det {a : ℕ → ℤ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : ∀ i, |(a i : ℝ)| ≤ M*C^i) (m : ℕ) :
    |((hankelMatrix a m).det : ℝ)| ≤ (((m:ℝ)+1)*C^m*M)^(m+1) := by
  rw [← cast_hankel,← Real.norm_eq_abs,Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin (m+1)), M^(m+1) * C^(m*(m+1)) := by
      refine Finset.sum_le_sum (fun σ _ => ?_)
      rw [norm_mul,norm_sign_cast,one_mul,norm_prod,← perm_add_total m σ,
        ← Finset.prod_pow_eq_pow_sum]
      have hm : M^(m+1) = ∏ _ : Fin (m+1), M := by simp
      rw [hm,← prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ha _
    _ = (Nat.factorial (m+1) : ℝ) * (M^(m+1) * C^(m*(m+1))) := by
      rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow,mul_pow,← pow_mul,mul_comm (M^_),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.factorial_le_pow (m+1)) (by positivity)) (by positivity)

lemma exists_rational (hS : 4 < S) (hg : Growth S s T) (ht : IntegralTrace T)
    {B : ℝ} (hp : capped (fun i => (T i : ℂ_[p])) (S^(s+3)) B) :
    ∃ (F : PS ℚ) (P Q : Polynomial ℚ), IsZeta (fun n => (T n:ℚ)) F ∧
      Q.coeff 0 = 1 ∧ (Q : PS ℚ)*F = (P : PS ℚ) := by
  obtain ⟨a,he⟩ := ht
  obtain ⟨M,hM,ha⟩ := arch_envelope hS hg he
  have h0 : (a 0:ℚ) = 1 := by
    have h := he.1
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_mk] at h
  have hz : IsZeta (fun i => (T i : ℂ_[p])) (PowerSeries.mk (fun k => (a k : ℂ_[p]))) := by
    have h := he.map (algebraMap ℚ ℂ_[p])
    have hx : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.mk (fun n => (a n : ℚ))) =
        PowerSeries.mk (fun n => (a n : ℂ_[p])) := by
      ext n
      rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,map_intCast]
    simpa only [hx,map_intCast] using h
  have hs : 1 < S := by linarith
  have hR := one_lt_pow₀ hs (show s+3 ≠ 0 by omega)
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (M*B^2) hR
  have hd (m : ℕ) (hm : 4*(s+3)*L+1 ≤ m) :
      (hankelMatrix (fun i => (a i : ℚ)) m).det = 0 := by
    have h := hp.hankel (zero_lt_one.trans hR) hz m
    simp only [PowerSeries.coeff_mk,cast_hankel] at h
    rw [cast_hankel]
    suffices hz : (hankelMatrix a m).det = 0 by simp [hz]
    by_contra hz
    have h1 := product_lower (p:=p) hz
    have h2 := mul_le_mul (arch_det (by positivity) hM ha m) h (by positivity) (by positivity)
    rw [← mul_assoc,← mul_pow] at h2
    have h3 := (le_mul_of_one_le_left (by positivity) h1).trans h2
    rw [pow_mul] at h3
    refine (not_lt.mpr h3) (pow_lt_pow_left₀ ?_ (by positivity) (by omega))
    rw [mul_assoc _ M]
    exact (mul_le_mul_of_nonneg_left (hL.le.trans
      (le_self_pow₀ (one_le_pow₀ hR.le) (by decide : 2 ≠ 0))) (by positivity)).trans_lt (gap hS hm)
  obtain ⟨P,Q,hQ,_,_,h⟩ := rational_degree h0 hd
  exact ⟨_,P,Q,he,hQ,h⟩

lemma exists_expansion (hS : 4 < S) (hg : Growth S s T) (ht : IntegralTrace T)
    {B : ℝ} (hp : capped (fun i => (T i : ℂ_[p])) (S^(s+3)) B) :
    ∃ M, expansion (fun n => (T n:ℝ)) M := by
  obtain ⟨_,P,Q,he,hQ,h⟩ := exists_rational hS hg ht hp
  exact ⟨_, expansion_of_integer_zeta he hQ h⟩

theorem reduce {L : ℕ} (hS : 4 < S) (hg : Growth S s T)
    (ht : ∀ j : ℕ, 1 ≤ j → IntegralTrace (fun n => T (j*n)))
    (hp : Disc p S s L T) :
    |(T 1:ℝ)| ≤ budget s L * S^(s+1) := by
  have ht₁ : IntegralTrace T := by simpa only [one_mul] using ht 1 le_rfl
  have hp₁ : capped (fun i => (T i : ℂ_[p])) (S^(s+3)) ((S^(s+3))^L) := by
    simpa only [one_mul,pow_one] using hp 1 le_rfl
  exact bound (p:=p) hS ⟨exists_expansion hS hg ht₁ hp₁,hg,ht,
    (eventually_ge_atTop 1).mono fun j hj => hp j hj⟩

end Fruit.Decimation
end
end

/- FiberGrowth -/
section
open Finset Polynomial TgfqtShortProof Dwork
open scoped Classical
noncomputable section
namespace Fruit.Fiber

variable {K : Type} [Field K] [Fintype K] {r m d p b : ℕ} [Fact p.Prime]
variable {g a : K[X]} {allow : ℕ → Prop}

/-- The same constant works for every positive extension degree. -/
theorem growth (good : GoodValues allow) (ho : Odd (Fintype.card K)) (hc : allow (ringChar K))
    (e : K ≃+* FExt p b 1) (hb : 1 ≤ b)
    (hm : 2 ≤ m) (hmr : m ≤ r) (hd : d < m)
    (hg : g ∈ monics K m) (hs : Squarefree g) (ha : IsCoprime a g) :
    Decimation.Growth (Real.sqrt (q K)) (r-m) (Orbit.sequence e r d g a) := by
  obtain ⟨B,hB,h⟩ := signedClass_bound good hm hmr hd
  refine ⟨B,hB,?_⟩
  intro j hj
  let L := FExt p b j
  let f : K →+* L := (fqSubfieldIncl p b j).comp e.toRingHom
  have hk : Fintype.card K = p^b := by
    simpa only [mul_one] using (Fintype.card_congr e.toEquiv).trans
      (card_fqSubfield p b 1 hb le_rfl)
  have hcard : Fintype.card L = Fintype.card K ^ j := by
    rw [hk,← pow_mul]
    exact card_fqSubfield p b j hb hj
  have hoL : Odd (Fintype.card L) := by rw [hcard]; exact ho.pow
  have hcL : allow (ringChar L) := by
    let _ : CharP L (ringChar K) := charP_of_injective_ringHom f.injective (ringChar K)
    rwa [ringChar.eq L (ringChar K)]
  have hq : Real.sqrt (q L) = Real.sqrt (q K) ^ j := by
    have hp : q L = q K ^ j := by unfold q; rw [hcard,Nat.cast_pow]
    rw [hp,show q K ^ j = (Real.sqrt (q K) ^ j)^2 by
      rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by unfold q; positivity)]]
    exact Real.sqrt_sq (by positivity)
  obtain ⟨hmon,hdeg⟩ := mem_monics.mp hg
  have hgL : g.map f ∈ monics L m :=
    mem_monics.mpr ⟨hmon.map f,by rw [natDegree_map,hdeg]⟩
  have hsL : Squarefree (g.map f) :=
    PerfectField.separable_iff_squarefree.mp (PerfectField.separable_iff_squarefree.mpr hs).map
  have hw := h L hoL hcL _ hgL hsL (a.map f) (ha.map (mapRingHom f))
  rw [hq,← pow_mul,Nat.mul_comm j,pow_mul] at hw
  rw [Orbit.value]
  exact hw

end Fruit.Fiber
end
end

/- FinitePowers -/
section
open Finset Filter Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Spectrum

variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {n : ℕ}

lemma raw_powers {F : PS ℚ} {P Q : Polynomial ℚ}
    (h : IsZeta (fun n => (T n:ℚ)) F) (hQ : Q.coeff 0 = 1)
    (hF : (Q : PS ℚ)*F = (P : PS ℚ)) :
    ∃ (r s : ℕ) (α : Fin r → ℂ_[p]) (β : Fin s → ℂ_[p]),
      ∀ k, 1 ≤ k → (T k:ℂ_[p]) = (∑ i, α i ^ k) - ∑ i, β i ^ k := by
  let f := algebraMap ℚ ℂ
  have hc := h.map f
  have he (A : Polynomial ℚ) : PowerSeries.map f (A : PS ℚ) = (A.map f : PS ℂ) := by
    ext n
    rw [PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_coe,Polynomial.coeff_map]
  have hm := congrArg (PowerSeries.map f) hF
  rw [map_mul,he,he] at hm
  have hq : (Q.map f).coeff 0 = 1 := by rw [Polynomial.coeff_map,hQ,map_one]
  have hp : (P.map f).coeff 0 = 1 := by
    have hv := congrArg PowerSeries.constantCoeff hm
    rw [map_mul,hc.1,mul_one,← PowerSeries.coeff_zero_eq_constantCoeff,Polynomial.coeff_coe,
      Polynomial.coeff_coe,hq] at hv
    exact hv.symm
  obtain ⟨r,α,_,ha⟩ := polynomial_zeta hq
  obtain ⟨s,β,_,hb⟩ := polynomial_zeta hp
  have hx := ha.mul hc
  rw [hm] at hx
  obtain ⟨e⟩ := PhasePath.cp_equiv p
  refine ⟨r,s,e.symm ∘ α,e.symm ∘ β,?_⟩
  intro k hk
  have hu := hx.same hb hk
  simp only [powers,sum_neg_distrib,map_intCast] at hu
  apply e.injective
  simp only [map_intCast,map_sub,map_sum,map_pow,Function.comp_apply,RingEquiv.apply_symm_apply]
  linear_combination hu

def count {I : Type} [Fintype I] (f : I → ℂ_[p]) (x : ℂ_[p]) := (univ.filter fun i => f i=x).card

def sums (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) (n : ℕ) :=
  ∑ z ∈ s, (a z : ℂ_[p]) * z^n

lemma collect {I : Type} [Fintype I] (f : I → ℂ_[p]) (s : Finset ℂ_[p])
    (hs : ∀ i, f i ≠ 0 → f i ∈ s) (hn : 1 ≤ n) :
    sums s (count f) n = ∑ i, f i ^ n := by
  calc
    _ = ∑ z ∈ s, ∑ i : I, if f i = z then z^n else 0 := by
      apply sum_congr rfl
      intro z _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases hi : f i = 0
      · have hz : ∀ z : ℂ_[p], (if f i=z then z^n else 0) = 0 := by
          intro z
          split
          · subst z
            rw [hi,zero_pow (by omega : n ≠ 0)]
          · rfl
        rw [sum_eq_zero (fun z _ => hz z),hi,zero_pow (by omega : n ≠ 0)]
      rw [sum_eq_single_of_mem (f i) (hs i hi)]
      · simp
      exact fun z _ hz => ite_eq_right (Ne.symm hz)

def PowerData (T : ℕ → ℤ) (s : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ) :=
  0 ∉ s ∧ (∀ z, a z = 0 ∨ b z = 0) ∧
    ∀ n, 1 ≤ n → (T n:ℂ_[p]) = sums s a n - sums s b n

theorem finite_data {S B : ℝ} {u : ℕ} (hS : 4 < S)
    (hg : Decimation.Growth S u T) (ht : IntegralTrace T)
    (hp : capped (fun i => (T i:ℂ_[p])) (S^(u+3)) B) :
    ∃ (s : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ), PowerData T s a b := by
  obtain ⟨_,_,_,hz,hQ,hF⟩ := Decimation.exists_rational hS hg ht hp
  obtain ⟨r,k,α,β,he⟩ := raw_powers (p:=p) hz hQ hF
  let s := (univ.image α ∪ univ.image β).erase 0
  let a := count α
  let b := count β
  refine ⟨s,fun z => a z-b z,fun z => b z-a z,notMem_erase _ _,?_,?_⟩
  · intro z
    dsimp only
    omega
  intro n hn
  have hx := collect α s (fun i hi => mem_erase.mpr ⟨hi,
    mem_union_left _ (mem_image_of_mem α (mem_univ i))⟩) hn
  have hy := collect β s (fun i hi => mem_erase.mpr ⟨hi,
    mem_union_right _ (mem_image_of_mem β (mem_univ i))⟩) hn
  rw [he n hn,← hx,← hy]
  unfold sums
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  change (a z:ℂ_[p])*z^n - (b z:ℂ_[p])*z^n = _
  dsimp only
  rcases le_total (a z) (b z) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring

def factor (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) :=
  ∏ z ∈ s, oneSubInvX z⁻¹ ^ a z

def area (R : ℝ) (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) : ℝ :=
  ∏ z ∈ s, max 1 (‖z‖ * R) ^ a z

lemma linear_log (z : ℂ_[p]) : IsZeta (fun k => -z^k) (oneSubInvX z⁻¹) := by
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff,coeff_oneSubInvX_zero],?_⟩
  rw [mul_comm (logs _)]
  ext k
  rw [euler_derivative]
  rcases k with _|_|k
  · rw [coeff_oneSubInvX_mul_zero,logs_coeff,ite_eq_left rfl,Nat.cast_zero,zero_mul]
  · rw [coeff_oneSubInvX_mul_succ,logs_coeff,logs_coeff,coeff_oneSubInvX_one]
    simp
  · rw [coeff_oneSubInvX_mul_succ,logs_coeff,logs_coeff,inv_inv,
      coeff_oneSubInvX_of_two_le _ (by omega),mul_zero]
    simp only [Nat.succ_ne_zero,ite_false,pow_succ]
    ring

lemma power_log (z : ℂ_[p]) (n : ℕ) :
    IsZeta (fun k => -((n:ℂ_[p])*z^k)) (oneSubInvX z⁻¹ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine IsZeta.of_coeff (by simp) ?_
    intro k
    by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one,hk]
  | succ n ih =>
    rw [pow_succ]
    simpa only [Nat.cast_succ,add_mul,one_mul,neg_add] using ih.mul (linear_log z)

lemma factor_log (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) :
    IsZeta (fun k => -sums s a k) (factor s a) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [factor,prod_empty,sums,sum_empty,pow_zero,Nat.cast_zero,zero_mul] using
      power_log (0:ℂ_[p]) 0
  | @insert z s hz ih =>
    simpa only [factor,prod_insert hz,sums,sum_insert hz,neg_add] using (power_log z (a z)).mul ih

lemma linear_cap (z : ℂ_[p]) {R : ℝ} (_hr : 0 < R) :
    capSeries (oneSubInvX z⁻¹) R (max 1 (‖z‖*R)) := by
  intro n
  dsimp only
  rcases n with _|_|k
  · simp
  · rw [coeff_oneSubInvX_one,inv_inv,norm_neg,pow_one]
    exact le_max_right _ _
  · rw [coeff_oneSubInvX_of_two_le _ (by omega),norm_zero,zero_mul]
    exact le_max_of_le_left zero_le_one

lemma power_cap (z : ℂ_[p]) {R : ℝ} (hr : 0 < R) (n : ℕ) :
    capSeries (oneSubInvX z⁻¹ ^ n) R (max 1 (‖z‖*R) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    intro k
    by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one,hk]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul hr (linear_cap z hr)

theorem factor_cap (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) {R : ℝ} (hr : 0 < R) :
    capSeries (factor s a) R (area R s a) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [factor,prod_empty,area,pow_zero] using power_cap (0:ℂ_[p]) hr 0
  | @insert z s hz ih =>
    simpa only [factor,prod_insert hz,area] using (power_cap z hr (a z)).mul hr ih

theorem cap_of_data {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {R B : ℝ}
    (hr : 0 < R) (h : PowerData T s a b) (ha : area R s a ≤ B) (hb : area R s b ≤ B) :
    capped (fun i => (T i:ℂ_[p])) R B := by
  refine ⟨fun _ k => -sums s b k,fun _ k => -sums s a k,?_,fun _ =>
    ⟨_,_,factor_log s b,factor_log s a,fun i => (factor_cap s b hr i).trans hb,
      fun i => (factor_cap s a hr i).trans ha⟩⟩
  intro k hk
  simp only [neg_sub_neg,h.2.2 k hk]
  exact tendsto_const_nhds

end Fruit.Spectrum
end
end

/- OrderData -/
section
open Finset Filter Dwork TgfqtShortProof
open scoped Classical
noncomputable section
namespace Fruit.Spectrum

variable {p : ℕ} [Fact p.Prime] {z x : ℂ_[p]} {m n : ℕ} {F G : PS ℂ_[p]}

def AtOrder (F : PS ℂ_[p]) (z : ℂ_[p]) (m : ℕ) : Prop :=
  ∃ h : ℕ → ℂ_[p], IsPadicEntire p h ∧ evalEntire h z ≠ 0 ∧
    F = oneSubInvX z ^ m * PowerSeries.mk h

lemma reassemble (F : PS ℂ_[p]) : PowerSeries.mk (fun n => PowerSeries.coeff n F) = F := by
  ext n
  rw [PowerSeries.coeff_mk]

theorem AtOrder.unique (hz : z ≠ 0) (h : AtOrder F z m) (h' : AtOrder F z n) : m = n := by
  obtain ⟨f,hf,ha,hb⟩ := h
  obtain ⟨g,hg,hc,hd⟩ := h'
  exact vanishingOrder_unique hf hg hz ha hc ((reassemble F).trans hb) ((reassemble F).trans hd)

theorem AtOrder.mul (hf : AtOrder F z m) (hg : AtOrder G z n) : AtOrder (F*G) z (m+n) := by
  obtain ⟨f,hu,hu',rfl⟩ := hf
  obtain ⟨g,hv,hv',rfl⟩ := hg
  refine ⟨_,hu.mul hv,?_,?_⟩
  · rw [evalEntire_mul hu hv]
    exact mul_ne_zero hu' hv'
  · rw [reassemble,pow_add,mul_mul_mul_comm]

lemma AtOrder.zero (hf : IsPadicEntire p (fun i => PowerSeries.coeff i F))
    (hz : evalEntire (fun i => PowerSeries.coeff i F) z ≠ 0) : AtOrder F z 0 :=
  ⟨_,hf,hz,by rw [reassemble,pow_zero,one_mul]⟩

lemma one_entire : IsPadicEntire p (fun n => PowerSeries.coeff n (1 : PS ℂ_[p])) := by
  simpa only [pow_zero] using isPadicEntire_coeff_oneSubInvX_pow (0:ℂ_[p]) 0

lemma one_ne (z : ℂ_[p]) :
    evalEntire (fun n => PowerSeries.coeff n (1 : PS ℂ_[p])) z ≠ 0 := by
  rw [evalEntire_def,tsum_eq_single 0]
  · simp
  intro n hn
  simp [PowerSeries.coeff_one,hn]

lemma AtOrder.one (z : ℂ_[p]) : AtOrder 1 z 0 := AtOrder.zero one_entire (one_ne z)

lemma AtOrder.pow (h : AtOrder F z m) (k : ℕ) : AtOrder (F^k) z (m*k) := by
  induction k with
  | zero => rw [pow_zero,Nat.mul_zero]; exact AtOrder.one z
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

lemma self_order (z : ℂ_[p]) (m : ℕ) : AtOrder (oneSubInvX z ^ m) z m :=
  ⟨_,one_entire,one_ne z,by rw [reassemble,mul_one]⟩

lemma other_order (hz : z ≠ 0) (hx : x ≠ z) : AtOrder (oneSubInvX x⁻¹) z⁻¹ 0 := by
  apply AtOrder.zero (isPadicEntire_coeff_oneSubInvX _)
  have hs : ∀ n : ℕ, n ∉ ({0,1} : Finset ℕ) →
      PowerSeries.coeff n (oneSubInvX x⁻¹) * (z⁻¹)^n = 0 := by
    intro n hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    rw [coeff_oneSubInvX_of_two_le _ (by omega),zero_mul]
  rw [evalEntire_def,tsum_eq_sum hs]
  simp only [sum_insert (by simp : (0:ℕ) ∉ ({1}:Finset ℕ)),sum_singleton,
    coeff_oneSubInvX_zero,coeff_oneSubInvX_one,inv_inv,pow_one,pow_zero,mul_one,neg_mul,
    ← sub_eq_add_neg]
  exact sub_ne_zero.mpr fun he => hx (by
    have h := congrArg (fun t => t*z) he
    simpa only [one_mul,mul_assoc,inv_mul_cancel₀ hz,mul_one] using h.symm)

lemma other_factors {s : Finset ℂ_[p]} (a : ℂ_[p] → ℕ) (hz : z ≠ 0) (hs : z ∉ s) :
    AtOrder (factor s a) z⁻¹ 0 := by
  induction s using Finset.induction_on with
  | empty => simpa only [factor,prod_empty] using AtOrder.one z⁻¹
  | @insert x s hx ih =>
    rw [mem_insert,not_or] at hs
    simpa only [factor,prod_insert hx,Nat.zero_mul,Nat.zero_add] using
      ((other_order hz (Ne.symm hs.1)).pow (a x)).mul (ih hs.2)

theorem factor_order {s : Finset ℂ_[p]} (a : ℂ_[p] → ℕ) (hz : z ≠ 0) (hs : z ∈ s) :
    AtOrder (factor s a) z⁻¹ (a z) := by
  have h := (self_order z⁻¹ (a z)).mul (other_factors a hz (notMem_erase z s))
  rw [factor,← mul_prod_erase _ _ hs]
  exact h

variable {U V : ℕ → ℂ_[p]} {T : ℕ → ℤ} {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ}

lemma zeta_eq (hf : IsZeta U F) (hg : IsZeta V G) (h : ∀ i, 1 ≤ i → U i = V i) :
    F = G := by
  have he : logs U = logs V := by
    ext i
    rw [logs_coeff,logs_coeff]
    split
    · rfl
    · exact h i (by omega)
  apply fredholm_eq_of_X_mul_derivative_eq hf.1 hg.1 hf.2
  rw [he,hg.2]

theorem match_orders (hf : IsZeta (fun k => -U k) F) (hg : IsZeta (fun k => -V k) G)
    (ht : ∀ i, 1 ≤ i → (T i:ℂ_[p]) = U i - V i) (hd : PowerData T s a b)
    (hs : z ∈ s) (hm : AtOrder F z⁻¹ m) (hn : AtOrder G z⁻¹ n) :
    a z = m-n ∧ b z = n-m := by
  have hz : z ≠ 0 := by rintro rfl; exact hd.1 hs
  have he : F * factor s b = G * factor s a := by
    apply zeta_eq (hf.mul (factor_log _ _)) (hg.mul (factor_log _ _))
    intro i hi
    have h := (ht i hi).symm.trans (hd.2.2 i hi)
    linear_combination -h
  have h₁ := hm.mul (factor_order b hz hs)
  rw [he] at h₁
  have h₂ := h₁.unique (inv_ne_zero hz) (hn.mul (factor_order a hz hs))
  rcases hd.2.1 z with h|h <;> omega

def Limit (R B : ℝ) (F G : PS ℂ_[p]) : Prop :=
  ∀ s : Finset ℂ_[p], 0 ∉ s → ∀ m n : ℂ_[p] → ℕ,
    (∀ z ∈ s, AtOrder F z⁻¹ (m z)) → (∀ z ∈ s, AtOrder G z⁻¹ (n z)) →
    area R s (fun z => m z-n z) ≤ B ∧ area R s (fun z => n z-m z) ≤ B

lemma orders (F : PS ℂ_[p]) (h : IsPadicEntire p (fun n => PowerSeries.coeff n F))
    (h₀ : PowerSeries.constantCoeff F = 1) {s : Finset ℂ_[p]} (hs : 0 ∉ s) :
    ∃ m : ℂ_[p] → ℕ, ∀ z ∈ s, AtOrder F z⁻¹ (m z) := by
  have he (z : ℂ_[p]) (hz : z ∈ s) : ∃ k, AtOrder F z⁻¹ k := by
    obtain ⟨k,f,hf,_,he,hd⟩ := exists_vanishingOrder h
      (by rw [PowerSeries.coeff_zero_eq_constantCoeff,h₀])
      (inv_ne_zero (show z ≠ 0 by rintro rfl; exact hs hz))
    exact ⟨k,_,hf,he,(reassemble F).symm.trans hd⟩
  exact ⟨fun z => if hz : z ∈ s then (he z hz).choose else 0,fun z hz => by
    dsimp only
    rw [dite_eq_left hz]; exact (he z hz).choose_spec⟩

theorem spectral_cap {S R B : ℝ} {u : ℕ} (hS : 4 < S) (hr : 0 < R)
    (hgr : Decimation.Growth S u T) (hi : IntegralTrace T)
    (hF : IsPadicEntire p (fun n => PowerSeries.coeff n F))
    (hG : IsPadicEntire p (fun n => PowerSeries.coeff n G))
    (hf : IsZeta (fun k => -U k) F) (hg : IsZeta (fun k => -V k) G)
    (ht : ∀ i, 1 ≤ i → (T i:ℂ_[p]) = U i - V i)
    (h : Limit R B F G) : capped (fun i => (T i:ℂ_[p])) R B := by
  let r := S^(u+3)
  have hr' : 0 < r := pow_pos (by linarith) _
  obtain ⟨X,_,hx⟩ := hF r hr'
  obtain ⟨Y,_,hy⟩ := hG r hr'
  have hp : capped (fun i => (T i:ℂ_[p])) r (max X Y) := by
    refine ⟨fun _ k => -V k,fun _ k => -U k,?_,fun _ =>
      ⟨G,F,hg,hf,fun n => (hy n).trans (le_max_right _ _),
        fun n => (hx n).trans (le_max_left _ _)⟩⟩
    intro k hk
    simp only [ht k hk,neg_sub_neg]
    exact tendsto_const_nhds
  obtain ⟨s,a,b,hd⟩ := finite_data hS hgr hi hp
  obtain ⟨m,hm⟩ := orders F hF hf.1 hd.1
  obtain ⟨n,hn⟩ := orders G hG hg.1 hd.1
  obtain ⟨h₁,h₂⟩ := h s hd.1 m n hm hn
  have he (z) (hz : z ∈ s) := match_orders hf hg ht hd hz (hm z hz) (hn z hz)
  apply cap_of_data hr hd
  · exact le_trans (le_of_eq (prod_congr rfl fun z hz => by rw [(he z hz).1])) h₁
  · exact le_trans (le_of_eq (prod_congr rfl fun z hz => by rw [(he z hz).2])) h₂

end Fruit.Spectrum
end
end

/- Sample -/
section
open Finset Filter Dwork TgfqtShortProof
open scoped Classical Topology
noncomputable section
namespace Fruit.Sample

variable {p : ℕ} [Fact p.Prime] {R B : ℝ}
variable {F : PS ℂ_[p]} {T : ℕ → ℂ_[p]} {j L : ℕ}

lemma scale (h : IsZeta T F) (z : ℂ_[p]) :
    IsZeta (fun k => z^k * T k) (PowerSeries.rescale z F) := by
  apply IsZeta.of_coeff
  · rw [PowerSeries.coeff_rescale,PowerSeries.coeff_zero_eq_constantCoeff,h.1,pow_zero,one_mul]
  intro k
  have he := congrArg (PowerSeries.coeff k) h.2
  rw [euler_derivative,logs_mul_coeff] at he
  rw [PowerSeries.coeff_rescale,mul_left_comm,he,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [PowerSeries.coeff_rescale,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (mem_Icc.mp hi).2]

lemma scaled_sum {I : Type} (z : I → ℂ_[p]) (hz : ∀ i, ‖z i‖ = 1)
    (hR : 1 ≤ R) (h : IsZeta T F) (hc : capSeries F R B) (s : Finset I) :
    ∃ G, IsZeta (fun k => (∑ i ∈ s, (z i)^k) * T k) G ∧ capSeries G R (B^s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,IsZeta.of_coeff (by simp) ?_,?_⟩
    · intro k
      by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one,hk]
    · intro k
      by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one,hk]
  | @insert i s hi ih =>
    obtain ⟨G,hG,hb⟩ := ih
    have hi' : capSeries (PowerSeries.rescale (z i) F) R B := by
      intro k
      dsimp only
      rw [PowerSeries.coeff_rescale,norm_mul,norm_pow,hz,one_pow,one_mul]
      exact hc k
    simp only [card_insert_of_notMem hi,pow_succ',sum_insert hi,add_mul]
    exact ⟨_,(scale h (z i)).mul hG,hi'.mul (zero_lt_one.trans_le hR) hb⟩

lemma sampled (hj : 1 ≤ j) (hr : 1 ≤ R) (h : IsZeta T F) (hc : capSeries F R (R^L)) :
    ∃ G, IsZeta (fun k => T (j*k)) G ∧ capSeries G (R^j) ((R^j)^L) := by
  obtain ⟨ζ,hζ⟩ := exists_isPrimitiveRoot_padicComplex (p:=p) hj
  have hz : ‖ζ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : j ≠ 0)).mp
    rw [← norm_pow,hζ.pow_eq_one,norm_one,one_pow]
  obtain ⟨G,he,hg⟩ := scaled_sum (fun i : Fin j => ζ^i.val)
    (fun i => by rw [norm_pow,hz,one_pow]) hr h hc univ
  rw [card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm] at hg
  refine ⟨_,sample_logs he hj ?_ ?_,sample_cap hr le_rfl hg⟩
  · intro k hk
    rw [sum_power_primitive hζ,ite_eq_right hk,zero_mul]
  · intro k _
    rw [sum_power_primitive hζ,ite_eq_left (dvd_mul_right _ _)]

theorem dilate (hj : 1 ≤ j) (hr : 1 ≤ R) (h : capped T R (R^L)) :
    capped (fun k => T (j*k)) (R^j) ((R^j)^L) := by
  obtain ⟨U,V,h,e⟩ := h
  refine ⟨fun N k => U N (j*k),fun N k => V N (j*k),fun k hk =>
    h (j*k) (Nat.mul_pos hj hk),?_⟩
  intro N
  obtain ⟨G,H,hG,hH,hg,hh⟩ := e N
  obtain ⟨G',hG',hg'⟩ := sampled hj hr hG hg
  obtain ⟨H',hH',hh'⟩ := sampled hj hr hH hh
  exact ⟨G',H',hG',hH',hg',hh'⟩

theorem disc {S : ℝ} {s : ℕ} {U : ℕ → ℤ} (hs : 1 ≤ S)
    (h : capped (fun k => (U k:ℂ_[p])) (S^(s+3)) ((S^(s+3))^L)) :
    Decimation.Disc p S s L U := by
  intro j hj
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact dilate hj (one_le_pow₀ hs) h

lemma enlarge {C : ℝ} (h : capped T R B) (hb : B ≤ C) : capped T R C := by
  obtain ⟨U,V,h,e⟩ := h
  refine ⟨U,V,h,?_⟩
  intro N
  obtain ⟨G,H,hG,hH,hg,hh⟩ := e N
  exact ⟨G,H,hG,hH,fun i => (hg i).trans hb,fun i => (hh i).trans hb⟩

end Fruit.Sample
end
end
