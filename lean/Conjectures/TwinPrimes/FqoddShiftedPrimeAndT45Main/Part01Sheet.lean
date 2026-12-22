import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain
-- SPDX-License-Identifier: Apache-2.0

-- Sheet
namespace ShiftFactor
open Finset Polynomial ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {a j n : ℕ} {s : K} {h D : K[X]}
  {α β : K[X] → ℝ}

structure Sheet (r : Regime p (Fintype.card K)) (c : ℝ) (n a j : ℕ)
    (s : K) (h D : K[X]) (α β : K[X] → ℝ) : Prop where
  admissible : shape 0 n 0 s h
  minA : c*n ≤ (a:ℝ)
  minJ : c*n ≤ (j:ℝ)
  factor : D.Monic
  small : D.natDegree ≤ r.order n^2
  soft : Smooth (avoided r n s h) D
  sizes : a+D.natDegree+j=n
  short_le : ∀ M, |α M| ≤ 1
  long_le : ∀ F, |β F| ≤ 1
  support : ∀ F, β F ≠ 0 → Rough (avoided r n s h) F

lemma Sheet.shift_mem (hp : Sheet r c n a j s h D α β) :
    ∀ M ∈ monics K a, ∀ F ∈ monics K j, shifted s h D M F ∈ monics K n := by
  intro M hm F hf
  apply hp.admissible.monic
  exact mon_product (mon_product (mem_monics.mpr ⟨hp.factor,rfl⟩) hm rfl) hf
    (by rw [add_comm D.natDegree]; exact hp.sizes)

def Flat (r : Regime p (Fintype.card K)) (n j : ℕ) (β : K[X] → ℝ) :=
  Uniform β j (n-r.order n^3) ((Fintype.card K:ℝ)^j / (Fintype.card K:ℝ)^Regime.apLoss (r.order n))

end
end ShiftFactor

-- TwoTests
namespace ShiftFactor.Avoid
open Polynomial Finset Sieve
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {I J : Finset (K[X])} {P M H F G D : K[X]} {d j a l t b : ℕ}
  {v : Bool × K[X]} {S : Finset (Bool × K[X])} {f : K[X] → ℝ}

def indices (I J : Finset (K[X])) :=
  (I.image fun P => (false,P)) ∪ (J.image fun P => (true,P))

def broken (M H : K[X]) (v : Bool × K[X]) (F : K[X]) :=
  v.2 ∣ (if v.1 then M*F-H else F)

def faults (I J : Finset (K[X])) (M H F : K[X]) :=
  (indices I J).filter fun v => broken M H v F

def cost (v : Bool × K[X]) := 1/normP v.2

omit [Fintype K] in
lemma left : (false,P) ∈ indices I J ↔ P ∈ I := by simp [indices]
omit [Fintype K] in
lemma right : (true,P) ∈ indices I J ↔ P ∈ J := by simp [indices]

omit [Fintype K] in
lemma no_fault :
    faults I J M H F = ∅ ↔ Rough I F ∧ Rough J (M*F-H) := by
  rw [faults,filter_eq_empty_iff]
  exact ⟨fun h => ⟨fun P hP => h (left.mpr hP),fun P hP => h (right.mpr hP)⟩,
    fun h => by
      rintro ⟨_|_,P⟩ hp
      · exact h.1 P (left.mp hp)
      · exact h.2 P (right.mp hp)⟩

omit [Fintype K] in
lemma second_mem (hs : J ⊆ I) (hv : v ∈ indices I J) : v.2 ∈ I := by
  rcases v with ⟨_|_,P⟩
  · exact left.mp hv
  exact hs (right.mp hv)

omit [DecidableEq K] in
lemma cost_nonneg (v : Bool × K[X]) : 0 ≤ cost v := by unfold cost normP; positivity

lemma total (hs : J ⊆ I) :
    ∑ v ∈ indices I J, cost v ≤ 2*primeMass I := by
  have hp : Disjoint (I.image fun P => (false,P)) (J.image fun P => (true,P)) := by
    simp [Finset.disjoint_left]
  have he : primeMass J ≤ primeMass I := by
    unfold primeMass
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold normP;positivity)
  rw [indices,sum_union hp,sum_image (by simp [Set.InjOn]),sum_image (by simp [Set.InjOn])]
  change primeMass I + primeMass J ≤ _
  linarith

end
end ShiftFactor.Avoid

-- TestResidue
namespace ShiftFactor.Avoid
open Polynomial Finset Sieve
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {I J : Finset (K[X])} {P M H F G D : K[X]} {d j a l t b : ℕ}
  {v : Bool × K[X]} {S : Finset (Bool × K[X])} {f : K[X] → ℝ}

structure Rules (H : K[X]) (I J : Finset (K[X])) : Prop where
  primes : PrimeSet I
  sub : J ⊆ I
  unit : ∀ P ∈ J, ¬P ∣ H

def modulus (S : Finset (Bool × K[X])) := ∏ v ∈ S, v.2

omit [Fintype K]

lemma Rules.prime (h : Rules H I J) (hv : v ∈ indices I J) : primeP v.2 :=
  h.primes _ (second_mem h.sub hv)

lemma Rules.monic (h : Rules H I J) (hs : S ⊆ indices I J) : (modulus S).Monic :=
  monic_prod_of_monic _ _ fun _ hv => (h.prime (hs hv)).1

lemma Rules.either (h : Rules H I J) (hf : (true,P) ∈ faults I J M H F) :
    (false,P) ∉ faults I J M H F := by
  intro hx
  obtain ⟨hp,he⟩ := mem_filter.mp hf
  exact h.unit P (right.mp hp) ((dvd_sub_right (dvd_mul_of_dvd_right
    (show P ∣ F from (mem_filter.mp hx).2) M)).mp he)

lemma Rules.injective (h : Rules H I J) (hs : S ⊆ faults I J M H F) :
    Set.InjOn Prod.snd (S : Set (Bool × K[X])) := by
  rintro ⟨b,P⟩ hu ⟨c,Q⟩ hv (he : P=Q)
  subst Q
  cases b <;> cases c
  · rfl
  · exact (h.either (hs hv) (hs hu)).elim
  · exact (h.either (hs hu) (hs hv)).elim
  · rfl

lemma Rules.residue (h : Rules H I J) (hs : S ⊆ faults I J M H G) :
    S ⊆ faults I J M H F ↔ modulus S ∣ F-G := by
  have hh : S ⊆ indices I J := hs.trans (filter_subset _ _)
  constructor
  · intro hf
    refine prod_dvd_of_coprime (fun u hu v hv hn =>
      (h.prime (hh hu)).coprime (h.prime (hh hv)) (fun e => hn (h.injective hs hu hv e))) ?_
    rintro ⟨b,P⟩ hp
    have he := (mem_filter.mp (hs hp)).2
    have hg := (mem_filter.mp (hf hp)).2
    cases b
    · exact dvd_sub hg he
    have hc := (h.primes P (h.sub (right.mp (hh hp)))).2.coprime_iff_not_dvd.mpr
      (h.unit P (right.mp (hh hp)))
    apply (coprime_of_shift (M:=M) (F:=G) hc he).dvd_of_dvd_mul_left
    rw [mul_sub,←sub_sub_sub_cancel_right _ _ H]
    exact dvd_sub hg he
  rintro hd ⟨b,P⟩ hp
  have he := (mem_filter.mp (hs hp)).2
  have hx : P ∣ F-G := (dvd_prod_of_mem Prod.snd hp).trans hd
  refine mem_filter.mpr ⟨hh hp,?_⟩
  cases b
  · exact (dvd_sub_left (show P ∣ G from he)).mp hx
  apply (dvd_sub_left (show P ∣ M*G-H from he)).mp
  change P ∣ M*F-H-(M*G-H)
  rw [sub_sub_sub_cancel_right,←mul_sub]
  exact dvd_mul_of_dvd_right hx M

end
end ShiftFactor.Avoid

-- TestMeet
namespace ShiftFactor.Avoid
open Polynomial Sieve
open Finset hiding lcm_dvd_iff lcm_ne_zero_iff
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {I J : Finset (K[X])} {P M H F G D : K[X]} {d j a l t b : ℕ}
  {v : Bool × K[X]} {S : Finset (Bool × K[X])} {f : K[X] → ℝ}

namespace Rules
variable (h : Rules H I J)
include h

lemma meet (hf : F ∈ classSet D G j l) (hs : S ⊆ faults I J M H F) :
    (classSet D G j l).filter (fun x => S ⊆ faults I J M H x) =
      classSet (GCDMonoid.lcm D (modulus S)) F j l := by
  have he := (mem_class.mp hf).2
  ext x
  rw [mem_filter,mem_class,mem_class,h.residue hs]
  constructor
  · rintro ⟨⟨hm,ha⟩,hd⟩
    have hh := ha.trans he.symm
    exact ⟨hm,lcm_dvd_iff.mpr ⟨hh.1,hd⟩,hh.2⟩
  rintro ⟨hm,hc,hl⟩
  obtain ⟨hD,hP⟩ := lcm_dvd_iff.mp hc
  exact ⟨⟨hm,(show Agree D j l x F from ⟨hD,hl⟩).trans he⟩,hP⟩

omit [Fintype K] in
lemma degree (hs : S ⊆ indices I J) (hcard : S.card ≤ t) (hi : ∀ P ∈ I, P.natDegree ≤ d) :
    (modulus S).natDegree ≤ t*d := by
  rw [modulus,natDegree_prod S Prod.snd (fun _ hv => (h.prime (hs hv)).2.ne_zero)]
  exact (sum_le_sum fun _ hv => hi _ (second_mem h.sub (hs hv))).trans
    (by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ hcard)

lemma twist {R : ℝ} (hm : Uniform f j b R) (hr : 0 ≤ R) (hd : D ≠ 0)
    (hs : S ⊆ indices I J) (hl : D.natDegree+l+(modulus S).natDegree ≤ b) (G M : K[X]) :
    |∑ x ∈ classSet D G j l with S ⊆ faults I J M H x, f x| ≤ R := by
  rcases eq_empty_or_nonempty ((classSet D G j l).filter (fun x => S ⊆ faults I J M H x))
    with he|⟨F,hF⟩
  · rwa [he,sum_empty,abs_zero]
  obtain ⟨hf,hP⟩ := mem_filter.mp hF
  rw [h.meet hf hP]
  have hp := (h.monic hs).ne_zero
  refine hm _ _ _ (lcm_ne_zero_iff.mpr ⟨hd,hp⟩) (mem_class.mp hf).1 ?_
  have h' := natDegree_le_of_dvd (lcm_dvd (dvd_mul_right D (modulus S))
    (dvd_mul_left (modulus S) D)) (mul_ne_zero hd hp)
  rw [natDegree_mul hd hp] at h'
  omega

end Rules

end
end ShiftFactor.Avoid
