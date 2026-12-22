import Mathlib
namespace SlopeMass
open Finset
variable {t : ℕ} [Fact t.Prime]
lemma interchange (f : ZMod t → ZMod t → ZMod t → ZMod t → ℝ) :
    (∑ a, ∑ x, ∑ y, ∑ z, f a x y z) = ∑ y, ∑ z, ∑ a, ∑ x, f a x y z := by
  simp_rw [← Fintype.sum_prod_type' (fun a x => ∑ y, ∑ z, f a x y z)]
  simp_rw [← Fintype.sum_prod_type' (fun y z => ∑ a, ∑ x, f a x y z)]
  simp_rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Equiv.prodComm (ZMod t × ZMod t) (ZMod t × ZMod t))
    (fun x => f x.1.1 x.1.2 x.2.1 x.2.2)).symm
lemma incidence (L : ZMod t → ZMod t → ℝ) :
    (∑ u, ∑ v, (∑ m, L m (v-m*u)) ^ 2) =
      (∑ m, ∑ b, L m b)^2 - (∑ m, (∑ b, L m b)^2) +
        (t:ℝ) * ∑ m, ∑ b, L m b ^ 2 := by
  have step (m n : ZMod t) :
      (∑ u, ∑ v, L m (v-m*u) * L n (v-n*u)) =
      (∑ j, L m j) * (∑ j, L n j) - (if n=m then (∑ j, L m j)^2 else 0) +
      (if n=m then (t:ℝ) * ∑ j, L m j ^ 2 else 0) := by
    by_cases h : n=m
    · subst n
      have e (u) := Equiv.sum_comp (Equiv.subRight (m*u)) (fun j => L m j ^ 2)
      simp only [Equiv.subRight_apply, sq] at e
      simp [e,sq,nsmul_eq_mul,ZMod.card]
    have a (u : ZMod t) : (∑ v, L m (v-m*u) * L n (v-n*u)) =
        ∑ b, L m b * L n (b+(m-n)*u) := by
      rw [← Equiv.sum_comp (Equiv.addRight (m*u)) (fun v => L m (v-m*u) * L n (v-n*u))]
      refine sum_congr rfl fun b _ => ?_
      change L m (b+m*u-m*u) * L n (b+m*u-n*u) = _
      rw [add_sub_cancel_right,show b+m*u-n*u = b+(m-n)*u by ring]
    simp_rw [a]
    rw [sum_comm,sum_mul]
    simp only [h,↓reduceIte,sub_zero,add_zero]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_sum]
    congr 1
    exact Equiv.sum_comp ((Equiv.mulLeft₀ _ (sub_ne_zero.mpr (Ne.symm h))).trans (Equiv.addLeft b)) (L n)
  simp_rw [sq,sum_mul,mul_sum]
  rw [interchange]
  simp_rw [step]
  simp [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sq]
end SlopeMass

namespace SlopeMass
open Finset
variable {t : ℕ} [Fact t.Prime]
abbrev Edge := ℕ × ℕ
lemma moment (E : Finset Edge) (u : Edge → ZMod t → ZMod t → ℝ)
    (k : Edge → ℝ) (hk : ∀ e ∈ E, 0 ≤ k e)
    (hn : ∀ e ∈ E, ∀ m b, 0 ≤ u e m b)
    (hm : ∀ e ∈ E, (∑ m, ∑ b, u e m b) ≤ 1)
    (hp : ∀ e ∈ E, ∀ m b, u e m b ≠ 0 → (∑ i ∈ E, u i m b) ≤ k e) :
    (∑ m, ∑ b, ∑ e ∈ E, u e m b) ^ 2 ≤ (E.card:ℝ)^2 ∧
    (∑ m, ∑ b, (∑ e ∈ E, u e m b) ^ 2) ≤ ∑ e ∈ E, k e := by
  have sw (g : Edge → ZMod t → ZMod t → ℝ) :
      (∑ m, ∑ b, ∑ e ∈ E, g e m b) = ∑ e ∈ E, ∑ m, ∑ b, g e m b := by
    simp_rw [← Fintype.sum_prod_type']
    rw [sum_comm]
  constructor
  · rw [sw]
    apply pow_le_pow_left₀ (sum_nonneg fun e h => sum_nonneg fun m _ => sum_nonneg fun b _ => hn e h m b)
    simpa using sum_le_sum (s:=E) (g:=fun _ => (1:ℝ)) hm
  · calc
      _ = ∑ e ∈ E, ∑ m, ∑ b, u e m b * ∑ i ∈ E, u i m b := by
        rw [← sw]
        simp_rw [sq,← sum_mul]
      _ ≤ _ := by
        refine sum_le_sum fun e he => ?_
        refine le_trans (b:=(∑ m, ∑ b, u e m b) * k e) ?_
          ((mul_le_mul_of_nonneg_right (hm e he) (hk e he)).trans (one_mul _).le)
        simp_rw [sum_mul]
        refine sum_le_sum fun m _ => sum_le_sum fun b _ => ?_
        by_cases z : u e m b = 0
        · simp [z]
        exact mul_le_mul_of_nonneg_left (hp e he m b z) (hn e he m b)
def atom (s : ℕ → ZMod t) (f : ℕ → ZMod t → ℝ) (e : Edge) (m b : ZMod t) :=
    ∑ y : ZMod t, if b*y = s e.1 - s e.2 then f e.1 (m*y) * f e.2 y else 0
lemma mass (s : ℕ → ZMod t) (f : ℕ → ZMod t → ℝ) (e : Edge)
    (h : f e.2 0 = 0) (n : ∀ z, 0 ≤ f e.2 z)
    (p : ∑ z, f e.1 z ≤ 1) (q : ∑ z, f e.2 z ≤ 1) :
    (∑ m, ∑ b, atom s f e m b) ≤ 1 := by
  rw [show (∑ m, ∑ b, atom s f e m b) =
        ∑ m, ∑ y, f e.1 (m*y) * f e.2 y from by
      apply sum_congr rfl
      intro m _
      unfold atom
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases z : y=0
      · simp [z,h]
      simp_rw [← eq_div_iff z]
      simp]
  rw [sum_comm]
  refine le_trans (b:=∑ y, f e.2 y) (sum_le_sum ?_) q
  intro y _
  by_cases z : y=0
  · simp [z,h]
  rw [← sum_mul,show (∑ m, f e.1 (m*y)) = ∑ m, f e.1 m from
    Equiv.sum_comp (Equiv.mulRight₀ _ z) _]
  exact (mul_le_mul_of_nonneg_right p (n y)).trans (one_mul _).le
end SlopeMass

namespace SlopeMass
open Finset
variable {t : ℕ} [Fact t.Prime]
lemma peak (I : Finset ℕ) (E : Finset Edge) (s : ℕ → ZMod t) (f : ℕ → ZMod t → ℝ)
    (A : ℝ) (R : ℕ) (ha : 0 ≤ A) (he : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I)
    (hf : ∀ i ∈ I, f i 0 = 0 ∧ (∀ z, 0 ≤ f i z ∧ f i z ≤ A) ∧ (∑ z, f i z) ≤ 1)
    (hr : ∀ i ∈ I, ∀ z : ZMod t, (I.filter (fun j => (i,j) ∈ E ∧ s j = z)).card ≤ R)
    (m b : ZMod t) :
    (∑ e ∈ E, atom s f e m b) ≤ (I.card:ℝ) * R * A := by
  by_cases eq : m=0
  · have zz (e) (h : e ∈ E) : atom s f e m b = 0 := by
      simp [atom,eq,(hf _ (he _ h).1).1]
    rw [sum_eq_zero zz]
    positivity
  have ee : (∑ e ∈ E, atom s f e m b) =
      ∑ i ∈ I, ∑ y, ∑ j ∈ I.filter (fun j => (i,j) ∈ E ∧ s j = s i - b*y),
        f i (m*y) * f j y := by
    have sub : E ⊆ I ×ˢ I := fun e h => mem_product.mpr (he e h)
    have ef : (I ×ˢ I).filter (fun e => e ∈ E) = E := by
      ext x; simp only [mem_filter,and_iff_right_iff_imp];exact fun h => sub h
    conv_lhs => rw [← ef,sum_filter,sum_product]
    apply sum_congr rfl
    intro i _
    simp_rw [sum_filter]
    rw [sum_comm (s:=univ) (t:=I) (f:=fun y j => if (i,j) ∈ E ∧ s j = s i - b*y then f i (m*y)*f j y else 0)]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : (i,j) ∈ E
    · simp [hj,atom,eq_sub_iff_add_eq,add_comm]
    · simp [hj]
  rw [ee,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ ∑ y, (R:ℝ) * A * f i (m*y) := by
      refine sum_le_sum fun y _ => ?_
      let S := I.filter (fun j => (i,j) ∈ E ∧ s j = s i - b*y)
      have nn := ((hf _ hi).2.1 (m*y)).1
      calc
        _ ≤ ∑ _j ∈ S, f i (m*y) * A := by
          refine sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_left (((hf j (mem_filter.mp hj).1).2.1 y).2) nn
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_comm (f i _),mul_assoc (R:ℝ)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr i hi (s i-b*y)) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum,show (∑ y, f i (m*y)) = ∑ j, f i j from Equiv.sum_comp (Equiv.mulLeft₀ _ eq) _]
      exact (mul_le_mul_of_nonneg_left (hf i hi).2.2 (by positivity : 0 ≤ (R:ℝ)*A)).trans (mul_one _).le
end SlopeMass

open Finset SlopeMass
theorem Conjectures.Goldbach.RoughWeightedPrimeFieldLinesWithRepeatedCenters : (by
  classical
  exact
    ∀ (t : ℕ) [Fact t.Prime] (I : Finset ℕ) (E : Finset (ℕ × ℕ))
      (s : ℕ → ZMod t) (f : ℕ → ZMod t → ℝ) (A : ℝ) (R : ℕ),
    0 ≤ A → (∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I) →
    (∀ i ∈ I, f i 0 = 0 ∧ (∀ z, 0 ≤ f i z ∧ f i z ≤ A) ∧ (∑ z, f i z) ≤ 1) →
    (∀ i ∈ I, ∀ z : ZMod t, (I.filter (fun j => (i,j) ∈ E ∧ s j = z)).card ≤ R) →
    let J := E.filter fun e => s e.1 = s e.2
    let W := fun u v : ZMod t =>
      ∑ e ∈ E, ∑ x : ZMod t, ∑ y : ZMod t,
        if x*u - y*v = s e.2 - s e.1 then f e.1 x * f e.2 y else 0
    let L := fun m b : ZMod t =>
      ∑ e ∈ E, ∑ y : ZMod t,
        if b*y = s e.1 - s e.2 then f e.1 (m*y) * f e.2 y else 0
    (∑ u, ∑ v, W u v ^ 2) =
      (∑ m, ∑ b, L m b)^2 - (∑ m, (∑ b, L m b)^2) +
        (t:ℝ) * ∑ m, ∑ b, L m b ^ 2 ∧
    (∑ u, ∑ v, W u v ^ 2) ≤ (E.card:ℝ)^2 +
      (t:ℝ) * (((E.card - J.card : ℕ):ℝ) *
        min (((E.card - J.card : ℕ):ℝ) * A^2) ((I.card:ℝ) * R * A) +
        (J.card:ℝ)^2 * A)) := by
  intro t inst I E s f A R ha he hf hr J W L
  have ray (u v : ZMod t) : W u v = ∑ m, L m (v-m*u) := by
    unfold W L
    rw [sum_comm (s:=univ) (t:=E)]
    refine sum_congr rfl fun e h => ?_
    rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun m y =>
      if (v-m*u)*y=s e.1-s e.2 then f e.1 (m*y)*f e.2 y else 0)]
    refine sum_congr rfl fun y _ => ?_
    by_cases z : y=0
    · simp [z,(hf _ (he _ h).2).1]
    rw [← Equiv.sum_comp (Equiv.mulRight₀ _ z) (fun x =>
      if x*u-y*v=s e.2-s e.1 then f e.1 x*f e.2 y else 0)]
    refine sum_congr rfl fun m _ => ?_
    simp only [Equiv.mulRight₀_apply]
    rw [show (v-m*u)*y = -(m*y*u-y*v) by ring,← neg_sub (s e.2) (s e.1)]
    simp only [neg_inj]
  have en := incidence L
  simp_rw [← ray] at en
  refine ⟨en,?_⟩
  let P := fun e : Edge => s e.1=s e.2
  let N := E.filter fun e => ¬ P e
  have cardN : N.card = E.card - J.card := by
    have l := card_filter_add_card_filter_not (s:=E) P
    change J.card + N.card = E.card at l
    omega
  let C := min ((N.card:ℝ) * A^2) ((I.card:ℝ) * R * A)
  let K := fun e : Edge => if P e then (J.card:ℝ)*A else C
  have kn (e) (_ : e ∈ E) : 0 ≤ K e := by
    unfold K C
    split <;> positivity
  have nn (e) (h : e ∈ E) (m b) : 0 ≤ atom s f e m b := by
    apply sum_nonneg
    intro y _
    split
    · exact mul_nonneg (((hf _ (he e h).1).2.1 _).1) (((hf _ (he e h).2).2.1 _).1)
    · exact le_rfl
  have hm (e) (h : e ∈ E) : (∑ m, ∑ b, atom s f e m b) ≤ 1 :=
    mass s f e (hf _ (he _ h).2).1 (fun z => ((hf _ (he _ h).2).2.1 z).1)
      (hf _ (he _ h).1).2.2 (hf _ (he _ h).2).2.2
  have pk (e) (h : e ∈ E) (m b) (nz : atom s f e m b ≠ 0) :
      (∑ i ∈ E, atom s f i m b) ≤ K e := by
    by_cases z : b=0
    · subst b
      have Z (i) (hi : ¬P i) : atom s f i m 0 = 0 := by
        have u := sub_ne_zero.mpr hi
        simp [atom,Ne.symm u]
      have pe : P e := Classical.byContradiction fun d => nz (Z e d)
      simp only [K,ite_eq_left pe]
      calc
        _ = ∑ i ∈ J, atom s f i m 0 := by
          exact (sum_subset (filter_subset _ _) fun i hi ni =>
            Z i (fun p => ni (mem_filter.mpr ⟨hi,p⟩))).symm
        _ ≤ ∑ _i ∈ J, A := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨he',eq⟩ := mem_filter.mp hi
          obtain ⟨u,v⟩ := he i he'
          simp only [atom,eq,sub_self,zero_mul,↓reduceIte]
          calc
            _ ≤ ∑ y, A * f i.2 y := sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
              (((hf _ u).2.1 _).2) (((hf _ v).2.1 _).1)
            _ ≤ _ := by
              rw [← mul_sum]
              exact (mul_le_mul_of_nonneg_left (hf _ v).2.2 ha).trans (mul_one _).le
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    · have Z (i) (hi : i ∈ E) (p : P i) : atom s f i m b = 0 := by
        change s i.1 = s i.2 at p
        simp [atom,p,z,(hf _ (he _ hi).2).1]
      have pe : ¬P e := fun d => nz (Z e h d)
      simp only [K,ite_eq_right pe]
      refine le_min ?_ (peak I E s f A R ha he hf hr m b)
      calc
        _ = ∑ i ∈ N, atom s f i m b := by
          exact (sum_subset (filter_subset _ _) fun i hi ni =>
            Z i hi (Classical.byContradiction fun p => ni (mem_filter.mpr ⟨hi,p⟩))).symm
        _ ≤ ∑ _i ∈ N, A^2 := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨u,v⟩ := he i (mem_filter.mp hi).1
          unfold atom
          simp_rw [mul_comm b,← eq_div_iff z]
          simp only [sum_ite_eq',mem_univ,↓reduceIte,sq]
          exact mul_le_mul (((hf _ u).2.1 _).2) (((hf _ v).2.1 _).2) (((hf _ v).2.1 _).1) ha
        _ = _ := by rw [sum_const,nsmul_eq_mul]
  obtain ⟨h1,h2⟩ := moment E (atom s f) K kn nn hm pk
  have kt : ∑ e ∈ E, K e = (N.card:ℝ)*C+(J.card:ℝ)^2*A := by
    have e : ∑ i ∈ E, K i = (∑ _i ∈ J, (J.card:ℝ)*A) + ∑ _i ∈ N, C := by
      unfold J N
      rw [sum_filter,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [K,P]
      split_ifs <;> simp [J]
    rw [e,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    ring
  rw [en,← cardN]
  rw [kt] at h2
  exact add_le_add ((sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans h1)
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg t))
