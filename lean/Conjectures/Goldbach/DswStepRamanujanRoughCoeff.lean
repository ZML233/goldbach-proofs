import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
namespace Mi
open Polynomial Finset
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def V (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :=
  (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
def M (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :=
    (V K n).image (fun x => Polynomial.X ^ n + x)
def E (ψ : K → ℂ) (c x : Polynomial K) := ψ ((x % c).coeff (c.natDegree-1))
end
end Mi

namespace Mi
open Polynomial Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
omit [Fintype K] [DecidableEq K] in
lemma vcoeff {n : ℕ} (f : Fin n → K) (j : Fin n) :
    (∑ i : Fin n, C (f i) * X ^ i.val).coeff j.val = f j := by
  simp [Fin.val_inj]

lemma memV {n : ℕ} {x : Polynomial K} : x ∈ V K n ↔ x.degree < n := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact degree_sum_fin_lt f
  · intro h
    let f : Fin n → K := fun i => x.coeff i.val
    refine mem_image.mpr ⟨f, mem_univ _, ?_⟩
    apply AddMonoidAlgebra.ext
    ext i
    by_cases hi : i < n
    · exact vcoeff f ⟨i,hi⟩
    · have hle : (n : WithBot ℕ) ≤ i := WithBot.coe_le_coe.mpr (le_of_not_gt hi)
      exact (coeff_eq_zero_of_degree_lt ((degree_sum_fin_lt f).trans_le hle)).trans
        (coeff_eq_zero_of_degree_lt (h.trans_le hle)).symm

lemma cardV (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    (V K n).card = (Fintype.card K)^n := by
  unfold V
  rw [card_image_of_injective]
  · simp
  · intro f g h
    funext i
    rw [← vcoeff f i, ← vcoeff g i]
    exact congrArg (fun p : Polynomial K => p.coeff i.val) h

lemma memM {k : ℕ} {y : Polynomial K} : y ∈ M K k ↔ (y-X^k).degree < (k : WithBot ℕ) := by
  rw [← memV]
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simpa using hx
  · intro h
    exact mem_image.mpr ⟨_,h,by simp⟩
end Mi

namespace Mi
open Polynomial
variable {K : Type} [Field K] (ψ : K → ℂ)
lemma eadd (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (c x y : Polynomial K) :
    E ψ c (x+y) = E ψ c x * E ψ c y := by
  unfold E
  rw [Polynomial.add_mod, coeff_add, ha]
lemma shift (c l : Polynomial K) (k d : ℕ) (hd : c.natDegree = d) (hk : k < d)
    (hl : l.degree < (↑(d-k:ℕ) : WithBot ℕ)) :
    E ψ c (-(l*X^k)) = ψ (-(l.coeff (d-k-1))) := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hd
    omega
  have hdeg : (l * X^k).degree < c.degree := by
    rw [degree_mul_X_pow, degree_eq_natDegree hc, hd]
    refine lt_of_lt_of_eq (WithBot.add_lt_add_right (by simp) hl) ?_
    exact_mod_cast Nat.sub_add_cancel hk.le
  unfold E
  rw [Polynomial.neg_mod, (Polynomial.mod_eq_self_iff hc).mpr hdeg, coeff_neg,
    hd, show d-1 = (d-k-1)+k by omega,coeff_mul_X_pow]
end Mi

namespace Mi
open Polynomial
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma pick (c y : Polynomial K) (k d : ℕ) (hc : c.Monic) (hd : c.natDegree = d)
    (h : k < d) (hy : y.degree < d) (hn : ¬ (y-X^k).degree < (k : WithBot ℕ)) (a : K) :
    ∃ l : Polynomial K, l.degree < (↑(d-k:ℕ) : WithBot ℕ) ∧ ((l*(y-X^k)) % c).coeff (d-1) = a := by
  let p := y-X^k
  have hp : p ≠ 0 := by
    intro hz
    apply hn
    change p.degree < _
    rw [hz, degree_zero]
    exact WithBot.bot_lt_coe _
  have hp' : p.degree < d := (degree_sub_le _ _).trans_lt
    (max_lt hy (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr h))
  have hlow : k ≤ p.natDegree := by
    have hk : (k : WithBot ℕ) ≤ p.degree := le_of_not_gt hn
    rw [degree_eq_natDegree hp] at hk
    exact WithBot.coe_le_coe.mp hk
  rw [degree_eq_natDegree hp] at hp'
  have hu : p.natDegree < d := WithBot.coe_lt_coe.mp hp'
  let m := d - 1 - p.natDegree
  let b := a / p.leadingCoeff
  have hm : m < d-k := by unfold m; omega
  have hm' : m + p.natDegree < d := by unfold m; omega
  have eq : d-1 = p.natDegree + m := by unfold m; omega
  refine ⟨C b * X^m, (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hm), ?_⟩
  have hd' : (C b * X^m * p).degree < c.degree := by
    rw [degree_mul, degree_eq_natDegree hp, degree_eq_natDegree hc.ne_zero, hd]
    refine (add_le_add_left (degree_C_mul_X_pow_le _ _) _).trans_lt ?_
    change (↑(m+p.natDegree) : WithBot ℕ) < ↑d
    exact WithBot.coe_lt_coe.mpr hm'
  change ((C b * X^m * p) % c).coeff (d-1) = a
  rw [(Polynomial.mod_eq_self_iff hc.ne_zero).mpr hd', mul_assoc, coeff_C_mul, eq, coeff_X_pow_mul]
  exact div_mul_cancel₀ a (leadingCoeff_ne_zero.mpr hp)
end Mi

namespace Mi
open Finset Polynomial
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma orth (S : Finset (Polynomial K)) (f : Polynomial K → ℂ) (a : Polynomial K)
    (ha : f a ≠ 1) (had : ∀ x, f (x+a) = f x * f a)
    (hadd : ∀ x ∈ S, x+a ∈ S) : ∑ x ∈ S, f x = 0 := by
  have hi : Set.InjOn (fun x => x+a) S := by intro x _ y _ h; exact add_right_cancel h
  have he : S.image (fun x => x+a) = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr hadd) (le_of_eq (card_image_of_injOn hi).symm)
  have ht : (∑ x ∈ S, f x)*f a = ∑ x ∈ S, f x := by
    rw [sum_mul]
    simp only [← had]
    exact (sum_image hi).symm.trans (by rw [he])
  exact (mul_eq_zero.mp (show (∑ x ∈ S, f x)*(f a-1) = 0 by rw [mul_sub,ht,mul_one,sub_self])).resolve_right
    (sub_ne_zero.mpr ha)
lemma cancel (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hne : ∃ x, ψ x ≠ 1)
    (b m : Polynomial K) (hb : b.Monic) (hm : ¬ b ∣ m) :
    (∑ t ∈ V K b.natDegree, E ψ b (m*t)) = 0 := by
  have hr : m % b ≠ 0 := fun h => hm (EuclideanDomain.mod_eq_zero.mp h)
  have hdeg := Polynomial.degree_mod_lt m hb.ne_zero
  have hr' := hdeg
  rw [degree_eq_natDegree hr, degree_eq_natDegree hb.ne_zero] at hr'
  have hpos : 0 < b.natDegree :=
    (Nat.zero_le _).trans_lt (WithBot.coe_lt_coe.mp hr')
  have hy : (m % b + X^0).degree < (b.natDegree : WithBot ℕ) := by
    rw [degree_eq_natDegree hb.ne_zero] at hdeg
    exact (degree_add_le _ _).trans_lt (max_lt hdeg (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hpos))
  have hn : ¬ (m % b + X^0 - X^0).degree < (↑(0:ℕ) : WithBot ℕ) := by
    rw [add_sub_cancel_right, degree_eq_natDegree hr]
    exact not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _))
  obtain ⟨x,hx⟩ := hne
  obtain ⟨l,hl,he⟩ := pick b (m % b + X^0) 0 _ hb rfl hpos hy hn x
  rw [add_sub_cancel_right] at he
  have modEq : (m*l) % b = (l*(m % b)) % b := by
    rw [mul_comm m,Polynomial.mul_mod l m b, Polynomial.mul_mod l (m % b) b,
      (Polynomial.mod_eq_self_iff hb.ne_zero).mpr hdeg]
  refine orth _ (fun t => E ψ b (m*t)) l ?_ ?_ ?_
  · unfold E
    rwa [modEq,he]
  · intro t
    rw [mul_add, eadd ψ ha]
  · intro t ht
    exact memV.mpr ((degree_add_le _ _).trans_lt (max_lt (memV.mp ht) hl))
end Mi

namespace Mi
open Polynomial
variable {K : Type} [Field K] [DecidableEq K]
lemma liftE (ψ : K → ℂ) (b c x : Polynomial K) (hb : b.Monic) (hc : c.Monic) :
    E ψ (b*c) (b*x) = E ψ c x := by
  unfold E
  rw [Polynomial.mul_mod_mul_left]
  by_cases h : c.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hc h, EuclideanDomain.mod_one]
    simp
  have hm : (x % c).natDegree ≤ c.natDegree - 1 := by
    have hl := Polynomial.natDegree_mod_lt x h
    omega
  rw [natDegree_mul hb.ne_zero hc.ne_zero,
    show b.natDegree + c.natDegree - 1 = b.natDegree + (c.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le (le_refl b.natDegree) hm, hb.coeff_natDegree, one_mul]
end Mi

namespace Mi
open Polynomial Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma miff {n : ℕ} {p : Polynomial K} : p ∈ M K n ↔ p.Monic ∧ p.natDegree = n := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hd := memV.mp hx
    refine ⟨monic_X_pow_add hd, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rwa [degree_X_pow]
  · rintro ⟨hp, hn⟩
    apply memM.mpr
    have hd : p.degree = (X ^ n : Polynomial K).degree := by
      rw [degree_eq_natDegree hp.ne_zero, hn, degree_X_pow]
    have hl : p.leadingCoeff = (X ^ n : Polynomial K).leadingCoeff := by
      rw [hp.leadingCoeff, leadingCoeff_X_pow]
    simpa only [degree_eq_natDegree hp.ne_zero, hn] using degree_sub_lt_left hd hp.ne_zero hl

lemma cardM (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    (M K n).card = Fintype.card K ^ n := by
  unfold M
  rw [card_image_of_injective, cardV]
  exact fun _ _ h => add_left_cancel h
end Mi

namespace Mi
open Polynomial
variable {K : Type} [Field K]
lemma factor (c w : Polynomial K) (hc : c.Monic) :
    ∃ a b v : Polynomial K, a.Monic ∧ b.Monic ∧ a*b=c ∧ a*v=w ∧ IsCoprime v b := by
  classical
  let g := EuclideanDomain.gcd w c
  have hgc : g ∣ c := EuclideanDomain.gcd_dvd_right w c
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hc.ne_zero hgc
  let a := normalize g
  have ha : a.Monic := monic_normalize hg
  obtain ⟨b, hbc⟩ : a ∣ c := normalize_dvd_iff.mpr hgc
  obtain ⟨v, hvw⟩ : a ∣ w := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left w c)
  refine ⟨a,b,v,ha,ha.of_mul_monic_left (hbc ▸ hc),hbc.symm,hvw.symm,?_⟩
  obtain ⟨z,hz⟩ : g ∣ a := dvd_normalize_iff.mpr (dvd_refl _)
  refine ⟨EuclideanDomain.gcdA w c * z,EuclideanDomain.gcdB w c * z,?_⟩
  apply mul_left_cancel₀ ha.ne_zero
  have h : g = a*v * EuclideanDomain.gcdA w c + a*b * EuclideanDomain.gcdB w c := by
    rw [← hvw,← hbc]
    exact EuclideanDomain.gcd_eq_gcd_ab w c
  calc
    _ = (a*v * EuclideanDomain.gcdA w c + a*b * EuclideanDomain.gcdB w c) * z := by ring
    _ = _ := by rw [← h,← hz,mul_one]
lemma unique (a b v a' b' v' : Polynomial K) (ha : a.Monic) (ha' : a'.Monic)
    (_hb : b.Monic) (h1 : a*b=a'*b') (h2 : a*v=a'*v') (h3 : IsCoprime v b)
    (h4 : IsCoprime v' b') : a=a' ∧ b=b' ∧ v=v' := by
  classical
  have step {p q x y : Polynomial K} (h : IsCoprime x y) (hx : p ∣ q*x)
      (hy : p ∣ q*y) : p ∣ q := by
    obtain ⟨u,t,ht⟩ := h
    have e : q = u*(q*x) + t*(q*y) := by
      calc
        q = q*(u*x+t*y) := by rw [ht,mul_one]
        _ = _ := by ring
    exact e.symm ▸ dvd_add (dvd_mul_of_dvd_right hx u) (dvd_mul_of_dvd_right hy t)
  have heq := normalize_eq_normalize (step h4 ⟨v,h2.symm⟩ ⟨b,h1.symm⟩)
    (step h3 ⟨v',h2⟩ ⟨b',h1⟩)
  rw [ha.normalize_eq_self,ha'.normalize_eq_self] at heq
  subst a'
  exact ⟨rfl,mul_left_cancel₀ ha.ne_zero h1,mul_left_cancel₀ ha.ne_zero h2⟩
end Mi

namespace Mi
open Polynomial
variable {K : Type} [Field K]

lemma smooth (D p : Polynomial K) (hp : p.Monic) :
    ∃ a b : Polynomial K, a.Monic ∧ b.Monic ∧ a*b=p ∧
      (∀ P : Polynomial K, Irreducible P → P ∣ a → P ∣ D) ∧ IsCoprime b D := by
  classical
  generalize hdeg : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases h : ∃ Q : Polynomial K, Irreducible Q ∧ Q ∣ p ∧ Q ∣ D
    · obtain ⟨Q,hQ,hpQ,hD⟩ := h
      have hm := monic_normalize hQ.ne_zero
      obtain ⟨r,hr⟩ := normalize_dvd_iff.mpr hpQ
      have hrm : r.Monic := hm.of_mul_monic_left (hr ▸ hp)
      have hd : r.natDegree < n := by
        have hpos : 0 < (normalize Q).natDegree := by
          by_contra hn
          have he := eq_one_of_monic_natDegree_zero hm (by omega)
          have hh : Q ∣ 1 := he ▸ (dvd_normalize_iff.mpr (dvd_refl Q))
          exact hQ.not_isUnit (isUnit_of_dvd_one hh)
        rw [hr, natDegree_mul hm.ne_zero hrm.ne_zero] at hdeg
        omega
      obtain ⟨a,b,ha,hb,hab,hs,hc⟩ := ih _ hd r hrm rfl
      refine ⟨normalize Q * a,b,hm.mul ha,hb,by rw [mul_assoc,hab,← hr],?_,hc⟩
      intro P hP hPa
      rcases hP.prime.dvd_or_dvd hPa with u|u
      · exact dvd_trans (dvd_normalize_iff.mp u) hD
      · exact hs P hP u
    · refine ⟨1,p,monic_one,hp,one_mul _,fun P _ hP => dvd_trans hP (one_dvd _),?_⟩
      exact isCoprime_of_irreducible_dvd (fun u => hp.ne_zero u.1)
        (fun Q hQ hpQ hD => h ⟨Q,hQ,hpQ,hD⟩)

lemma sep (D a b : Polynomial K) (ha : ∀ P : Polynomial K, Irreducible P → P ∣ a → P ∣ D)
    (hb : IsCoprime b D) (ha' : a.Monic) : IsCoprime a b := by
  exact isCoprime_of_irreducible_dvd (fun u => ha'.ne_zero u.1)
    (fun P hP hpa hpb => hP.not_isUnit (hb.isUnit_of_dvd' hpb (ha P hP hpa)))
end Mi

namespace Mi
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma cardConv (D : Polynomial K) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1),
      (((M K i).filter (fun a => ∀ P : Polynomial K, Irreducible P → P ∣ a → P ∣ D)).card : ℂ) *
      (((M K (n-i)).filter (fun b => IsCoprime b D)).card : ℂ)) = (Fintype.card K : ℂ)^n := by
  let A (i : ℕ) := (M K i).filter (fun a => ∀ P : Polynomial K, Irreducible P → P ∣ a → P ∣ D)
  let B (i : ℕ) := (M K i).filter (fun b => IsCoprime b D)
  let S := (range (n+1)).sigma (fun i => A i ×ˢ B (n-i))
  have eq : S.card = (M K n).card := by
    refine card_bij (fun x _ => x.2.1 * x.2.2) ?_ ?_ ?_
    · rintro ⟨i,a,b⟩ h
      simp only [S,A,B,mem_sigma,mem_range,mem_product,mem_filter,miff] at h
      obtain ⟨hi,⟨⟨ha,ea⟩,_⟩,⟨hb,eb⟩,_⟩ := h
      refine miff.mpr ⟨ha.mul hb,?_⟩
      rw [natDegree_mul ha.ne_zero hb.ne_zero,ea,eb]
      omega
    · rintro ⟨i,a,b⟩ h ⟨j,c,d⟩ l (he : a*b = c*d)
      simp only [S,A,B,mem_sigma,mem_range,mem_product,mem_filter,miff] at h l
      obtain ⟨_,⟨⟨ha,ea⟩,sa⟩,⟨hb,_⟩,sb⟩ := h
      obtain ⟨_,⟨⟨hc,ec⟩,sc⟩,⟨hd,_⟩,sd⟩ := l
      have ac : a ∣ c := (sep D a d sa sd ha).dvd_of_dvd_mul_right (he ▸ dvd_mul_right a b)
      have ca : c ∣ a := (sep D c b sc sb hc).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right c d)
      have eqc := eq_of_monic_of_dvd_of_natDegree_le ha hc ac (hc.natDegree_le_of_dvd ha.ne_zero ca)
      subst c
      have eqb := mul_left_cancel₀ ha.ne_zero he
      subst d
      rw [← ea,← ec]
    · intro p hp
      obtain ⟨hm,hn⟩ := miff.mp hp
      obtain ⟨a,b,ha,hb,e,sa,sb⟩ := smooth D p hm
      rw [← e,natDegree_mul ha.ne_zero hb.ne_zero] at hn
      refine ⟨⟨a.natDegree,a,b⟩,?_,e⟩
      simp only [S,A,B,mem_sigma,mem_range,mem_product,mem_filter,miff]
      exact ⟨by omega,⟨⟨ha,trivial⟩,sa⟩,⟨hb,by omega⟩,sb⟩
  unfold S at eq
  rw [card_sigma,cardM] at eq
  simp only [card_product,A,B] at eq
  exact_mod_cast eq
end Mi

namespace Mi
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma full (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖ = 1)
    (hne : ∃ x, ψ x ≠ 1) (D X : Polynomial K) (h : IsCoprime D X) (n : ℕ) :
    (∑ c ∈ (M K n).filter (fun c => IsCoprime c D), ∑ w ∈ V K n, E ψ c (w*X)) =
      (Fintype.card K : ℂ)^n * (((M K n).filter (fun c => c ∣ X)).card : ℂ) := by
  have h0 : ψ 0 = 1 := by
    have hne0 : ψ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    exact mul_left_cancel₀ hne0 (by rw [mul_one, ← ha, add_zero])
  calc
    _ = ∑ c ∈ (M K n).filter (fun c => c ∣ X), ∑ w ∈ V K n, E ψ c (w*X) := by
      symm
      apply sum_subset
      · intro c hc
        obtain ⟨hm, hd⟩ := mem_filter.mp hc
        exact mem_filter.mpr ⟨hm, h.symm.of_isCoprime_of_dvd_left hd⟩
      · intro c hc hc'
        have hm := (mem_filter.mp hc).1
        have hnd : ¬ c ∣ X := fun hd => hc' (mem_filter.mpr ⟨hm, hd⟩)
        obtain ⟨hcm,hcn⟩ := miff.mp hm
        have hz := cancel ψ ha hne c X hcm hnd
        rw [hcn] at hz
        simpa only [mul_comm X] using hz
    _ = ∑ _c ∈ (M K n).filter (fun c => c ∣ X), (Fintype.card K : ℂ)^n := by
      refine sum_congr rfl ?_
      intro c hc
      have hd := (mem_filter.mp hc).2
      have hw (w : Polynomial K) : E ψ c (w*X) = 1 := by
        unfold E
        rw [EuclideanDomain.mod_eq_zero.mpr (dvd_mul_of_dvd_right hd w), coeff_zero, h0]
      simp [hw, cardV]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
end Mi

namespace Mi
open PowerSeries
lemma conv (q : ℂ) (A B S d : ℕ → ℂ)
    (h1 : ∀ n, (∑ i ∈ Finset.range (n+1), B i * A (n-i)) = q^n)
    (h2 : ∀ n, (∑ i ∈ Finset.range (n+1), A i * S (n-i)) = q^n*d n) (r : ℕ) :
    S r = ∑ i ∈ Finset.range (r+1), q^(r-i) * B i * (d (r-i) - if i=r then 0 else d (r-i-1)) := by
  let D : PowerSeries ℂ := 1 - X*C q
  have hc (n : ℕ) (F : PowerSeries ℂ) :
      coeff n (F * D) = coeff n F - (if n=0 then 0 else coeff (n-1) F*q) := by
    unfold D
    rw [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_C]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply]
    | succ n => simp [coeff_succ_mul_X]
  have ha (n : ℕ) : coeff n (mk B * mk A) = q^n := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa only [coeff_mk] using h1 n
  have hb (n : ℕ) : coeff n (mk A * mk S) = q^n*d n := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa only [coeff_mk] using h2 n
  have he : mk B * mk A * D = 1 := by
    apply PowerSeries.ext
    intro n
    rw [hc,ha,ha,coeff_one]
    cases n <;> simp [pow_succ]
  have hs : mk S = mk B * (mk A * mk S * D) := by
    calc
      _ = (mk B * mk A * D) * mk S := by rw [he, one_mul]
      _ = _ := by ring
  rw [← coeff_mk r S,hs,coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  dsimp only
  rw [coeff_mk,hc,hb,hb]
  by_cases h : i=r
  · subst i; simp
  · rw [ite_eq_right h,ite_eq_right (show r-i ≠ 0 by omega),
      show q^(r-i) = q^(r-i-1)*q by rw [← pow_succ]; congr 1;omega]
    ring
end Mi

namespace Mi
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 1200000 in
lemma reidx (ψ : K → ℂ) (D X : Polynomial K) (n : ℕ) :
    let U := fun i => (M K i).filter fun a => IsCoprime a D
    (∑ i ∈ range (n+1), ((U i).card:ℂ) * (∑ b ∈ U (n-i), ∑ v ∈ (V K (n-i)).filter
      (fun v => IsCoprime v b), E ψ b (v*X))) =
      ∑ c ∈ U n, ∑ w ∈ V K n, E ψ c (w*X) := by
  intro U
  let T (i : ℕ) := U i ×ˢ ((U (n-i) ×ˢ V K (n-i)).filter (fun p => IsCoprime p.2 p.1))
  let F (p : K[X] × K[X] × K[X]) := E ψ p.2.1 (p.2.2*X)
  have tt (i : ℕ) : ((U i).card:ℂ) * (∑ b ∈ U (n-i), ∑ v ∈ (V K (n-i)).filter
      (fun v => IsCoprime v b), E ψ b (v*X)) = ∑ p ∈ T i, F p := by
    unfold T F
    rw [sum_product]
    simp only [sum_filter,sum_product,sum_const,nsmul_eq_mul]
  have ww (a b v : K[X]) (ha : a.Monic) (hb : b.Monic) :
      a*v ∈ V K (a*b).natDegree ↔ v ∈ V K b.natDegree := by
    rw [memV,memV,← degree_eq_natDegree (mul_ne_zero ha.ne_zero hb.ne_zero),
      ← degree_eq_natDegree hb.ne_zero,degree_mul,degree_mul]
    exact WithBot.add_lt_add_iff_left (by simp [ha.ne_zero])
  have mt (i : ℕ) (a b v : K[X]) :
      (⟨i,(a,b,v)⟩ : Σ _ : ℕ, K[X] × K[X] × K[X]) ∈ (range (n+1)).sigma T ↔
      i < n+1 ∧ ((a.Monic ∧ a.natDegree=i) ∧ IsCoprime a D) ∧
        ((((b.Monic ∧ b.natDegree=n-i) ∧ IsCoprime b D) ∧ v ∈ V K (n-i)) ∧ IsCoprime v b) := by
    simp only [mem_sigma,mem_range,T,U,mem_product,mem_filter,miff]
  simp_rw [tt]
  rw [← sum_sigma (range (n+1)) T (fun p => F p.2), ← sum_product' (U n) (V K n)]
  refine sum_bij (fun p _ => (p.2.1*p.2.2.1,p.2.1*p.2.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i,a,b,v⟩ hi
    obtain ⟨hin,⟨⟨ha,hda⟩,hca⟩,⟨⟨⟨⟨hb,hdb⟩,hcb⟩,hv⟩,_⟩⟩ := (mt i a b v).mp hi
    have hdeg : (a*b).natDegree = n := by rw [natDegree_mul ha.ne_zero hb.ne_zero]; omega
    refine mem_product.mpr ⟨mem_filter.mpr ⟨miff.mpr ⟨ha.mul hb,hdeg⟩,hca.mul_left hcb⟩,?_⟩
    change a*v ∈ V K n
    rw [← hdeg,ww a b v ha hb,hdb]
    exact hv
  · rintro ⟨i,a,b,v⟩ hi ⟨j,u,c,w⟩ hj h
    obtain ⟨_,⟨⟨ha,hda⟩,_⟩,⟨⟨⟨⟨hb,_⟩,_⟩,_⟩,hv⟩⟩ := (mt i a b v).mp hi
    obtain ⟨_,⟨⟨hu,hdu⟩,_⟩,⟨_,hw⟩⟩ := (mt j u c w).mp hj
    obtain ⟨rfl,rfl,rfl⟩ := Mi.unique a b v u c w ha hu hb (congrArg Prod.fst h)
      (congrArg Prod.snd h) hv hw
    rw [← hda,← hdu]
  · rintro ⟨c,w⟩ h
    obtain ⟨hc,hw⟩ := mem_product.mp h
    obtain ⟨hm,hcd⟩ := mem_filter.mp hc
    obtain ⟨hmo,hde⟩ := miff.mp hm
    obtain ⟨a,b,v,ha,hb,hab,hav,hv⟩ := Mi.factor c w hmo
    subst c
    subst w
    have hd := hde
    rw [natDegree_mul ha.ne_zero hb.ne_zero] at hd
    have hd' : b.natDegree=n-a.natDegree := by omega
    obtain ⟨h1,h2⟩ := IsCoprime.mul_left_iff.mp hcd
    refine ⟨⟨a.natDegree,a,b,v⟩,(mt ..).mpr ⟨by omega,⟨⟨ha,rfl⟩,h1⟩,⟨⟨⟨⟨hb,hd'⟩,h2⟩,?_⟩,hv⟩⟩,rfl⟩
    rw [← hd',← ww a b v ha hb,hde]
    exact hw
  · rintro ⟨i,a,b,v⟩ hi
    obtain ⟨_,⟨⟨ha,_⟩,_⟩,⟨⟨⟨⟨hb,_⟩,_⟩,_⟩,_⟩⟩ := (mt i a b v).mp hi
    change E ψ b (v*X) = E ψ (a*b) (a*v*X)
    rw [mul_assoc,liftE ψ a b _ ha hb]
end Mi

open Mi Finset in
theorem Conjectures.Goldbach.DswStepRamanujanRoughCoeff : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    ∀ (D X : Polynomial K) (r : ℕ), D ≠ 0 → X ≠ 0 → IsCoprime D X →
    let d := fun i : ℕ => ((M i).filter (fun F => F ∣ X)).card
    let B := fun i : ℕ => ((M i).filter (fun F => ∀ P : Polynomial K, Irreducible P → P ∣ F → P ∣ D)).card
    (∑ c ∈ (M r).filter (fun c => IsCoprime c D),
      ∑ w ∈ (V r).filter (fun w => IsCoprime w c), E c (w*X)) =
    ∑ i ∈ Finset.range (r+1), (q : ℂ)^(r-i) * (B i : ℂ) *
      ((d (r-i) : ℂ) - (if i = r then 0 else (d (r-i-1) : ℂ)))) := by
  classical
  intro K _ _ q V₀ M₀ ψ ha hn hne E₀ D X r _ _ h d B
  let U (i : ℕ) := (M K i).filter fun a => IsCoprime a D
  let S (i : ℕ) := ∑ b ∈ U i, ∑ v ∈ (V K i).filter (fun v => IsCoprime v b), E ψ b (v*X)
  exact Mi.conv (q:ℂ) (fun i => ((U i).card : ℂ)) (fun i => (B i:ℂ)) S
    (fun i => (d i : ℂ)) (Mi.cardConv D)
    (fun n => (Mi.reidx ψ D X n).trans (Mi.full ψ ha hn hne D X h n)) r
