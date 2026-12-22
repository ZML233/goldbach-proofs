import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part01Matrix
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

-- Monic
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} {f g : K[X]}

lemma mem_form : f ∈ monics K d ↔ ∃ u ∈ degreeLT K d, (X:K[X])^d + u = f := by
  let _ := Classical.decEq (K[X])
  unfold monics
  rw [mem_image]
  constructor
  · rintro ⟨x,_,rfl⟩
    refine ⟨_,((degreeLTEquiv K d).symm x).property,?_⟩
    unfold polynomial
    simp only [C_mul_X_pow_eq_monomial]
    rfl
  · rintro ⟨u,hu,rfl⟩
    let z : ↥(degreeLT K d) := ⟨u,hu⟩
    refine ⟨degreeLTEquiv K d z,mem_univ _,?_⟩
    unfold polynomial
    simp only [C_mul_X_pow_eq_monomial]
    exact congrArg ((X:K[X]) ^ d + ·) (congrArg Subtype.val ((degreeLTEquiv K d).symm_apply_apply z))

lemma mem_monics : f ∈ monics K d ↔ f.Monic ∧ f.natDegree = d := by
  rw [mem_form]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [mem_degreeLT] at hu
    have hm := monic_X_pow_add hu
    refine ⟨hm,?_⟩
    have hd := degree_add_eq_left_of_degree_lt (show u.degree < ((X:K[X])^d).degree by
      rwa [degree_X_pow])
    rw [degree_eq_natDegree hm.ne_zero,degree_X_pow] at hd
    exact_mod_cast hd
  · rintro ⟨hm,hd⟩
    refine ⟨f-X^d,mem_degreeLT.mpr ?_,by abel⟩
    have he : f.degree = ↑d := (degree_eq_natDegree hm.ne_zero).trans (by rw [hd])
    exact (degree_sub_lt_left (he.trans (degree_X_pow d).symm) hm.ne_zero
      (hm.trans (monic_X_pow d).symm)).trans_eq he

lemma monics_add (hg : g.natDegree < d) : f+g ∈ monics K d ↔ f ∈ monics K d := by
  have h : g ∈ degreeLT K d :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hg))
  rw [mem_form,mem_form]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨u-g,(degreeLT K d).sub_mem hu h,by rw [←add_sub_assoc,he,add_sub_cancel_right]⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u+g,(degreeLT K d).add_mem hu h,(add_assoc _ _ _).symm⟩

end
end ShiftFactor

-- Truncate
/-!
A positive truncation of the square of a Selberg sieve weight.
For a set of primes where 1/(1+w) is the local density, keeping
at most twice the total weight costs at most a factor of two.
-/
namespace ShiftFactor.Sieve
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*}

def support (I : Finset ι) (r : ℕ) := I.powerset.filter fun S => S.card ≤ r

def partialMass (I : Finset ι) (w : ι → ℝ) (r : ℕ) :=
  ∑ S ∈ support I r, ∏ i ∈ S, w i

lemma mass_expansion (I : Finset ι) (w : ι → ℝ) :
    (∑ S ∈ I.powerset, ∏ i ∈ S, w i) = ∏ i ∈ I, (w i + 1) := by
  rw [prod_add w (fun _ => 1)]
  simp

lemma prod_nonneg_sub {I S : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (hS : S ∈ I.powerset) : 0 ≤ ∏ i ∈ S, w i :=
  prod_nonneg fun i hi => hw i (mem_powerset.mp hS hi)

lemma mass_first (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) :
    ∑ S ∈ I.powerset, (S.card : ℝ) * ∏ i ∈ S, w i ≤
    (∑ i ∈ I, w i) * ∏ i ∈ I, (w i + 1) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I hx ih =>
    have hxw := hw x (mem_insert_self x I)
    have hw' : ∀ i ∈ I, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
    specialize ih hw'
    have hp : 0 ≤ ∏ i ∈ I, (w i+1) := prod_nonneg fun i hi => by linarith [hw' i hi]
    have he :
        ∑ S ∈ I.powerset, (↑(insert x S : Finset ι).card : ℝ)*(∏ i ∈ insert x S, w i) =
        w x * (∑ S ∈ I.powerset, (S.card:ℝ)*∏ i ∈ S, w i) + w x*∏ i ∈ I, (w i + 1) := by
      rw [←mass_expansion,mul_sum,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun S hS => ?_
      have hxs : x ∉ S := fun hh => hx (mem_powerset.mp hS hh)
      rw [prod_insert hxs,card_insert_of_notMem hxs,Nat.cast_succ]
      ring
    rw [sum_powerset_insert hx,he,sum_insert hx,prod_insert hx]
    linarith only [ih,mul_le_mul_of_nonneg_left ih hxw,mul_nonneg (sq_nonneg (w x)) hp]

lemma mass_trunc (I : Finset ι) (w : ι → ℝ) (r : ℕ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hr : 2 * ∑ i ∈ I, w i ≤ (r:ℝ)) :
    ∏ i ∈ I, (w i+1) ≤ 2 * partialMass I w r := by
  let M : ℝ := ∏ i ∈ I, (w i+1)
  have hM : 0 ≤ M := prod_nonneg fun i hi => by linarith [hw i hi]
  have hl : (r+1:ℝ)*M ≤ (r+1:ℝ)*partialMass I w r +
      (∑ S ∈ I.powerset, (S.card:ℝ)*∏ i ∈ S, w i) := by
    unfold partialMass support M
    rw [←mass_expansion,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun S hs => ?_
    have h := prod_nonneg_sub hw hs
    by_cases hS : S.card ≤ r
    · rw [ite_eq_left hS]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right hS,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_of_not_ge hS) h
  have h1 : 2*(∑ i ∈ I, w i)*M ≤ (r+1:ℝ)*M :=
    mul_le_mul_of_nonneg_right (by linarith) hM
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<r+1)
  change (r+1:ℝ)*M ≤ _
  have h2 : _ ≤ (∑ i ∈ I, w i)*M := mass_first I w hw
  linarith only [hl,h1,h2]

end
end ShiftFactor.Sieve

-- Sieve
namespace ShiftFactor.Sieve
open Finset
open scoped Classical
noncomputable section
variable {ι Ω : Type*}

def component (Z : ι → Ω → ℝ) (S : Finset ι) (x : Ω) := ∏ i ∈ S, Z i x

def test (I : Finset ι) (Z : ι → Ω → ℝ) (r : ℕ) (x : Ω) :=
  ∑ S ∈ support I r, component Z S x

def Moments (X : Finset Ω) (I : Finset ι) (r : ℕ) (Z : ι → Ω → ℝ) (w : ι → ℝ) :=
  ∀ S ∈ support I r, ∀ T ∈ support I r,
    (∑ x ∈ X, component Z S x * component Z T x) =
      if S = T then X.card * ∏ i ∈ S, w i else 0

lemma test_second {X : Finset Ω} {I : Finset ι} {r : ℕ} {Z : ι → Ω → ℝ} {w : ι → ℝ}
    (hm : Moments X I r Z w) :
    ∑ x ∈ X, (test I Z r x)^2 = X.card * partialMass I w r := by
  unfold test partialMass
  simp only [sq,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_comm]
  calc
    _ = ∑ T ∈ support I r, if S = T then X.card * ∏ i ∈ S, w i else 0 :=
      sum_congr rfl fun T hT => hm S hS T hT
    _ = _ := by simp [hS]

lemma test_on_clear {I : Finset ι} {Z : ι → Ω → ℝ} {w : ι → ℝ} {x : Ω}
    (r : ℕ) (hx : ∀ i ∈ I, Z i x = w i) : test I Z r x = partialMass I w r := by
  refine sum_congr rfl fun S hS => prod_congr rfl fun i hi => hx i ?_
  exact mem_powerset.mp (mem_filter.mp hS).1 hi

theorem sieve {X Y : Finset Ω} {I : Finset ι} {r : ℕ} {Z : ι → Ω → ℝ} {w : ι → ℝ}
    (hm : Moments X I r Z w) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hr : 2 * ∑ i ∈ I, w i ≤ (r:ℝ))
    (hy : Y ⊆ X) (hY : ∀ x ∈ Y, ∀ i ∈ I, Z i x = w i) :
    (Y.card:ℝ) * ∏ i ∈ I, (w i+1) ≤ 2*X.card := by
  have h1 : (Y.card:ℝ) * partialMass I w r ^ 2 ≤ X.card * partialMass I w r := by
    rw [←test_second hm]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hy
      (f:=fun x => test I Z r x ^ 2) fun _ _ _ => sq_nonneg _)
    have he : (∑ x ∈ Y, test I Z r x ^ 2) = ∑ _x ∈ Y, partialMass I w r ^ 2 :=
      sum_congr rfl fun x hx => by rw [test_on_clear r (hY x hx)]
    rw [he,sum_const,nsmul_eq_mul]
  have ht := mass_trunc I w r hw hr
  have hp : 0 < ∏ i ∈ I, (w i+1) := prod_pos fun i hi => by linarith [hw i hi]
  have hp' : 0 < partialMass I w r := by linarith
  rw [sq,←mul_assoc] at h1
  have hl := le_of_mul_le_mul_right h1 hp'
  calc
    _ ≤ (Y.card:ℝ) * (2*partialMass I w r) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 2*((Y.card:ℝ) * partialMass I w r) := by ring
    _ ≤ _ := by gcongr

end
end ShiftFactor.Sieve

-- Independent
namespace ShiftFactor.Sieve
open Finset
open scoped Classical
noncomputable section
variable {ι Ω : Type*} {X : Finset Ω} {I : Finset ι} {r : ℕ} {Z : ι → Ω → ℝ} {w : ι → ℝ}

def Independent (X : Finset Ω) (I : Finset ι) (r : ℕ) (Z : ι → Ω → ℝ) (w : ι → ℝ) :=
  ∀ i ∈ I, ∀ S ∈ support I r, ∀ T ∈ support I r, i ∉ S → i ∉ T →
    (∑ x ∈ X, Z i x * (component Z S x * component Z T x)) = 0 ∧
    (∑ x ∈ X, (Z i x*Z i x) * (component Z S x * component Z T x)) =
      w i * ∑ x ∈ X, component Z S x * component Z T x

lemma mem_support {S : Finset ι} : S ∈ support I r ↔ S ⊆ I ∧ S.card ≤ r := by
  simp [support]

lemma support_subset {S T : Finset ι} (hs : S ∈ support I r) (ht : T ⊆ S) : T ∈ support I r :=
  mem_support.mpr ⟨Subset.trans ht (mem_support.mp hs).1,
    (card_le_card ht).trans (mem_support.mp hs).2⟩

lemma zero_mean (hi : Independent X I r Z w) {S : Finset ι}
    (hs : S ∈ support I r) (hne : S.Nonempty) :
    (∑ x ∈ X, component Z S x) = 0 := by
  obtain ⟨i,hiS⟩ := hne
  have hh := (hi i ((mem_support.mp hs).1 hiS) (S.erase i) (support_subset hs (erase_subset i S))
    ∅ (mem_support.mpr (by simp)) (notMem_erase _ _) (notMem_empty _)).1
  rw [←insert_erase hiS]
  simpa only [component,prod_insert (notMem_erase _ _),prod_empty,mul_one] using hh

theorem Independent.moments (hi : Independent X I r Z w) : Moments X I r Z w := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ T ht
    by_cases hT : ∅ = T
    · subst T; simp [component]
    rw [ite_eq_right hT]
    have he : T.Nonempty := nonempty_iff_ne_empty.mpr (Ne.symm hT)
    simpa [component] using zero_mean hi ht he
  | @insert i S his ih =>
    intro hs T ht
    have hiI := (mem_support.mp hs).1 (mem_insert_self i S)
    have hs' := support_subset hs (subset_insert i S)
    by_cases hit : i ∈ T
    · let U := T.erase i
      have hu : U ∈ support I r := support_subset ht (erase_subset i T)
      have hiu : i ∉ U := notMem_erase _ _
      have hT : T = insert i U := (insert_erase hit).symm
      have h0 : insert i S = T ↔ S = U := by
        rw [hT]
        constructor
        · intro he
          simpa [his,hiu] using congrArg (fun V : Finset ι => V.erase i) he
        · exact congrArg (insert i)
      have hh := (hi i hiI S hs' U hu his hiu).2
      rw [ih hs' U hu] at hh
      have hc : (∑ x ∈ X, component Z (insert i S) x * component Z T x) =
          ∑ x ∈ X, (Z i x*Z i x) * (component Z S x * component Z U x) := by
        rw [hT]
        refine sum_congr rfl fun x _ => ?_
        unfold component
        rw [prod_insert his,prod_insert hiu]
        ring
      rw [hc,hh,prod_insert his]
      by_cases he : S = U
      · rw [ite_eq_left he,ite_eq_left (h0.mpr he)]
        ring
      rw [ite_eq_right he,ite_eq_right (mt h0.mp he),mul_zero]
    have hn : insert i S ≠ T := fun he => hit (he ▸ mem_insert_self i S)
    rw [ite_eq_right hn]
    have hh := (hi i hiI S hs' T ht his hit).1
    simpa only [component,prod_insert his,mul_assoc] using hh

end
end ShiftFactor.Sieve

-- Orbit
namespace ShiftFactor.Sieve
open Finset
open scoped Classical
noncomputable section

variable {ι Ω E : Type*} [AddGroup E] [Fintype E]

def Mobile (X : Finset Ω) (lab : Ω → E) (v : Ω → ℝ) :=
  ∀ t : E, ∃ e : Equiv.Perm Ω, (∀ x, x ∈ X ↔ e x ∈ X) ∧
    (∀ x, lab (e x) = lab x + t) ∧ (∀ x, v (e x) = v x)

lemma Mobile.average {X : Finset Ω} {lab : Ω → E} {v : Ω → ℝ}
    (hm : Mobile X lab v) {U : E → ℝ} {m : ℝ} (hu : ∑ y, U y = (Fintype.card E:ℝ) * m) :
    ∑ x ∈ X, U (lab x) * v x = m * ∑ x ∈ X, v x := by
  have hc : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have ht (t : E) : ∑ x ∈ X, U (lab x) * v x = ∑ x ∈ X, U (lab x + t) * v x := by
    obtain ⟨e,he,h1,h2⟩ := hm t
    symm
    exact sum_equiv e he fun x _ => by rw [h1,h2]
  apply mul_left_cancel₀ hc.ne'
  calc
    _ = ∑ t : E, ∑ x ∈ X, U (lab x + t) * v x := by
      simp_rw [←ht]
      simp
    _ = _ := by
      rw [sum_comm,←mul_assoc,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [←sum_mul,←hu]
      exact congrArg (· * v x) (Fintype.sum_equiv (Equiv.addLeft (lab x))
        (fun t => U (lab x + t)) U (fun _ => rfl))

def whiten (w : ℝ) (p : Prop) : ℝ := if p then w else -1

omit [AddGroup E] in
lemma whiten_mean {A : E → Prop} [DecidablePred A] {w : ℝ}
    (hw : ((univ.filter A).card:ℝ) * (w + 1) = Fintype.card E) :
    ∑ y, whiten w (A y) = (Fintype.card E:ℝ)*0 := by
  calc
    _ = ∑ y : E, ((if A y then w+1 else 0)-1) :=
      sum_congr rfl fun y _ => by by_cases hy : A y <;> simp [whiten,hy]
    _ = _ := by rw [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,hw];simp

omit [AddGroup E] in
lemma whiten_second {A : E → Prop} [DecidablePred A] {w : ℝ}
    (hw : ((univ.filter A).card:ℝ) * (w + 1) = Fintype.card E) :
    ∑ y, whiten w (A y) * whiten w (A y) = (Fintype.card E:ℝ)*w := by
  calc
    _ = ∑ y : E, ((w-1)*whiten w (A y) + w) := by
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : A y <;> simp [whiten,hy]
      ring
    _ = _ := by rw [sum_add_distrib,←mul_sum,whiten_mean hw];simp

end
end ShiftFactor.Sieve

-- Local
namespace ShiftFactor
open Finset Sieve
open scoped Classical
noncomputable section

abbrev Quad (E : Type) := (E × E) × (E × E)

namespace Local
variable {E : Type} [Field E]

def allow (t : E) (z : Quad E) :=
  z.1.1 = 0 ∨ z.1.2 = 0 ∨ z.1.1 = z.1.2 ∨
    (z.2.1 ∉ ({t/z.1.1,t/z.1.2} : Finset E) ∧ z.2.2 ∉ ({t/z.1.1,t/z.1.2} : Finset E))

lemma allow_of_avoid {t : E} {z : Quad E}
    (h₁ : z.1.1 * z.2.1 ≠ t) (h₂ : z.1.1 * z.2.2 ≠ t)
    (h₃ : z.1.2 * z.2.1 ≠ t) (h₄ : z.1.2 * z.2.2 ≠ t) : allow t z := by
  by_cases h : z.1.1 = 0
  · exact Or.inl h
  by_cases k : z.1.2 = 0
  · exact Or.inr (Or.inl k)
  have aux (x y : E) (hx : x ≠ 0) (hh : x*y ≠ t) : y ≠ t/x :=
    fun he => hh (by rw [he,mul_div_cancel₀ _ hx])
  exact Or.inr (Or.inr (Or.inr (by simp [aux _ _ h h₁,aux _ _ h h₂,aux _ _ k h₃,aux _ _ k h₄])))

variable [Fintype E]

def slice (t a b : E) := univ.filter fun p : E × E => allow t ((a,b),p)

lemma slice_triv (t a b : E) (h : a = 0 ∨ b = 0 ∨ a = b) :
    (slice t a b).card = (Fintype.card E)^2 := by
  have he : slice t a b = univ := by
    apply filter_true_of_mem
    intro p _
    rcases h with ha|hb|he
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr (Or.inl he))
  rw [he,card_univ,Fintype.card_prod,sq]

lemma slice_good {t a b : E} (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (slice t a b).card = (Fintype.card E-2)^2 := by
  let R : Finset E := {t/a,t/b}
  have hd : t/a ≠ t/b := fun he => hab (by
    simpa [ha,hb,ht] using congrArg (fun u => t/u) he)
  have hc : R.card = 2 := by simp [R,hd]
  have he : slice t a b = (univ \ R) ×ˢ (univ \ R) := by
    ext p
    simp [slice,allow,ha,hb,hab,R]
  rw [he,card_product,card_sdiff_of_subset (subset_univ _),hc,card_univ,sq]

def survivors (t : E) := univ.filter (allow t)

lemma count (t : E) :
    (survivors t).card = ∑ a : E, ∑ b : E, (slice t a b).card := by
  simp only [survivors,slice,card_filter,Fintype.sum_prod_type]

end Local
end
end ShiftFactor
