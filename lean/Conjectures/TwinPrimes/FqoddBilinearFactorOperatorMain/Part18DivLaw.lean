import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part17Extract
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part16Uniform
-- SPDX-License-Identifier: Apache-2.0

-- DivLaw
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {X : Type} {S : Finset X} {F : X → K[X]} {Y : ℝ} {n j k : ℕ} {A D : K[X]}

def longEnough (n k d : ℕ) := n + d*2^k ≤ n*2^k

structure DivLaw (S : Finset X) (F : X → K[X]) (Y : ℝ) (n k : ℕ) : Prop where
  mem : ∀ x ∈ S, F x ∈ monics K n
  count : ∀ D : K[X], D.Monic → longEnough n k D.natDegree →
    ((S.filter (fun x => D ∣ F x)).card:ℝ) ≤ Y / normP D

lemma longEnough.le {d : ℕ} (h : longEnough n k d) : d ≤ n := by
  unfold longEnough at h
  exact le_of_mul_le_mul_right (by omega : d*2^k ≤ n*2^k) (by positivity)

lemma longEnough.double {d e : ℕ} (he : e ≤ n/2) (h : longEnough (n-e) k d) :
    longEnough n (k+1) (e+d) := by
  unfold longEnough at *
  rw [Nat.sub_mul] at h
  have ht := Nat.mul_le_mul_right (2^k) (by omega : e ≤ n)
  rw [pow_succ,←mul_assoc,←mul_assoc,add_mul]
  omega

lemma DivLaw.size (h : DivLaw S F Y n k) : (S.card:ℝ) ≤ Y := by
  have hv := h.count 1 monic_one (by
    simp only [longEnough,natDegree_one,zero_mul,add_zero]
    exact Nat.le_mul_of_pos_right _ (by positivity))
  simpa [normP] using hv

lemma DivLaw.pos (h : DivLaw S F Y n k) : 0 ≤ Y := (Nat.cast_nonneg _).trans h.size

omit [DecidableEq K] in
lemma normP_product (ha : A ≠ 0) (hd : D ≠ 0) : normP (A*D) = normP A * normP D := by
  rw [normP,normP,normP,natDegree_mul ha hd,pow_add]

lemma DivLaw.reduce (h : DivLaw S F Y n (k+1)) (ha : A ∈ upto K (n/2)) :
    DivLaw (S.filter (fun x => A ∣ F x)) (fun x => F x/A) (Y/normP A) (n-A.natDegree) k := by
  obtain ⟨hm,hl⟩ := mem_upto.mp ha
  constructor
  · intro x hx
    obtain ⟨hs,hd⟩ := mem_filter.mp hx
    obtain ⟨hf,hn⟩ := mem_monics.mp (h.mem x hs)
    obtain ⟨hg,hj,_⟩ := quotient_monic hf hm hd
    exact mem_monics.mpr ⟨hg,by omega⟩
  intro D hd hh
  have hv := h.count (A*D) (hm.mul hd) (by rw [natDegree_mul hm.ne_zero hd.ne_zero]
                                           exact longEnough.double hl hh)
  rw [normP_product hm.ne_zero hd.ne_zero,div_mul_eq_div_div] at hv
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hv
  intro x hx
  obtain ⟨hs,hx⟩ := mem_filter.mp hx
  obtain ⟨hs,ha⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs,(mul_dvd_mul_left A hx).trans
    (dvd_of_eq (EuclideanDomain.mul_div_cancel' hm.ne_zero ha))⟩

lemma monics_law (K : Type) [Field K] [Fintype K] [DecidableEq K] (n k : ℕ) :
    DivLaw (monics K n) id ((Fintype.card K:ℝ)^n) n k := by
  refine ⟨fun _ h => h,fun D hd hl => ?_⟩
  change (((monics K n).filter (D ∣ ·)).card:ℝ) ≤ _
  rw [count_multiple hd hl.le,Nat.cast_pow,normP,le_div_iff₀ (by positivity),←pow_add,
    Nat.sub_add_cancel hl.le]

end
end ShiftFactor

-- Moment
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

def divCost (k n : ℕ) : ℝ := (2*((n:ℝ)+1))^(2^k-1)

lemma divCost_pos (k n : ℕ) : 0 ≤ divCost k n := by unfold divCost;positivity

lemma divCost_mono (k : ℕ) {n m : ℕ} (h : n ≤ m) : divCost k n ≤ divCost k m := by
  unfold divCost
  gcongr

lemma divCost_step (k n : ℕ) : divCost (k+1) n = 2*((n:ℝ)+1)*divCost k n^2 := by
  have ht : 0 < (2:ℕ)^k := by positivity
  unfold divCost
  rw [show 2^(k+1)-1 = (2^k-1)*2+1 by rw [pow_succ];omega,pow_succ',pow_mul]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {X : Type} {S : Finset X} {F : X → K[X]} {Y : ℝ} {n k : ℕ}

def Moment (K : Type) [Field K] [Fintype K] [DecidableEq K] (k : ℕ) :=
  ∀ {X : Type} {S : Finset X} {F : X → K[X]} {Y : ℝ} {n : ℕ}, DivLaw S F Y n k →
    ∑ x ∈ S, tau (F x)^k ≤ Y * divCost k n

lemma Moment.mass (h : Moment K k) (n : ℕ) :
    ∑ A ∈ upto K n, tau A^k / normP A ≤ ((n:ℝ)+1)*divCost k n := by
  rw [upto,sum_biUnion]
  · calc
      _ ≤ ∑ _i ∈ range (n+1), divCost k n := by
        refine sum_le_sum fun i hi => ?_
        have h1 := h (monics_law K i k)
        refine le_trans ?_ (divCost_mono k (Nat.le_of_lt_succ (mem_range.mp hi)))
        have he (A) (ha : A ∈ monics K i) : tau A^k/normP A = tau A^k/(Fintype.card K:ℝ)^i := by
          rw [normP,(mem_monics.mp ha).2]
        rw [sum_congr rfl he,←sum_div,div_le_iff₀ (by positivity),mul_comm]
        exact h1
      _ = _ := by simp
  exact fun i _ j _ hn => disjoint_left.mpr fun A hi hj => hn
    ((mem_monics.mp hi).2.symm.trans (mem_monics.mp hj).2)

lemma sum_hyperbola (h : DivLaw S F Y n (k+1)) :
    ∑ x ∈ S, tau (F x)^(k+1) ≤
      2 * ∑ A ∈ upto K (n/2), tau A^k * ∑ x ∈ S.filter (fun x => A ∣ F x), tau (F x/A)^k := by
  refine (sum_le_sum fun x hx => divisor_step (h.mem x hx) k).trans_eq ?_
  simp only [smallDivs,sum_filter,←mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun A _ => by rw [mul_sum];exact sum_congr rfl fun _ _ => by split <;> simp

lemma Moment.step (h : Moment K k) (hs : DivLaw S F Y n (k+1)) :
    ∑ x ∈ S, tau (F x)^(k+1) ≤ Y * divCost (k+1) n := by
  refine (sum_hyperbola hs).trans ?_
  have hy := hs.pos
  have hd := divCost_pos k n
  calc
    _ ≤ 2 * ∑ A ∈ upto K (n/2), Y*divCost k n*(tau A^k/normP A) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun A ha => ?_) (by norm_num)
      have hu := (h (hs.reduce ha)).trans (mul_le_mul_of_nonneg_left
        (divCost_mono _ (Nat.sub_le _ _)) (by unfold normP;positivity))
      exact (mul_le_mul_of_nonneg_left hu (pow_nonneg (tau_pos _) k)).trans_eq (by ring)
    _ ≤ 2*(Y*divCost k n*(((n:ℝ)+1)*divCost k n)) := by
      rw [←mul_sum]
      have he := (h.mass (n/2)).trans (mul_le_mul
        (show ((n/2:ℕ):ℝ)+1 ≤ (n:ℝ)+1 by gcongr;exact Nat.div_le_self _ _) (divCost_mono _ (Nat.div_le_self _ _))
        (divCost_pos _ _) (by positivity))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by norm_num)
    _ = _ := by rw [divCost_step];ring

theorem moments (K : Type) [Field K] [Fintype K] [DecidableEq K] (k : ℕ) : Moment K k := by
  induction k with
  | zero =>
    intro X S F Y n h
    simpa [divCost] using h.size
  | succ k ih => exact fun h => ih.step h

end
end ShiftFactor

-- ProgressionLaw
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {X : Type} {S : Finset X} {F : X → K[X]} {Y : ℝ} {n k : ℕ} {A D : K[X]}

lemma injected_count (hd : D ≠ 0) (hs : ∀ x ∈ S, F x ∈ monics K n) (hi : Set.InjOn F S)
    (he : ∀ x ∈ S, ∀ z ∈ S, D ∣ F x-F z) :
    S.card ≤ Fintype.card K^(n-D.natDegree) := by
  rw [←card_image_of_injOn hi]
  refine class_bound_count hd (image_subset_iff.mpr hs) ?_
  intro P hp Q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
  exact he x hx z hz

structure Progression (S : Finset X) (F : X → K[X]) (A : K[X]) (n : ℕ) : Prop where
  nonzero : A ≠ 0
  mem : ∀ x ∈ S, F x ∈ monics K n
  inj : Set.InjOn F S
  unit : ∀ x ∈ S, IsCoprime A (F x)
  same : ∀ x ∈ S, ∀ y ∈ S, A ∣ F x - F y

lemma Progression.count (h : Progression S F A n) (hd : D ≠ 0)
    (hl : A.natDegree + D.natDegree ≤ n) :
    ((S.filter (fun x => D ∣ F x)).card:ℝ) ≤
      ((Fintype.card K:ℝ)^n / normP A) / normP D := by
  have hs (x) (hx : x ∈ S.filter (fun z => D ∣ F z)) := (mem_filter.mp hx).1
  have he : (S.filter (fun x => D ∣ F x)).card ≤ Fintype.card K^(n-(A*D).natDegree) := by
    refine injected_count (mul_ne_zero h.nonzero hd) (fun x hx => h.mem x (hs x hx))
      (h.inj.mono (filter_subset _ _)) ?_
    intro x hx y hy
    have hc := (h.unit x (hs x hx)).of_isCoprime_of_dvd_right (mem_filter.mp hx).2
    exact hc.mul_dvd (h.same _ (hs x hx) _ (hs y hy))
      (dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  rw [natDegree_mul h.nonzero hd] at he
  refine (by exact_mod_cast he : _ ≤ (Fintype.card K:ℝ)^(n-(A.natDegree+D.natDegree))).trans ?_
  rw [div_div,normP,normP,le_div_iff₀ (by positivity),←pow_add,←pow_add,Nat.sub_add_cancel hl]

lemma Progression.law (h : Progression S F A n) (hl : A.natDegree * 2^k ≤ n) :
    DivLaw S F ((Fintype.card K:ℝ)^n / normP A) n k := by
  refine ⟨h.mem,fun D hd he => h.count hd.ne_zero ?_⟩
  refine le_of_mul_le_mul_right ?_ (show 0 < (2:ℕ)^k by positivity)
  rw [add_mul]
  exact (Nat.add_le_add_right hl _).trans he

lemma Progression.moment (h : Progression S F A n) (hl : A.natDegree * 2^k ≤ n) :
    ∑ x ∈ S, tau (F x)^k ≤ (Fintype.card K:ℝ)^n / normP A * divCost k n :=
  moments K k (h.law hl)

end
end ShiftFactor

-- Recover
namespace ShiftFactor.Batch
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)
  {A L L' : K[X]} {x : Point K}

def decode (A L : K[X]) := (C b.s⁻¹*(A*L-b.h))/b.D
def layer (A L : K[X]) := b.X.filter fun x => A*L=output b.s b.h b.D x
def live (A : K[X]) := b.T.filter fun L => (b.layer A L).Nonempty
def mult (A L : K[X]) := ((b.layer A L).card : ℝ)

lemma mem_layer : x ∈ b.layer A L ↔ x ∈ b.X ∧ A*L=output b.s b.h b.D x := mem_filter

lemma mem_live : L ∈ b.live A ↔ L ∈ b.T ∧ ∃ x ∈ b.X, A*L=output b.s b.h b.D x := by
  simp only [live,mem_filter,Finset.Nonempty,mem_layer]

lemma decode_eq (e : A*L=output b.s b.h b.D x) : b.decode A L = x.1*x.2 := by
  rw [decode,e,output,shifted,add_sub_cancel_right,←mul_assoc,←map_mul,inv_mul_cancel₀ b.sign_ne,
    map_one,one_mul,mul_assoc,mul_div_cancel_left₀ _ b.profile.factor.ne_zero]

lemma recover (hx : L ∈ b.live A) : A*L=C b.s*(b.D*b.decode A L)+b.h := by
  obtain ⟨_,x,_,he⟩ := (b.mem_live.mp hx)
  rw [b.decode_eq he,he,output,shifted,mul_assoc b.D]

lemma decode_mem (hx : L ∈ b.live A) : b.decode A L ∈ monics K (b.a+b.j) := by
  obtain ⟨_,x,hx,he⟩ := b.mem_live.mp hx
  obtain ⟨hm,hf⟩ := mem_product.mp hx
  rw [b.decode_eq he]
  exact mon_product hm hf rfl

lemma decode_shift (hx : L ∈ b.live A) : A ∣ b.D*b.decode A L-b.H :=
  (affine_dvd b.sign_ne).mp ⟨L,(b.recover hx).symm⟩

lemma decode_unit (ha : A ∈ b.S) (hx : L ∈ b.live A) :
    IsCoprime A b.D ∧ IsCoprime A (b.decode A L) := by
  have hd := b.decode_shift hx
  have he : A ∣ (b.D*b.decode A L)*1-b.H := by rwa [mul_one]
  exact IsCoprime.mul_right_iff.mp (coprime_of_shift (b.mem_pick ha).2 he)

lemma decode_progression (ha : A ∈ b.S) :
    Progression (b.live A) (b.decode A) A (b.a+b.j) := by
  have hn := (mem_monics.mp (b.mem_pick ha).1).1.ne_zero
  refine ⟨hn,fun _ hL => b.decode_mem hL,?_,fun _ hl => (b.decode_unit ha hl).2,?_⟩
  · intro L hL R hR he
    apply mul_left_cancel₀ hn
    rw [b.recover hL,b.recover hR,he]
  intro L hL R hR
  apply (b.decode_unit ha hL).1.dvd_of_dvd_mul_left
  rw [mul_sub,←sub_sub_sub_cancel_right _ _ b.H]
  exact dvd_sub (b.decode_shift hL) (b.decode_shift hR)

lemma mult_le (A L : K[X]) : b.mult A L ≤ tau (b.decode A L) := by
  unfold mult tau
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_product.mp (b.mem_layer.mp hx).1
    rw [b.decode_eq (b.mem_layer.mp hx).2]
    have hm' := (mem_monics.mp hm).1
    exact (mem_divs (mul_ne_zero hm'.ne_zero (mem_monics.mp hf).1.ne_zero)).mpr
      ⟨hm',dvd_mul_right ..⟩
  · intro x hx z hz he
    have hn := (mem_monics.mp (mem_product.mp (b.mem_layer.mp hx).1).1).1.ne_zero
    have ht := (b.decode_eq (b.mem_layer.mp hx).2).symm.trans (b.decode_eq (b.mem_layer.mp hz).2)
    rw [←he] at ht
    exact Prod.ext he (mul_left_cancel₀ hn ht)

end
end ShiftFactor.Batch

-- FiberCost
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

lemma mixed_four {m n r : ℝ} : 2*r*(m*n) ≤ r^2 + (m^4+n^4)/2 := by
  nlinarith only [sq_nonneg (r-m*n),sq_nonneg (m^2-n^2)]

lemma mixed_two {m n : ℝ} : 2*(m*n) ≤ m^2+n^2 := by nlinarith [sq_nonneg (m-n)]

lemma sum_four {X : Type} {S T : Finset X} {m n : X → ℝ} {r R : ℝ}
    (hs : S ⊆ T) (hc : r^2*S.card ≤ R)
    (hm : ∑ i ∈ T, m i^4 ≤ R) (hn : ∑ i ∈ T, n i^4 ≤ R) :
    r*∑ i ∈ S, m i*n i ≤ R := by
  have h1 := (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun i => m i^4) (fun _ _ _ => by positivity)).trans hm
  have h2 := (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun i => n i^4) (fun _ _ _ => by positivity)).trans hn
  have h := sum_le_sum (s:=S) fun i _ => mixed_four (r:=r) (m:=m i) (n:=n i)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div,sum_add_distrib] at h
  linarith

lemma sum_two {X : Type} {T : Finset X} {m n : X → ℝ} {R : ℝ}
    (hm : ∑ i ∈ T, m i^2 ≤ R) (hn : ∑ i ∈ T, n i^2 ≤ R) :
    ∑ i ∈ T, m i*n i ≤ R := by
  have h := sum_le_sum (s:=T) fun i _ => mixed_two (m:=m i) (n:=n i)
  rw [←mul_sum,sum_add_distrib] at h
  linarith

namespace Batch
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n k : ℕ} (b : Batch r c n)
  {A B L P : K[X]}

def volume := (Fintype.card K:ℝ)^(b.a+b.j)/(Fintype.card K:ℝ)^b.y

lemma pick_degree (ha : A ∈ b.S) : A.natDegree = b.y := (mem_monics.mp (b.mem_pick ha).1).2
lemma pick_ne (ha : A ∈ b.S) : A ≠ 0 := (mem_monics.mp (b.mem_pick ha).1).1.ne_zero

lemma mult_pos (A L : K[X]) : 0 ≤ b.mult A L := Nat.cast_nonneg _

lemma mult_moment (ha : A ∈ b.S) (hk : k ≠ 0) (hy : b.y*2^k ≤ b.a+b.j) :
    ∑ L ∈ b.T, b.mult A L ^ k ≤ b.volume*divCost k n := by
  have hs : ∑ L ∈ b.live A, b.mult A L^k = ∑ L ∈ b.T, b.mult A L^k := by
    refine sum_subset (filter_subset _ _) fun L hl hn => ?_
    have h0 : b.layer A L = ∅ :=
      not_nonempty_iff_eq_empty.mp fun he => hn (mem_filter.mpr ⟨hl,he⟩)
    rw [mult,h0,card_empty,Nat.cast_zero,zero_pow hk]
  rw [←hs]
  have he := (b.decode_progression ha).moment (k:=k) (by rw [b.pick_degree ha];exact hy)
  rw [normP,b.pick_degree ha] at he
  refine (sum_le_sum fun L _ => pow_le_pow_left₀ (b.mult_pos A L) (b.mult_le A L) k).trans
    (he.trans (mul_le_mul_of_nonneg_left (divCost_mono _ ?_) (by positivity)))
  have := b.profile.sizes
  omega

lemma rare_progression (ha : A ∈ b.S) (hp : P ≠ 0) (hl : b.y + P.natDegree ≤ b.a + b.j) :
    (((b.live A).filter (fun L => P ∣ b.decode A L)).card:ℝ) ≤ b.volume/normP P := by
  have he := (b.decode_progression ha).count hp (by rw [b.pick_degree ha];exact hl)
  rw [normP,b.pick_degree ha] at he
  exact he

end Batch
end
end ShiftFactor

-- CrossPrime
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {A B D F G H : K[X]}

def cleanPair (x z : Point K) := IsCoprime x.1 z.2 ∧ IsCoprime z.1 x.2

lemma prime_obstruction (hf : F ≠ 0) (hn : ¬IsCoprime F G) :
    ∃ P, primeP P ∧ P ∣ F ∧ P ∣ G := by
  by_contra! hh
  exact hn (coprime_by_prime hf hh)

lemma prime_shift_diff {P : K[X]} (hp : primeP P)
    (he : B*F-A*G=H*(B-A)) (hf : P ∣ F) (hg : P ∣ G) (hn : ¬ P ∣ H) :
    P ∣ B-A := by
  have hd : P ∣ H*(B-A) := he ▸ dvd_sub (dvd_mul_of_dvd_right hf B) (dvd_mul_of_dvd_right hg A)
  exact (hp.2.prime.dvd_or_dvd hd).resolve_left hn

namespace Batch
variable [Fintype K] [DecidableEq K] {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
  (b : Batch r c n) {x z : Point K} {L P : K[X]}

lemma left_monic (hx : x ∈ b.X) : x.1.Monic :=
  (mem_monics.mp (mem_product.mp hx).1).1

lemma right_monic (hx : x ∈ b.X) : x.2.Monic :=
  (mem_monics.mp (mem_product.mp hx).2).1

lemma rough_right (hx : fee b.α b.β x ≠ 0) : Rough (avoided r n b.s b.h) x.2 :=
  b.profile.support _ (right_ne_zero_of_mul hx)

lemma cross_eq (hx : x ∈ b.layer A L) (hz : z ∈ b.layer B L) :
    B*input b.D x-A*input b.D z=b.H*(B-A) := by
  have h1 := (b.mem_layer.mp hx).2
  have h2 := (b.mem_layer.mp hz).2
  unfold output shifted at h1 h2
  rw [←affine b.sign_ne] at h1 h2
  apply mul_left_cancel₀ (C_ne_zero.mpr b.sign_ne)
  unfold input H
  linear_combination -B*h1 + A*h2

lemma obstruction (hx : x ∈ b.X) (hz : z ∈ b.X)
    (h1 : fee b.α b.β x ≠ 0) (h2 : fee b.α b.β z ≠ 0) (hn : ¬cleanPair x z) :
    ∃ P, primeP P ∧ P ∣ x.1*x.2 ∧ P ∣ z.1*z.2 ∧ ¬P ∣ b.H ∧ r.barrier (r.order n) < P.natDegree := by
  have hp {P : K[X]} (hP : primeP P) {x : Point K} (h : fee b.α b.β x ≠ 0) (hd : P ∣ x.2) :
      (¬P ∣ b.H) ∧ r.barrier (r.order n) < P.natDegree := by
    have hu := b.rough_right h
    exact ⟨fun hh => hu _ ((mem_obstacle b.shift_ne).mpr ⟨hP,Or.inr hh⟩) hd,
      hu.large b.shift_ne hP hd⟩
  rcases not_and_or.mp hn with hn|hn
  · obtain ⟨P,hP,ha,hd⟩ := prime_obstruction (b.left_monic hx).ne_zero hn
    exact ⟨P,hP,dvd_mul_of_dvd_left ha _,dvd_mul_of_dvd_right hd _,hp hP h2 hd⟩
  obtain ⟨P,hP,ha,hd⟩ := prime_obstruction (b.left_monic hz).ne_zero hn
  exact ⟨P,hP,dvd_mul_of_dvd_right hd _,dvd_mul_of_dvd_left ha _,hp hP h1 hd⟩

lemma obstruction_dvd (hx : x ∈ b.layer A L) (hz : z ∈ b.layer B L)
    (h1 : fee b.α b.β x ≠ 0) (h2 : fee b.α b.β z ≠ 0) (hn : ¬cleanPair x z) :
    ∃ P, primeP P ∧ P ∣ B-A ∧ r.barrier (r.order n) < P.natDegree ∧ P ∣ b.decode A L := by
  obtain ⟨P,hP,hx',hz',hh,hl⟩ :=
    b.obstruction (b.mem_layer.mp hx).1 (b.mem_layer.mp hz).1 h1 h2 hn
  have ht := b.cross_eq hx hz
  simp only [input,mul_assoc b.D] at ht
  rw [b.decode_eq (b.mem_layer.mp hx).2]
  exact ⟨P,hP,prime_shift_diff hP ht (dvd_mul_of_dvd_right hx' _) (dvd_mul_of_dvd_right hz' _) hh,
    hl,hx'⟩

end Batch
end
end ShiftFactor

-- Force
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {D H g X : K[X]}

lemma Common.reduced (h : Common D H g) : IsCoprime (D/g) (H/g) := by
  have hn := h.monic.ne_zero
  apply IsRelPrime.isCoprime
  intro d hd he
  have h1 : g*d ∣ D :=
    (mul_dvd_mul_left g hd).trans (dvd_of_eq (EuclideanDomain.mul_div_cancel' hn h.left))
  have h2 : g*d ∣ H :=
    (mul_dvd_mul_left g he).trans (dvd_of_eq (EuclideanDomain.mul_div_cancel' hn h.right))
  have ht : g*d ∣ g*1 := by rw [mul_one];exact h.all _ h1 h2
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hn).mp ht)

lemma Common.forces (h : Common D H g) (hd : D ∣ H*X) : D/g ∣ X := by
  have hn := h.monic.ne_zero
  apply h.reduced.dvd_of_dvd_mul_left
  rw [←mul_dvd_mul_iff_left hn,EuclideanDomain.mul_div_cancel' hn h.left,←mul_assoc,
    EuclideanDomain.mul_div_cancel' hn h.right]
  exact hd

namespace Batch
variable [Fintype K] [DecidableEq K] {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
  (b : Batch r c n) {A B L P : K[X]} {x z : Point K}

def step := b.D/b.g
lemma step_monic : b.step.Monic := (quotient_monic b.profile.factor b.common.monic b.common.left).1
lemma step_deg : b.g.natDegree+b.step.natDegree=b.D.natDegree :=
  (quotient_monic b.profile.factor b.common.monic b.common.left).2.1

lemma force_diff (hx : x ∈ b.layer A L) (hz : z ∈ b.layer B L) : b.step ∣ B-A := by
  apply b.common.forces
  rw [show shift b.s b.h = b.H from rfl,←b.cross_eq hx hz]
  have ht (x : Point K) : b.D ∣ input b.D x :=
    (dvd_mul_right _ _).trans (dvd_mul_right ..)
  exact dvd_sub (dvd_mul_of_dvd_right (ht _) _) (dvd_mul_of_dvd_right (ht _) _)

lemma set_small : b.S.card ≤ Fintype.card K ^ b.y := by
  rw [←monics_card]
  exact card_le_card fun _ hA => (b.mem_pick hA).1

lemma class_small {R : K[X]} (hr : R ≠ 0) (A : K[X]) (hy : R.natDegree ≤ b.y) :
    ((b.S.filter (fun B => R ∣ B-A)).card:ℝ) ≤ (Fintype.card K:ℝ)^b.y/normP R := by
  have hc : (b.S.filter (fun B => R ∣ B-A)).card ≤ Fintype.card K^(b.y-R.natDegree) := by
    refine class_bound_count hr (fun _ h => (b.mem_pick (mem_filter.mp h).1).1) ?_
    intro F hf G hg
    rw [←sub_sub_sub_cancel_right F G A]
    exact dvd_sub (mem_filter.mp hf).2 (mem_filter.mp hg).2
  refine (by exact_mod_cast hc : _ ≤ (Fintype.card K:ℝ)^(b.y-R.natDegree)).trans ?_
  rw [normP,le_div_iff₀ (by positivity),←pow_add,Nat.sub_add_cancel hy]

lemma step_pairs (A : K[X]) (hy : b.D.natDegree ≤ b.y) :
    ((b.S.filter (fun B => b.step ∣ B-A)).card:ℝ) ≤
      (Fintype.card K:ℝ)^b.y*normP b.g/normP b.D := by
  have he := b.step_deg
  refine (b.class_small b.step_monic.ne_zero A (by omega)).trans_eq ?_
  rw [normP,normP,normP,←he,pow_add]
  field_simp

lemma diff_le (ha : A ∈ b.S) (hb : B ∈ b.S) : (B-A).natDegree ≤ b.y := by
  exact natDegree_sub_le .. |>.trans (max_le (b.pick_degree hb).le (b.pick_degree ha).le)

end Batch
end
end ShiftFactor

-- Cover
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

lemma union_cost {X Y : Type*} [DecidableEq X] {g : X → ℝ} (hg : ∀ x, 0 ≤ g x)
    (T : Y → Finset X) (I : Finset Y) :
    ∑ x ∈ I.biUnion T, g x ≤ ∑ i ∈ I, ∑ x ∈ T i, g x := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have h : (∑ x ∈ T i ∪ I.biUnion T, g x) + (∑ x ∈ T i ∩ I.biUnion T, g x) =
        (∑ x ∈ T i, g x) + (∑ x ∈ I.biUnion T, g x) := sum_union_inter
    exact le_trans (le_of_le_of_eq (le_add_of_nonneg_right (sum_nonneg fun x _ => hg x)) h)
      (add_le_add le_rfl ih)

lemma sum_union_bound {X Y : Type*} {S : Finset X} {I : Finset Y} (T : Y → Finset X)
    {f g : X → ℝ} {R : ℝ} (hg : ∀ x, 0 ≤ g x) (hf : ∀ x ∈ S, |f x| ≤ g x)
    (he : ∀ x ∈ S, f x ≠ 0 → ∃ i ∈ I, x ∈ T i)
    (hb : ∀ i ∈ I, ∑ x ∈ T i, g x ≤ R) :
    |∑ x ∈ S, f x| ≤ I.card*R := by
  let U := S.filter fun x => f x ≠ 0
  have ht : ∑ x ∈ U, f x = ∑ x ∈ S, f x :=
    sum_subset (filter_subset _ _) fun x hx hn => by_contra fun hh => hn (mem_filter.mpr ⟨hx,hh⟩)
  have hs : U ⊆ I.biUnion T := fun x hx =>
    mem_biUnion.mpr (he x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  rw [←ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ U, g x := sum_le_sum fun x hx => hf x (mem_filter.mp hx).1
    _ ≤ ∑ x ∈ I.biUnion T, g x := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hg _
    _ ≤ ∑ i ∈ I, ∑ x ∈ T i, g x := union_cost hg T I
    _ ≤ ∑ _i ∈ I, R := sum_le_sum hb
    _ = _ := by rw [sum_const,nsmul_eq_mul]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P F : K[X]} {w : ℕ}

def largeFactors (F : K[X]) (w : ℕ) :=
  (smallPrimes K F.natDegree).filter fun P => P ∣ F ∧ w ≤ P.natDegree

lemma mem_large (hf : F ≠ 0) :
    P ∈ largeFactors F w ↔ primeP P ∧ P ∣ F ∧ w ≤ P.natDegree := by
  rw [largeFactors,mem_filter,mem_smallPrimes]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,natDegree_le_of_dvd h.2.1 hf⟩,h.2⟩⟩

lemma largeFactors_le (hf : F ≠ 0) (w : ℕ) : (largeFactors F w).card ≤ F.natDegree :=
  ((small_primeSet K F.natDegree).sub (filter_subset _ _)).card_le hf
    fun _ h => (mem_filter.mp h).2.1

namespace Batch
variable {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
  (b : Batch r c n) {A B L P : K[X]}

lemma pick_large (ha : A ∈ b.S) (hp : primeP P) (hd : P ∣ A) :
    p.width (p.level n) ≤ P.natDegree := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  obtain ⟨i,hi,he⟩ := hp.2.prime.exists_mem_finset_dvd hd
  have ht := (ExtractAux.mem_choices.mp hv).1 i hi
  have hm := b.bands.primes i _ ht
  have heq := ExtractAux.eq_of_prime_dvd hp.1 hm.1 hm.2 hp.2.not_isUnit he
  rw [heq]
  exact (b.bands.prime_data _ _ ht).2.1

lemma overlap (ha : A ∈ b.S) :
    ((b.S.filter fun B => ¬IsCoprime A B).card:ℝ) ≤
      b.y*((Fintype.card K:ℝ)^b.y/(Fintype.card K:ℝ)^p.width (p.level n)) := by
  let U := largeFactors A (p.width (p.level n))
  have hs : b.S.filter (fun B => ¬IsCoprime A B) ⊆
      U.biUnion (fun P => b.S.filter (fun B => P ∣ B)) := by
    intro B hB
    obtain ⟨hb,hn⟩ := mem_filter.mp hB
    obtain ⟨P,hp,hd,he⟩ := prime_obstruction (b.pick_ne ha) hn
    exact mem_biUnion.mpr ⟨P,(mem_large (b.pick_ne ha)).mpr ⟨hp,hd,b.pick_large ha hp hd⟩,
      mem_filter.mpr ⟨hb,he⟩⟩
  have hlt : (U.card:ℝ) ≤ b.y := by
    exact_mod_cast
      ((largeFactors_le (b.pick_ne ha) _).trans_eq (b.pick_degree ha))
  have hq : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlt (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun P hP => ?_
  obtain ⟨hp,hd,hle⟩ := (mem_large (b.pick_ne ha)).mp hP
  have hu := b.class_small hp.2.ne_zero 0
    ((natDegree_le_of_dvd hd (b.pick_ne ha)).trans_eq (b.pick_degree ha))
  simp only [sub_zero,normP] at hu
  exact hu.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hq hle))

end Batch
end
end ShiftFactor

-- PairSums
namespace ShiftFactor.Batch
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)
  {A B L P : K[X]}

def pairFee (x z : Point K) := fee b.α b.β x * fee b.α b.β z

def localSum (A B L : K[X]) (R : Point K → Point K → Prop) :=
  ∑ x ∈ b.layer A L, ∑ z ∈ b.layer B L, if R x z then b.pairFee x z else 0

def cleanTotal (A B : K[X]) := ∑ L ∈ b.T, b.localSum A B L cleanPair
def dirty (A B L : K[X]) := b.localSum A B L fun x z => ¬ cleanPair x z
def dirtyTotal (A B : K[X]) := ∑ L ∈ b.T, b.dirty A B L
def allTotal (A B : K[X]) := ∑ L ∈ b.T, collision b.X b.s b.h b.D A B L b.α b.β

lemma pairFee_le (x z : Point K) : |b.pairFee x z| ≤ 1 := by
  rw [pairFee,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (b.fee_le _)).trans (b.fee_le _)

lemma localSum_le (A B L : K[X]) (R : Point K → Point K → Prop) :
    |b.localSum A B L R| ≤ b.mult A L*b.mult B L := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ b.layer A L, ∑ _z ∈ b.layer B L, (1:ℝ) := by
      refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      split
      · exact b.pairFee_le x z
      norm_num
    _ = _ := by simp [mult]

lemma localSum_ne {R : Point K → Point K → Prop} (hn : b.localSum A B L R ≠ 0) :
    ∃ x ∈ b.layer A L, ∃ z ∈ b.layer B L, R x z ∧ fee b.α b.β x ≠ 0 ∧ fee b.α b.β z ≠ 0 := by
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨z,hz,he⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨x,hx,z,hz,?_⟩
  split at he
  · exact ⟨by assumption,mul_ne_zero_iff.mp he⟩
  exact (he rfl).elim

lemma all_local (A B L : K[X]) :
    collision b.X b.s b.h b.D A B L b.α b.β =
      b.localSum A B L (fun _ _ => True) := by
  unfold localSum collision layer pairFee
  simp only [ite_true]
  rw [←sum_mul_sum,sum_filter,sum_filter]

lemma local_split (A B : K[X]) : b.allTotal A B = b.cleanTotal A B + b.dirtyTotal A B := by
  rw [allTotal,cleanTotal,dirtyTotal,←sum_add_distrib]
  refine sum_congr rfl fun L _ => ?_
  rw [b.all_local,dirty,localSum,localSum,localSum,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun z _ => by by_cases h : cleanPair x z <;> simp [h]

lemma all_le (ha : A ∈ b.S) (hb : B ∈ b.S) (hy : b.y*4 ≤ b.a+b.j) :
    |b.allTotal A B| ≤ b.volume*divCost 2 n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum ?_).trans (sum_two (b.mult_moment ha (by decide : (2:ℕ) ≠ 0) hy)
    (b.mult_moment hb (by decide) hy))
  intro L _
  rw [b.all_local]
  exact b.localSum_le ..

lemma dirty_force (hn : b.dirtyTotal A B ≠ 0) : b.step ∣ B-A := by
  obtain ⟨L,_,hl⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨x,hx,z,hz,_⟩ := b.localSum_ne (R:=fun x z => ¬cleanPair x z) hl
  exact b.force_diff hx hz

end
end ShiftFactor.Batch

-- CrossBound
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section

lemma divCost_large (k n : ℕ) : 1 ≤ divCost k n := by
  unfold divCost
  exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])

namespace Batch
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n v : ℕ} (b : Batch r c n)
  {A B L P : K[X]}

lemma vol_pos : 0 ≤ b.volume := by unfold volume;positivity

lemma cross_cost (ha : A ∈ b.S) (hb : B ∈ b.S) (hy : b.y*16 ≤ b.a+b.j)
    (hp : P ≠ 0) (hd : P.natDegree ≤ b.y) (hv : 2*v ≤ P.natDegree) :
    ∑ L ∈ (b.live A).filter (fun L => P ∣ b.decode A L), b.mult A L*b.mult B L ≤
      b.volume * divCost 4 n / (Fintype.card K:ℝ)^v := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hs : (b.live A).filter (fun L => P ∣ b.decode A L) ⊆ b.T :=
    (filter_subset _ _).trans (filter_subset _ _)
  refine sum_four hs ?_ (b.mult_moment ha (by decide : (4:ℕ) ≠ 0) hy)
    (b.mult_moment hb (by decide) hy)
  have hc := b.rare_progression ha hp (by omega)
  have hq : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  have hle : ((Fintype.card K:ℝ)^v)^2 ≤ normP P := by
    rw [←pow_mul,mul_comm v,normP]
    exact pow_le_pow_right₀ hq hv
  rw [le_div_iff₀ (by unfold normP;positivity),mul_comm] at hc
  exact ((mul_le_mul_of_nonneg_right hle (by positivity)).trans hc).trans
    (le_mul_of_one_le_right b.vol_pos (divCost_large ..))

lemma cross_bound (ha : A ∈ b.S) (hb : B ∈ b.S) (hne : B ≠ A)
    (hy : b.y*16 ≤ b.a+b.j) (hv : 2*v ≤ r.barrier (r.order n)) :
    |b.dirtyTotal A B| ≤ b.y*(b.volume * divCost 4 n / (Fintype.card K:ℝ)^v) := by
  let I := largeFactors (B-A) (r.barrier (r.order n))
  let S (P : K[X]) := (b.live A).filter (fun L => P ∣ b.decode A L)
  have hh := sub_ne_zero.mpr hne
  have hh' := b.diff_le ha hb
  have hI : (I.card:ℝ) ≤ b.y := by exact_mod_cast ((largeFactors_le hh _).trans hh')
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hI (by
    have := b.vol_pos;have := divCost_pos 4 n;positivity))
  refine sum_union_bound S (g:=fun L => b.mult A L*b.mult B L)
    (fun _ => mul_nonneg (b.mult_pos ..) (b.mult_pos ..)) (fun L _ => b.localSum_le ..) ?_ ?_
  · intro L hL hn
    obtain ⟨x,hx,z,hz,he,h1,h2⟩ := b.localSum_ne (R:=fun x z => ¬cleanPair x z) hn
    obtain ⟨P,hp,hd,hl,hd'⟩ := b.obstruction_dvd hx hz h1 h2 he
    exact ⟨P,(mem_large hh).mpr ⟨hp,hd,hl.le⟩,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hL,⟨x,hx⟩⟩,hd'⟩⟩
  intro P hP
  obtain ⟨hp,hd,hl⟩ := (mem_large hh).mp hP
  exact b.cross_cost ha hb hy hp.2.ne_zero ((natDegree_le_of_dvd hd hh).trans hh') (hv.trans hl)

end Batch
end
end ShiftFactor
