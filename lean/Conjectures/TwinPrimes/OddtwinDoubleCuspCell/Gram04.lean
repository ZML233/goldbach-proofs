import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram03
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram01

/- SPDX-License-Identifier: Apache-2.0
   Complementary divisor estimates for the left Gram form. -/

-- LGLocalTerm
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

namespace Box
variable (W : Box F) {n z d m h s r : ℕ} {G C T x y x' y' : F[X]}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma local_weight_congr (G : F[X]) (hx : P ∣ x-x') (hy : P ∣ y-y') :
    W.weight G P x y = W.weight G P x' y' := by
  have hx' : P ∣ W.lx x - W.lx x' := by
    rw [lx,lx,add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_of_dvd_right hx _
  have hy' : P ∣ W.ry y - W.ry y' := by
    rw [ry,ry,add_sub_add_left_eq_sub,← mul_sub]
    exact dvd_mul_of_dvd_right hy _
  unfold weight guardNu
  rw [nu_congr W.S W.E W.A W.a W.a' hx' hy']

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma local_adj_congr (G : F[X]) (ha : A.Monic) (hac : A ∣ P)
    (hx : P ∣ x-x') (hy : P ∣ y-y') : W.adj G A x y = W.adj G A x' y' := by
  unfold adj swapCoeff
  refine sum_congr rfl fun R hR => ?_
  have hr := ((mem_monicDivisors_iff ha.ne_zero).mp hR).2.trans hac
  exact congrArg (((OddTwin.moebius F (A/R) : ℝ)) * ·) (local_weight_congr W G (hr.trans hx) (hr.trans hy))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
theorem term_congr (hw : W.Ready n z d m h s r) (G : F[X]) (ha : A.Monic)
    (hac : A ∣ P) (hx : P ∣ x-x') (hy : P ∣ y-y') :
    W.term G A P x y = W.term G A P x' y' := by
  have hp : P ∣ W.Y x y ↔ P ∣ W.Y x' y' :=
    detQ_period hw.hs hw.he W.a W.a' W.β W.γ W.D hx hy
  unfold term
  rw [hp,W.local_adj_congr G ha hac hx hy]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
theorem complete_term_core (hw : W.Ready n z d m h s r) (G : F[X])
    (ha : A.Monic) (hc : C.Monic) (ht : T.Monic)
    (htk : IsCoprime T (W.rad G)) (hcrt : IsCoprime (A*C) T) :
    mean2 (A*C*T).natDegree (W.term G A (A*C*T)) =
      W.Hpair G A C * ((phi T : ℝ)/(Fintype.card F:ℝ)^(2*T.natDegree)) := by
  have htk' : IsCoprime T (W.a*W.a'*W.S*W.D) := htk.of_mul_right_left
  have hu : (∑ x : V F (A*C*T).natDegree, ∑ y : V F (A*C*T).natDegree,
      W.term G A (A*C*T) x.val y.val) =
        (∑ x : V F (A*C).natDegree, ∑ y : V F (A*C).natDegree,
          W.term G A (A*C) x.val y.val) * phi T :=
    dense_filter hw.hs hw.he (ha.mul hc) ht hcrt htk'.of_mul_right_left
      htk'.of_mul_right_right W.β W.γ (W.adj G A) (W.local_adj_congr G ha (dvd_mul_right A C))
  unfold Hpair mean2
  rw [hu, div_mul_div_comm, (ha.mul hc).natDegree_mul ht, mul_add,pow_add]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
theorem complete_term (hw : W.Ready n z d m h s r) (hg : G.Monic)
    (ha : A ∈ bad (W.rad G) (20*n)) (hc : C ∈ bad (W.rad G) (20*n))
    (ht : T.Monic) (htk : IsCoprime T (W.rad G)) :
    mean2 (A*C*T).natDegree (W.term G A (A*C*T)) =
      W.Hpair G A C * ((phi T : ℝ)/(Fintype.card F:ℝ)^(2*T.natDegree)) := by
  have hk : W.rad G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hw.ha hw.hb) hw.hs)
      hw.hd.ne_zero) hg.ne_zero
  obtain ⟨ha',had,_⟩ := (swap_bad hk).mp ha
  obtain ⟨hc',hcd,_⟩ := (swap_bad hk).mp hc
  have hpow : IsCoprime T (W.rad G ^ (20*n)) := htk.pow_right
  exact W.complete_term_core hw G ha' hc' ht htk
    ((hpow.of_isCoprime_of_dvd_right had).mul_right (hpow.of_isCoprime_of_dvd_right hcd)).symm

end Box

end FruitG1.LeftGain
end
end

-- LGLocalHigh
section
/-! Translation by the entire low digit space gives exact independence from
a function that sees only higher digits, even for a non-squarefree modulus. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

variable {d : ℕ}

namespace LocalArith
omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
def extend {i d : ℕ} (hi : i ≤ d) (u : V F i) : V F d :=
  ⟨u.val,mem_degreeLT.mpr ((mem_degreeLT.mp u.property).trans_le (Nat.cast_le.mpr hi))⟩
end LocalArith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
theorem high_independent_box (hP : P.Monic) (hi : P.natDegree ≤ d) (f g : F[X] → F[X] → ℝ)
    (hf : ∀ {x y z w : F[X]}, x ∈ V F d → y ∈ V F d → z ∈ V F d → w ∈ V F d →
      x-z ∈ V F P.natDegree → y-w ∈ V F P.natDegree → f x y = f z w)
    (hg : ∀ {x y z w}, P ∣ x-z → P ∣ y-w → g x y = g z w) :
    mean2 d (fun x y => f x y * g x y) = mean2 d f * mean2 P.natDegree g := by
  let X := V F d × V F d
  let Y := V F P.natDegree × V F P.natDegree
  let up : Y → X := fun y => (LocalArith.extend hi y.1,LocalArith.extend hi y.2)
  let f₀ : X → ℝ := fun x => f x.1.val x.2.val
  let g₀ : X → ℝ := fun x => g x.1.val x.2.val
  let g₁ : Y → ℝ := fun y => g y.1.val y.2.val
  have ht (y : Y) : (∑ x : X, f₀ x * g₀ x) = ∑ x : X, f₀ x * g₀ (x+up y) := by
    symm
    apply Fintype.sum_equiv (Equiv.addRight (up y))
    intro x
    change f₀ x * g₀ (x+up y) = f₀ (x+up y) * g₀ (x+up y)
    apply congrArg (· * g₀ (x+up y))
    symm
    apply hf (x+up y).1.property (x+up y).2.property x.1.property x.2.property
    · change x.1.val + y.1.val - x.1.val ∈ V F P.natDegree
      rw [add_sub_cancel_left]
      exact y.1.property
    · change x.2.val + y.2.val - x.2.val ∈ V F P.natDegree
      rw [add_sub_cancel_left]
      exact y.2.property
  have hu (x : X) : (∑ y : Y, g₀ (x+up y)) = ∑ y : Y, g₁ y := by
    change (∑ y : V F P.natDegree × V F P.natDegree,
      g (x.1.val+y.1.val) (x.2.val+y.2.val)) =
        ∑ y : V F P.natDegree × V F P.natDegree, g y.1.val y.2.val
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simpa only [one_mul] using dense_affine hP isCoprime_one_left g hg x.1.val x.2.val
  have ht' : (Fintype.card F:ℝ)^(2*P.natDegree) * (∑ x : X, f₀ x * g₀ x) =
      (∑ x : X, f₀ x) * (∑ y : Y, g₁ y) := by
    calc
      _ = ∑ _ : Y, ∑ x : X, f₀ x * g₀ x := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        simp only [Y,Fintype.card_prod,card_V,Nat.cast_mul,Nat.cast_pow,two_mul,pow_add]
      _ = ∑ y : Y, ∑ x : X, f₀ x * g₀ (x+up y) := sum_congr rfl fun y _ => ht y
      _ = _ := by
        rw [sum_comm,sum_mul]
        exact sum_congr rfl fun x _ => by rw [← mul_sum,hu x]
  simp only [f₀,g₀,g₁,X,Y,Fintype.sum_prod_type] at ht'
  unfold mean2
  rw [div_mul_div_comm,← ht']
  have hq : (Fintype.card F : ℝ) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
theorem high_independent (hP : P.Monic) (hi : P.natDegree ≤ d) (f g : F[X] → F[X] → ℝ)
    (hf : ∀ {x y z w : F[X]}, x-z ∈ V F P.natDegree → y-w ∈ V F P.natDegree → f x y = f z w)
    (hg : ∀ {x y z w}, P ∣ x-z → P ∣ y-w → g x y = g z w) :
    mean2 d (fun x y => f x y * g x y) = mean2 d f * mean2 P.natDegree g :=
  high_independent_box hP hi f g (fun _ _ _ _ => hf) hg


end FruitG1.LeftGain
end
end

-- LGLocalStratum
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

namespace LocalArith
variable {m r i N : ℕ}

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma leading_eq {x y : F[X]} (h : x-y ∈ V F N) :
    (x ≠ 0 ∧ x.natDegree = N) ↔ (y ≠ 0 ∧ y.natDegree = N) := by
  have he (z : F[X]) : (z ≠ 0 ∧ z.natDegree = N) ↔ z.degree = N := by
    by_cases hz : z=0
    · simp [hz]
    · rw [and_iff_right hz,degree_eq_iff_natDegree_eq hz]
  rw [he,he]
  have hh := mem_degreeLT.mp h
  constructor
  · intro hx
    have hj := degree_sub_eq_left_of_degree_lt (hh.trans_eq hx.symm)
    rw [sub_sub_cancel] at hj
    exact hj.trans hx
  · intro hy
    have hj := degree_add_eq_right_of_degree_lt (hh.trans_eq hy.symm)
    rw [sub_add_cancel] at hj
    exact hj.trans hy

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma mul_low {x D y : F[X]} (hx : x ∈ V F m) (hd : D.Monic)
    (hr : D.natDegree = r) (hy : y ∈ V F i) (hi : m+r+i ≤ N) :
    x*(D*y) ∈ V F N := by
  by_cases h : x = 0
  · rw [h,zero_mul]
    exact (V F N).zero_mem
  by_cases k : y = 0
  · rw [k,mul_zero,mul_zero]
    exact (V F N).zero_mem
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt h] at hx
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt k] at hy
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt (mul_ne_zero h (mul_ne_zero hd.ne_zero k)),
    natDegree_mul h (mul_ne_zero hd.ne_zero k),natDegree_mul hd.ne_zero k,hr]
  omega
end LocalArith

namespace Box
variable {W : Box F} {n z d m h s r i j : ℕ} {x y x' y' : F[X]}

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
theorem local_stratum (hw : W.Ready n z d m h s r) (hi : i ≤ h+j)
    (hx : x ∈ V F d) (hy : y' ∈ V F d)
    (hxx : x-x' ∈ V F i) (hyy : y-y' ∈ V F i) :
    W.stratum z j x y ↔ W.stratum z j x' y' := by
  have hn : m+r+i ≤ z+j := by have := hw.cut.align; omega
  apply LocalArith.leading_eq
  have ht : W.Y x y - W.Y x' y' =
      W.U x * (W.D*(y-y')) + W.Vv y' * (W.D*(x-x')) := by
    unfold Y U Vv
    rw [detQ_expand hw.hs hw.he,detQ_expand hw.hs hw.he]
    unfold lx ry
    ring
  rw [ht]
  exact (V F (z+j)).add_mem (LocalArith.mul_low (hw.left x hx) hw.hd hw.hdr hyy hn)
    (LocalArith.mul_low (hw.right y' hy) hw.hd hw.hdr hxx hn)

end Box

end FruitG1.LeftGain
end
end

-- LGLocalShort
section
/-! The top-degree stratum is independent of the local term.
This removes the good factor from the short-divisor density exactly. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

namespace LocalArith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma masked_sum {ι : Type} (d : ℕ) (b : F[X] → F[X] → Prop) (I : Finset ι)
    (f : ι → F[X] → F[X] → ℝ) :
    mean2 d (fun x y => if b x y then ∑ i ∈ I, f i x y else 0) =
      ∑ i ∈ I, mean2 d (fun x y => if b x y then f i x y else 0) := by
  have hs (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) := by
    split <;> simp
  induction I using Finset.induction_on with
  | empty => simp [mean2]
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    rw [← ih]
    simp only [mean2,hs,sum_add_distrib,add_div]

end LocalArith

namespace Box
variable {W : Box F} {n z d m h s r i j : ℕ} {G C T : F[X]}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma local_short_factor (hw : W.Ready n z d m h s r) (hg : G.Monic)
    (hj : j < d-h) (ha : A ∈ bad (W.rad G) (20*n)) (hc : C ∈ bad (W.rad G) (20*n))
    (had : A.natDegree < h) (hcd : C.natDegree ≤ j) (ht : T.Monic)
    (htd : T.natDegree = j-C.natDegree) (htk : IsCoprime T (W.rad G)) :
    mean2 d (fun x y => if W.stratum z j x y then W.term G A (A*C*T) x y else 0) =
      W.prob z d j * (W.Hpair G A C * ((phi T : ℝ)/(Fintype.card F:ℝ)^(2*T.natDegree))) := by
  have hk : W.rad G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hw.ha hw.hb) hw.hs)
      hw.hd.ne_zero) hg.ne_zero
  have ha' := ((swap_bad hk).mp ha).1
  have hc' := ((swap_bad hk).mp hc).1
  have hd : (A*C*T).natDegree ≤ h+j := by
    rw [(ha'.mul hc').natDegree_mul ht,ha'.natDegree_mul hc']
    omega
  let f := fun x y => if W.stratum z j x y then (1:ℝ) else 0
  have hf : ∀ {x y u v : F[X]}, x ∈ V F d → y ∈ V F d → u ∈ V F d → v ∈ V F d →
      x-u ∈ V F (A*C*T).natDegree → y-v ∈ V F (A*C*T).natDegree → f x y = f u v := by
    intro x y u v hx _ _ hv hxu hyv
    unfold f
    rw [local_stratum hw hd hx hv hxu hyv]
  have hm := high_independent_box ((ha'.mul hc').mul ht) (show (A*C*T).natDegree ≤ d by omega)
    f (W.term G A (A*C*T)) hf (W.term_congr hw G ha'
      ((dvd_mul_right A C).trans (dvd_mul_right (A*C) T)))
  rw [W.complete_term hw hg ha hc ht htk] at hm
  simpa only [f,ite_mul,one_mul,zero_mul,prob] using hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma local_split_exact (hw : W.Ready n z d m h s r) (hg : G.Monic)
    (hj : j < d-h) (ha : A ∈ bad (W.rad G) (20*n)) (hc : C ∈ bad (W.rad G) (20*n))
    (had : A.natDegree < h) (hcd : C.natDegree ≤ j) :
    mean2 d (fun x y => if W.stratum z j x y then W.splitTerm G A C j x y else 0) =
      W.prob z d j * (W.Hpair G A C * goodAvg (W.rad G) (j-C.natDegree)) := by
  unfold splitTerm goodAvg
  rw [LocalArith.masked_sum d (W.stratum z j) univ
    (fun T : M F (j-C.natDegree) => fun x y =>
      if IsCoprime T.val (W.rad G) then W.term G A (A*C*T.val) x y else 0)]
  rw [sum_div,mul_sum,mul_sum]
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : IsCoprime T.val (W.rad G)
  · simpa only [ht,ite_true,T.property.2] using
      local_short_factor hw hg hj ha hc had hcd T.property.1 T.property.2 ht
  · simp [ht,mean2]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
theorem short_exact (hw : W.Ready n z d m h s r) (hg : G.Monic) (hj : j < d-h) :
    mean2 d (fun x y => if W.stratum z j x y then W.shortTotal G h j n x y else 0) =
      W.prob z d j * W.shortDensity G h j n := by
  unfold shortTotal shortDensity
  rw [LocalArith.masked_sum d (W.stratum z j) (bad (W.rad G) (20*n))
    (fun A => fun x y => ∑ C ∈ bad (W.rad G) (20*n),
      if A.natDegree < h ∧ C.natDegree ≤ j then W.splitTerm G A C j x y else 0),mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [LocalArith.masked_sum d (W.stratum z j) (bad (W.rad G) (20*n))
    (fun C => fun x y =>
      if A.natDegree < h ∧ C.natDegree ≤ j then W.splitTerm G A C j x y else 0),mul_sum]
  refine sum_congr rfl fun C hc => ?_
  by_cases hh : A.natDegree < h ∧ C.natDegree ≤ j
  · simpa only [ite_eq_left hh] using local_split_exact hw hg hj ha hc hh.1 hh.2
  · simp [hh,mean2]
end Box

end FruitG1.LeftGain
end
end

-- LGSideTailCount
section
/- Count by the degree of U. The stratum of natural degree zero
   contains both zero and the nonzero constants. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain.Box
variable {F : Type} [Field F] [Fintype F] {d z n B : ℕ}
variable {P D S E A a a' u v β γ J x y : F[X]}
variable {W : Box F} {m h s r M j k : ℕ}

namespace Low

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem translated (ha : a ≠ 0) (T : Finset (V F d))
    (ht : ∀ x ∈ T, ∀ y ∈ T, a*(x.val-y.val) ∈ V F k) :
    T.card ≤ Fintype.card F ^ min d (k-a.natDegree) := by
  rcases le_total d (k-a.natDegree) with h|h
  · rw [min_eq_left h]
    exact (card_le_univ T).trans_eq (card_V F d)
  rw [min_eq_right h]
  rcases T.eq_empty_or_nonempty with he|⟨u,hu⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  let f : ↥T → V F (k-a.natDegree) := fun x =>
    ⟨x.val.val-u.val, (FruitG1.LeftGram.mul_short_iff ha _ k).mp (ht x.val x.2 u hu)⟩
  have hf : Function.Injective f := by
    intro x y e
    exact Subtype.ext (Subtype.ext (sub_left_inj.mp (congrArg Subtype.val e)))
  simpa only [Fintype.card_coe,card_V] using Fintype.card_le_of_injective f hf

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def sectionX (W : Box F) (d M : ℕ) : Finset (V F d) :=
  univ.filter fun x => (W.U x.val).natDegree = M

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def sectionY (W : Box F) (d k : ℕ) (x : F[X]) : Finset (V F d) :=
  univ.filter fun y => W.Y x y.val ∈ V F k

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem boundX (hw : W.Ready n z d m h s r) (M : ℕ) :
    (sectionX W d M).card ≤ Fintype.card F ^ min d (M+1-(s+r)) := by
  have hi (x : V F d) (hx : x ∈ sectionX W d M) : W.U x.val ∈ V F (M+1) := by
    rw [OddTwin.V,mem_degreeLT]
    have hd : (W.U x.val).natDegree=M := (mem_filter.mp hx).2
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
  have hsd : (W.S*W.D).natDegree = s+r := by
    rw [natDegree_mul hw.hs hw.hd.ne_zero,hw.hsd,hw.hdr]
  rw [← hsd]
  apply translated (mul_ne_zero hw.hs hw.hd.ne_zero)
  intro x hx y hy
  convert (V F (M+1)).sub_mem (hi x hx) (hi y hy) using 1
  unfold U lx
  ring

omit [Fintype F] in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem changeY (hw : W.Ready n z d m h s r) (x y u : F[X]) :
    W.Y x y - W.Y x u = W.D*W.U x*(y-u) := by
  rw [Y,Y,detQ_expand hw.hs hw.he,detQ_expand hw.hs hw.he]
  unfold U ry
  ring

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem boundY (hw : W.Ready n z d m h s r) (j : ℕ)
    (x : V F d) (hx : x ∈ sectionX W d M) :
    (sectionY W d (z+j) x.val).card ≤ Fintype.card F ^ min d (z+j-(r+M)) := by
  have hM : (W.U x.val).natDegree=M := (mem_filter.mp hx).2
  by_cases hu : W.U x.val=0
  · rw [hu,natDegree_zero] at hM
    have ha := hw.cut.align
    have hb := hw.cut.room
    rw [min_eq_left (by omega)]
    exact (card_le_univ _).trans_eq (card_V F d)
  have hv : (W.D*W.U x.val).natDegree=r+M := by
    rw [natDegree_mul hw.hd.ne_zero hu,hw.hdr,hM]
  rw [← hv]
  apply translated (mul_ne_zero hw.hd.ne_zero hu)
  intro y hy u hu'
  rw [← changeY hw]
  exact (V F (z+j)).sub_mem (mem_filter.mp hy).2 (mem_filter.mp hu').2

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem sum_slice (hw : W.Ready n z d m h s r) (j M : ℕ) :
    (∑ x ∈ sectionX W d M, (sectionY W d (z+j) x.val).card) ≤
      Fintype.card F ^ (2*d-h+W.deltaDeg m+j+1) := by
  rcases (sectionX W d M).eq_empty_or_nonempty with he|⟨v,hv⟩
  · rw [he,sum_empty]
    exact Nat.zero_le _
  have hm : d+r+s < W.a.natDegree → M = W.a.natDegree := fun h =>
    ((mem_filter.mp hv).2 : (W.U v.val).natDegree=M).symm.trans (hw.top h v.val v.2)
  have ha := hw.cut.align
  have hl := hw.cut.width
  have hd := hw.hma
  refine (sum_le_sum (fun x hx => boundY hw j x hx)).trans ?_
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (boundX hw M)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right Fintype.card_pos
  unfold deltaDeg
  omega

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem total (hw : W.Ready n z d m h s r) (j : ℕ) :
    (∑ x : V F d, (sectionY W d (z+j) x.val).card) ≤
      m*Fintype.card F ^ (2*d-h+W.deltaDeg m+j+1) := by
  have hmap : ∀ x ∈ (univ : Finset (V F d)), (W.U x.val).natDegree ∈ range m := by
    intro x _
    rw [mem_range]
    by_cases hx : W.U x.val = 0
    · rw [hx,natDegree_zero]
      have := hw.cut.room
      omega
    exact (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp (hw.left x.val x.2))
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_sum (fun M _ => sum_slice hw j M)).trans_eq ?_
  rw [sum_const,smul_eq_mul,card_range]

end Low
end FruitG1.LeftGain.Box
end
end

-- LGSideTail
section
/- The low-degree tail and its individual strata, with no loss in S
   or in D. All sums use the original pair of length-d digit boxes. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain.Box
variable {F : Type} [Field F] [Fintype F] {d z n B : ℕ}
variable {P D S E A a a' u v β γ J x y : F[X]}
variable {W : Box F} {m h s r M j k : ℕ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem low_tail (hs : Scale F n B) (hw : W.Ready n z d m h s r) (j : ℕ) :
    mean2 d (fun x y => if W.Y x y ∈ V F (z+j) then 1 else 0) ≤
      (B:ℝ)^4 * (Fintype.card F:ℝ)^(W.deltaDeg m+j) / (Fintype.card F:ℝ)^h := by
  let q := (Fintype.card F:ℝ)
  have hq : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have hp : h ≤ 2*d := by have := hw.cut.width;omega
  have hm : (m:ℝ) ≤ B := by
    have ha := hw.cut.align
    have hn := hw.cut.zn
    exact (Nat.cast_le.mpr (by omega : m≤n)).trans (by linarith [hs.nle])
  have hmq : (m:ℝ)*q ≤ (B:ℝ)^4 := by
    refine (mul_le_mul hm hs.qle hq.le (Nat.cast_nonneg _)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ hs.one (by norm_num)
  have he : (∑ x : V F d, ∑ y : V F d, if W.Y x.val y.val ∈ V F (z+j) then (1:ℝ) else 0) ≤
      (m:ℝ)*q^(2*d-h+W.deltaDeg m+j+1) := by
    simp_rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    unfold q
    exact_mod_cast Low.total hw j
  unfold mean2
  refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
  change (m:ℝ)*q^(2*d-h+W.deltaDeg m+j+1)/q^(2*d) ≤ (B:ℝ)^4*q^(W.deltaDeg m+j)/q^h
  calc
    _ = ((m:ℝ)*q)*q^(W.deltaDeg m+j)/q^h := by
      have hz : q^(2*d) = q^(2*d-h)*q^h := by rw [← pow_add,Nat.sub_add_cancel hp]
      rw [hz,show 2*d-h+W.deltaDeg m+j+1 = (2*d-h)+(W.deltaDeg m+j)+1 by omega,
        pow_succ,pow_add q (2*d-h)]
      field_simp
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem layer_prob (hs : Scale F n B) (hw : W.Ready n z d m h s r) (j : ℕ) :
    W.prob z d j ≤ (B:ℝ)^4 * (Fintype.card F:ℝ)^(W.deltaDeg m+j+1) / (Fintype.card F:ℝ)^h := by
  rw [add_assoc (W.deltaDeg m)]
  refine le_trans ?_ (low_tail hs hw (j+1))
  unfold prob mean2
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  dsimp only
  split
  · rename_i hv
    have hl : W.Y x.val y.val ∈ V F (z+(j+1)) := by
      apply mem_degreeLT.mpr
      rw [degree_eq_natDegree hv.1,hv.2]
      exact Nat.cast_lt.mpr (by omega)
    rw [ite_eq_left hl]
  split <;> norm_num

end FruitG1.LeftGain.Box
end
end

-- LGSideTailSum
section
/- Average the loss from the reciprocal degree of the complementary divisor. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain.Box
variable {F : Type} [Field F] [Fintype F] {d z n B : ℕ}
variable {P D S E A a a' u v β γ J x y : F[X]}
variable {W : Box F} {m h s r M j k : ℕ}


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem prob_nonneg (W : Box F) (z d j : ℕ) : 0 ≤ W.prob z d j := by
  unfold prob mean2
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by dsimp only;split <;> norm_num)
    (by positivity)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem prob_one (W : Box F) (z d j : ℕ) : W.prob z d j ≤ 1 := by
  unfold prob mean2
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (b:=∑ _x : V F d, ∑ _y : V F d, (1:ℝ)) ?_ ?_
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by dsimp only;split <;> norm_num
  simp only [sum_const,card_univ,card_V,nsmul_eq_mul,mul_one,Nat.cast_pow,one_mul,two_mul,pow_add]
  exact le_rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem layer_weight (hs : Scale F n B) (hw : W.Ready n z d m h s r) (j : ℕ) :
    W.prob z d j / (Fintype.card F : ℝ)^(min h j) ≤ (B:ℝ)^5*(Fintype.card F : ℝ)^(W.deltaDeg m)/(Fintype.card F : ℝ)^h := by
  rcases le_total h j with h'|h'
  · rw [min_eq_left h']
    exact div_le_div_of_nonneg_right ((prob_one ..).trans (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hs.one) (one_le_pow₀ (Nat.one_le_cast.mpr Fintype.card_pos)))) (by positivity)
  rw [min_eq_right h']
  refine (div_le_div_of_nonneg_right (layer_prob hs hw j) (by positivity)).trans ?_
  calc
    _ = (B:ℝ)^4*(Fintype.card F : ℝ)*(Fintype.card F : ℝ)^(W.deltaDeg m)/(Fintype.card F : ℝ)^h := by
      rw [pow_succ (Fintype.card F : ℝ) (W.deltaDeg m+j),pow_add]
      field_simp
    _ ≤ _ := by
      rw [pow_succ (B:ℝ) 4]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs.qle (by positivity)) (by positivity)) (by positivity)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem layer_sum (hs : Scale F n B) (hw : W.Ready n z d m h s r) :
    (∑ j ∈ range (d-h), W.prob z d j / (Fintype.card F : ℝ)^(min h j)) ≤
    (B:ℝ)^6*(Fintype.card F : ℝ)^(W.deltaDeg m)/(Fintype.card F : ℝ)^h := by
  have hn : ((d-h:ℕ):ℝ) ≤ B := by
    have hz := hw.cut.zn
    have hd := hw.cut.hz
    exact (Nat.cast_le.mpr (by omega : d-h ≤ n)).trans (by linarith [hs.nle])
  refine (sum_le_sum (fun j _ => layer_weight hs hw j)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,← mul_assoc]
  rw [pow_succ' (B:ℝ) 5]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)) (by positivity)

omit [Fintype F] in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem prob_point (hw : W.Ready n z d m h s r) {x y : F[X]}
    (hx : x ∈ V F d) (hy : y ∈ V F d) :
    (∑ j ∈ range (d-h), if W.stratum z j x y then (1:ℝ) else 0) +
      (if W.Y x y ∈ V F z then 1 else 0) = 1 := by
  by_cases hc : W.Y x y ∈ V F z
  · rw [ite_eq_left hc,add_eq_right]
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    rintro ⟨hn,hj⟩
    have hl := mem_degreeLT.mp hc
    rw [degree_eq_natDegree hn,hj] at hl
    have := Nat.cast_lt.mp hl
    omega
  rw [ite_eq_right hc,add_zero]
  have hn : W.Y x y ≠ 0 := fun he => hc (he ▸ (V F z).zero_mem)
  have hlow : z ≤ (W.Y x y).natDegree := by
    by_contra! he
    apply hc
    apply mem_degreeLT.mpr
    rw [degree_eq_natDegree hn]
    exact Nat.cast_lt.mpr he
  have htop := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp (hw.high x hx y hy))
  let t := (W.Y x y).natDegree-z
  have ht : t ∈ range (d-h) := mem_range.mpr (by unfold t;omega)
  rw [sum_eq_single_of_mem t ht]
  · exact ite_eq_left ⟨hn,by unfold t;omega⟩
  intro i _ hi
  refine ite_eq_right ?_
  intro hh
  exact hi (by unfold t;have := hh.2;omega)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem prob_complement (hw : W.Ready n z d m h s r) :
    (∑ j ∈ range (d-h), W.prob z d j) +
      mean2 d (fun x y => if W.Y x y ∈ V F z then 1 else 0) = 1 := by
  unfold prob mean2
  rw [← sum_div,← add_div,div_eq_iff (by positivity),one_mul,sum_comm,← sum_add_distrib]
  refine Eq.trans (b:=∑ _x : V F d, ∑ _y : V F d, (1:ℝ)) ?_ ?_
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_comm,← sum_add_distrib]
    exact sum_congr rfl fun y _ => prob_point hw x.2 y.2
  simp only [sum_const,card_univ,card_V,nsmul_eq_mul,mul_one,Nat.cast_pow,two_mul,pow_add]

end FruitG1.LeftGain.Box
end
end

-- LGUniform
section
/-! The full-width and short-width arithmetic means agree to the length
of the complementary free box. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
open FruitG1.Selberg
variable {d k s i j : ℕ}
variable {S E A a a' D G J P R u v β γ : F[X]}

variable {h : ℕ} {C T : F[X]}
namespace Box
variable {W : Box F}

set_option maxHeartbeats 1600000 in
theorem long_mean (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (hg : G.Monic) (hz : G.natDegree ≤ z) :
    |mean2 d (W.total G z) -
      ∑ j ∈ range (d-h), W.prob z d j * W.shortDensity G h j n| ≤
      (B:ℝ)^5 * (Fintype.card F : ℝ)^(W.penalty r)/(Fintype.card F : ℝ)^h := by
  have hk := rad_ne_swap hw hg
  have hb := hs.smooth _ hk (rad_deg_swap hw hg hz)
  let badSet := bad (W.rad G) (20*n)
  let F₀ (j : ℕ) (x y : F[X]) :=
    if W.stratum z j x y then W.shortTotal G h j n x y else 0
  let H₀ (A : F[X]) (x y : F[X]) :=
    if h ≤ A.natDegree ∧ A ∣ W.Y x y then (1:ℝ) else 0
  have he : (∑ j ∈ range (d-h), W.prob z d j * W.shortDensity G h j n) =
      mean2 d (fun x y => ∑ j ∈ range (d-h), F₀ j x y) := by
    rw [mean2_sum d _ F₀]
    exact sum_congr rfl fun j hj => (short_exact hw hg (mem_range.mp hj)).symm
  have ht : (∑ A ∈ badSet, mean2 d (H₀ A)) ≤
      (B:ℝ)*((B:ℝ)*(Fintype.card F : ℝ)^(W.overlap+2*r)/(Fintype.card F : ℝ)^h) := by
    refine budget_sum hb (by positivity) fun A ha => ?_
    obtain ⟨ham,_,han⟩ := (swap_bad hk).mp ha
    by_cases hc : h ≤ A.natDegree
    · simp only [H₀,hc,true_and]
      have hq : 1 ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      have hd := hw.cut.width
      exact (det_prob hs hw ham han d).trans (div_le_div_of_nonneg_left
        (by positivity) (by positivity) (pow_le_pow_right₀ hq (by omega)))
    · simp [H₀,hc,mean2]
      positivity
  rw [he]
  refine (mean2_abs_diff _ _ (fun x y => (B:ℝ)^3*(Fintype.card F : ℝ)^W.common*
    (∑ A ∈ badSet,H₀ A x y)) (fun _ hx _ hy => long_point hs hw hg hx hy)).trans ?_
  rw [mean2_smul _ _ (fun x y => ∑ A ∈ badSet,H₀ A x y),mean2_sum d _ H₀]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  rw [penalty,add_assoc W.common,pow_add (Fintype.card F : ℝ) W.common]
  ring

set_option maxHeartbeats 1600000 in
theorem short_mean (hs : Scale F n B) (hw : W.Ready n z d m h s r)
    (hg : G.Monic) (hz : G.natDegree ≤ z) :
    |(∑ j ∈ range (d-h), W.prob z d j * W.shortDensity G h j n) -
      W.mainDensity G z n| ≤
      ((B:ℝ)^11+(B:ℝ)^8)*(Fintype.card F : ℝ)^(W.penalty r+W.deltaDeg m)/(Fintype.card F : ℝ)^h := by
  let R := range (d-h)
  let p := W.prob z d
  let U := W.mainDensity G z n
  let m₀ := mean2 d (fun x y => if W.Y x y ∈ V F z then 1 else 0)
  have hm : 0 ≤ m₀ := by
    unfold m₀ mean2
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      by dsimp only; split <;> norm_num) (by positivity)
  have he : (∑ j ∈ R, p j * U)+m₀*U = U := by
    rw [← sum_mul,←add_mul]
    exact (congrArg (fun t : ℝ => t * U) (prob_complement hw)).trans (one_mul U)
  have ha : |∑ j ∈ R, p j*(W.shortDensity G h j n-U)| ≤
      (B:ℝ)^11*(Fintype.card F : ℝ)^(W.penalty r+W.deltaDeg m)/(Fintype.card F : ℝ)^h := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := (∑ j ∈ R,p j/(Fintype.card F : ℝ)^(min h j)) * ((B:ℝ)^5*(Fintype.card F : ℝ)^(W.penalty r))) ?_ ?_
    · rw [sum_mul]
      refine sum_le_sum fun j hj => ?_
      have hp : 0 ≤ p j := W.prob_nonneg .. 
      rw [abs_mul,abs_of_nonneg hp]
      refine (mul_le_mul_of_nonneg_left (short_diff hs hw hg hz (mem_range.mp hj)) hp).trans_eq ?_
      ring
    · refine (mul_le_mul_of_nonneg_right (layer_sum hs hw) (by positivity)).trans_eq ?_
      rw [pow_add (Fintype.card F : ℝ)]
      ring
  have hb : |m₀*U| ≤ (B:ℝ)^8*(Fintype.card F : ℝ)^(W.penalty r+W.deltaDeg m)/(Fintype.card F : ℝ)^h := by
    have hh := low_tail hs hw 0
    rw [Nat.add_zero,Nat.add_zero] at hh
    rw [abs_mul,abs_of_nonneg hm]
    refine (mul_le_mul hh (main_bound hs hw hg hz) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add (Fintype.card F : ℝ)]
    ring
  have he' : (∑ j ∈ R,p j*W.shortDensity G h j n)-U =
      (∑ j ∈ R,p j*(W.shortDensity G h j n-U))-m₀*U := by
    simp_rw [mul_sub,sum_sub_distrib]
    linarith only [he]
  rw [show (∑ j ∈ range (d-h), W.prob z d j * W.shortDensity G h j n) -
      W.mainDensity G z n = _ from he']
  refine (abs_sub _ _).trans ((add_le_add ha hb).trans_eq ?_)
  ring

set_option maxHeartbeats 1600000 in
theorem discrepancy (hs : Scale F n B) : Discrepancy F n B := by
  intro z d m h s r W hw G hg hz
  have hq : 1 ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  let x := W.penalty r+W.deltaDeg m
  let T := ∑ j ∈ range (d-h), W.prob z d j * W.shortDensity G h j n
  let U := W.mainDensity G z n
  let V₀ := ∑ P : M F z, if G ∣ P.val ∧ IsCoprime P.val W.D then W.coeff P.val z z else 0
  have hu : |mean2 d (W.total G z)-T| ≤ (B:ℝ)^5*(Fintype.card F : ℝ)^x/(Fintype.card F : ℝ)^h :=
    (long_mean hs hw hg hz).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (Nat.le_add_right ..)) (by positivity))
      (by positivity))
  have hv : |U-V₀| ≤ (B:ℝ)^2*(Fintype.card F : ℝ)^x/(Fintype.card F : ℝ)^h := by
    have h₁ := hw.cut.width
    have h₂ := hw.cut.hz
    exact (main_close_sq hs hw hg hz).trans
      (div_le_div₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq))
        (by positivity) (pow_le_pow_right₀ hq (by omega)))
  have hm := short_mean hs hw hg hz
  change |T-U| ≤ ((B:ℝ)^11+(B:ℝ)^8)*(Fintype.card F : ℝ)^x/(Fintype.card F : ℝ)^h at hm
  rw [disc_eq,show mean2 d (W.total G z)-V₀ =
    ((mean2 d (W.total G z)-T)+(T-U))+(U-V₀) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add hu hm)) hv).trans ?_)
  have hc : (B:ℝ)^5+((B:ℝ)^11+(B:ℝ)^8)+(B:ℝ)^2 ≤ (B:ℝ)^40 := by
    have h5 := pow_le_pow_right₀ hs.one (by norm_num : 5 ≤ 11)
    have h8 := pow_le_pow_right₀ hs.one (by norm_num : 8 ≤ 11)
    have h2 := pow_le_pow_right₀ hs.one (by norm_num : 2 ≤ 11)
    have hh := mul_le_mul_of_nonneg_left hs.large (by positivity : 0 ≤ (B:ℝ)^11)
    refine le_trans ?_ (pow_le_pow_right₀ hs.one (by norm_num : 12 ≤ 40))
    rw [pow_succ]
    linarith only [h5,h8,h2,hh,show 0 ≤ (B:ℝ)^11 by positivity]
  rw [← add_div,← add_div,← add_mul,← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

end Box
end FruitG1.LeftGain
end
end

-- LGAlgebra
section
/-! Exponent accounting for the regular, mixed and singular pieces. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
open FruitG1.Selberg
variable {d k s i j : ℕ}
variable {S E A a a' D G J P R u v β γ : F[X]}


set_option maxHeartbeats 1600000 in
structure Width (n z H b f r : ℕ) : Prop where
  zn : z ≤ n
  pos : 0 < H
  short : H < z
  freq : b < z
  rb : r < b
  length : f + 2*r + 1 = z+H+b
  wide : z+H < 2*b
  good : 3*b ≤ 2*z+H
  cap : b ≤ 2*(z-H)

namespace Width
variable {n z H b f r : ℕ}

set_option maxHeartbeats 1600000 in
theorem cut (w : Width n z H b f r) (hj : s < f-2*z) :
    Cut n z (z-H) (b-r) (z-b) s r := by
  rcases w with ⟨_,_,_,_,_,_,_,_,_⟩
  constructor <;> omega

set_option maxHeartbeats 1600000 in
theorem len_aux (w : Width n z H b f r) (hj : s < f-2*z) :
    b-r = (f-(2*z+s)) + ((z-H)+r+s)+1 := by
  rcases w with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

set_option maxHeartbeats 1600000 in
theorem slots (w : Width n z H b f r) : f-2*z ≤ n := by
  rcases w with ⟨_,_,_,_,_,_,_,_,_⟩
  omega

set_option maxHeartbeats 1600000 in
theorem power_quot {q : ℝ} (h : 1 ≤ q) {i j a : ℕ} (hij : i ≤ a+j) :
    q^i / q^j ≤ q^a := by
  rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le h) _),←pow_add]
  exact pow_le_pow_right₀ h hij

set_option maxHeartbeats 1600000 in
theorem gather (w : Width n z H b f r) (hj : s < f-2*z)
    {q B : ℝ} (hq : 1 ≤ q) (hb : 20 ≤ B) (hqB : q ≤ B) :
    q^(4*z) / q^(2*r) *
      (q^(f-(2*z+s)) * ((B^3*q^(2*(b-r)+s+1)) *
        (B^48*q^(s+4*r)/q^(z-b) +
          B^9 * (1+q^z/q^(2*(z-H))) * q^z/q^(2*(z-H))))) ≤
      B^52 * q^(2*z+f+2*H+b-2*r) := by
  let J := 2*z+f+2*H+b-2*r
  let X := 4*z+(f-(2*z+s))+(2*(b-r)+s+1)
  let Y := 2*r
  let Z := 2*(z-H)
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := w
  have h1 : X+(s+4*r) ≤ J+(Y+(z-b)) := by unfold X Y J; omega
  have h2 : X+z ≤ J+(Y+Z) := by unfold X Y Z J; omega
  have h3 : X+z+z ≤ J+1+(Y+Z+Z) := by unfold X Y Z J; omega
  have hp := zero_lt_one.trans_le hq
  have hp' : 1 ≤ B := by linarith
  have hq' := zero_lt_one.trans_le hp'
  calc
    _ = B^51 * (q^(X+(s+4*r))/q^(Y+(z-b))) +
        B^12 * (q^(X+z)/q^(Y+Z)) +
        B^12 * (q^(X+z+z)/q^(Y+Z+Z)) := by
      unfold X Y Z
      simp only [pow_add,div_eq_mul_inv,mul_inv]
      ring
    _ ≤ B^51*q^J + B^12*q^J + B^12*q^(J+1) := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (power_quot hq h1) (by positivity))
        (mul_le_mul_of_nonneg_left (power_quot hq h2) (by positivity)))
        (mul_le_mul_of_nonneg_left (power_quot hq h3) (by positivity))
    _ ≤ _ := by
      change _ ≤ B^52*q^J
      rw [pow_succ q J,mul_comm (q^J) q,←mul_assoc (B^12) q,←add_mul,←add_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h12 := pow_le_pow_right₀ hp' (by norm_num : 12 ≤ 51)
      have h13 := pow_le_pow_right₀ hp' (by norm_num : 13 ≤ 51)
      rw [pow_succ B 12] at h13
      have hq12 := (mul_le_mul_of_nonneg_left hqB (by positivity : 0 ≤ B^12)).trans h13
      rw [pow_succ B 51]
      have h20 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B^51)
      linarith only [h12,hq12,h20,show 0 ≤ B^51 by positivity]

end Width
end FruitG1.LeftGain
end
end
