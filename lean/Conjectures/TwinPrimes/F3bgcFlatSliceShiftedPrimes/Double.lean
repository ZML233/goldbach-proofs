import Conjectures.TwinPrimes.F3bgcFlatSliceShiftedPrimes.Reduction

/-
SPDX-License-Identifier: Apache-2.0
Averaging over auxiliary primes and short polynomials.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n k D A l r m H i j t : ℕ} {Q z x y d a v u b Z : R} {g : Row n}
    {B U : Finset R}

theorem add_pow (hi : i+1 ≤ t) (hj : j+1 ≤ t) :
    (3:ℝ)^i + 3^j ≤ 3^t :=
  (add_le_add (rPow (le_max_left _ _)) (rPow (le_max_right _ _))).trans
    (double_rPow (by omega))

theorem add_npow (hi : i+1 ≤ t) (hj : j+1 ≤ t) :
    (3:ℕ)^i + 3^j ≤ 3^t := by exact_mod_cast add_pow hi hj

theorem real_pow {c : ℕ} (h : c ≤ 3^i) : (c:ℝ) ≤ 3^i := by exact_mod_cast h

theorem Band.boost_lo (hl : Band n k r l D) : 100000*k ≤ boost r k := by
  have := Nat.mul_le_mul_right k hl.large
  unfold boost
  omega

theorem Band.boost_hi (hl : Band n k r l D) : boost r k ≤ n := by
  have := hl.gap
  unfold boost
  omega

def aux (A : ℕ) (y : R) := primeSet (M A) \ divs y

theorem aux_mem (hy : y ≠ 0) (ha : a ∈ aux A y) :
    a ∈ M A ∧ Irreducible a ∧ IsCoprime a y := by
  obtain ⟨hp,hdiv⟩ := mem_sdiff.mp ha
  obtain ⟨hm,hi⟩ := mem_filter.mp hp
  exact ⟨hm,hi,hi.coprime_iff_not_dvd.mpr fun h => hdiv ((div_mem hy).mpr ⟨(mMem.mp hm).1,h⟩)⟩

theorem aux_lower (hs : Small n k) (h₁ : 100000*k ≤ A) (h₂ : A ≤ n)
    (hy : y ≠ 0) (hd : y.natDegree ≤ 20*n) :
    (3:ℝ)^(A-2*k) ≤ (aux A y).card := by
  have := hs.big
  have hp := full_prime (hs.shrink (m := A) (by omega) h₂) h₁
  have he : ((primeSet (M A)).card:ℝ) ≤ (aux A y).card + ((divs y).card:ℝ) :=
    by exact_mod_cast (card_le_card_sdiff_add_card (s := primeSet (M A)) (t := divs y))
  have hd' := real_pow (hs.div y hy hd)
  have hA : (A:ℝ) ≤ 3^k := by exact_mod_cast h₂.trans (Nat.le_succ _ |>.trans hs.poly)
  have hh := mul_le_mul hA (he.trans (add_le_add le_rfl hd')) (by positivity) (by positivity)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 3^k by positivity)).mp
  rw [mul_add] at hh
  have ht : (3:ℝ)^k*3^(A-2*k) + 3^k*3^k + 3^(A-6*k) ≤ 3^A := by
    rw [← pow_add,← pow_add]
    exact (add_le_add (add_pow (t := A-1) (by omega) (by omega)) le_rfl).trans
      (add_pow (by omega) (by omega))
  linarith [(abs_le.mp hp).1]

def inputs (g : Row n) (B : Finset R) (d : R) := B.filter fun x => d ∣ g.eval x

def family (g : Row n) (u : R) (B U : Finset R) (A : ℕ) :=
  (U ×ˢ M A ×ˢ B).filter fun t =>
    t.2.1 ∈ aux A (t.1*(u*g.v)) ∧ t.1 ∣ g.eval t.2.2

abbrev Idx := R × R × R

theorem fam_mem {e : Idx} :
    e ∈ family g u B U A ↔
    e.1 ∈ U ∧ e.2.1 ∈ aux A (e.1*(u*g.v)) ∧ e.2.2 ∈ inputs g B e.1 := by
  rw [family,mem_filter,mem_product,mem_product,inputs,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2.1,h.1.2.2,h.2.2⟩,fun h =>
    ⟨⟨h.1,(mem_filter.mp (mem_sdiff.mp h.2.1).1).1,h.2.2.1⟩,h.2.1,h.2.2.2⟩⟩

theorem fam_sum (g : Row n) (u : R) (B U : Finset R) (A : ℕ) (f : Idx → ℝ) :
    ∑ e ∈ family g u B U A, f e =
      ∑ d ∈ U, ∑ a ∈ aux A (d*(u*g.v)), ∑ x ∈ inputs g B d, f (d,a,x) := by
  rw [family,sum_filter,sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_product]
  let p (a : R) := a ∈ aux A (d*(u*g.v))
  have he : (M A).filter p = aux A (d*(u*g.v)) := by
    ext a
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,h⟩⟩
  conv_rhs => rw [← he,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : p a
  · have ha : a ∈ aux A (d*(u*g.v)) := h
    simp only [↓reduceIte,ha,true_and,inputs,sum_filter]
  · have ha : a ∉ aux A (d*(u*g.v)) := h
    simp only [ha,false_and,↓reduceIte,sum_const_zero]

variable {s : Split g u k Q} {e : Idx}

def GoodSet (g : Row n) (Q : R) (D : ℕ) (U : Finset R) :=
  ∀ d ∈ U, d ∈ sfM D ∧ IsCoprime d g.c ∧ IsCoprime Q d

theorem aux_size (hl : Band n k r l D) (h : ClearRow g u k) (hd : d ∈ M D) :
    (3:ℝ)^(boost r k-2*k) ≤ (aux (boost r k) (d*(u*g.v))).card := by
  have := hl.gap
  exact aux_lower hl.fixed.small hl.boost_lo hl.boost_hi
    (mul_ne_zero (mMem.mp hd).1.ne_zero (mul_ne_zero h.un g.vn))
    (natDegree_mul_le.trans ((Nat.add_le_add (mMem.mp hd).2.le
      (natDegree_mul_le.trans (Nat.add_le_add h.ud h.vd))).trans (by omega)))

theorem fam_node (_hl : Band n k r l D) (ht : Strip g u Z B k l) (s : Split g u k Q)
    (hU : GoodSet g Q D U) (he : e ∈ family g u B U (boost r k)) :
    ∃ z, Link g D (boost r k) Q s.res s.shift ⟨z,e.1,e.2.2,e.2.1⟩ := by
  obtain ⟨h₁,h₂,h₃⟩ := fam_mem.mp he
  obtain ⟨hd,hc,hq⟩ := hU _ h₁
  obtain ⟨ha,hp,hg⟩ := aux_mem (mul_ne_zero (mMem.mp (sfMem.mp hd).1).1.ne_zero
    (mul_ne_zero ht.row.un g.vn)) h₂
  have hi := s.inverse hq hg.of_mul_right_right
  obtain ⟨z,hz,he⟩ := residue_inverse s.mon hi (e.2.2+s.shift)
  exact ⟨z,hd,hc,ht.sub (mem_filter.mp h₃).1,(mem_filter.mp h₃).2,ha,hp,
    hg.of_mul_right_left,hz,hi,he⟩

theorem count_inputs (hB : B ⊆ V (n/3+1)) (hd : d ∈ sfM D) (hc : IsCoprime d g.c) :
    (inputs g B d).card ≤ 3^(n/3+2-D) :=
  linear_pack id (fun _ h => hB (mem_filter.mp h).1) (mMem.mp (sfMem.mp hd).1).2
    (fun _ h _ h' => Row.sep (sfMem.mp hd).2 hc (mem_filter.mp h).2 (mem_filter.mp h').2)
    (fun _ _ _ _ he => he)

theorem fam_size (hl : Band n k r l D) (ht : Strip g u Z B k l)
    (hU : GoodSet g Q D U) :
    (family g u B U A).card ≤ 3^(n/3+A+2) := by
  have := hl.gap
  have hm : (M D ×ˢ M A).card ≤ 3^(D+A) := by rw [card_product,mCard,mCard,pow_add]
  refine packStep (j := n/3+2-D) (fun e => (e.1,e.2.1)) ?_ hm ?_ (by omega)
  · intro e he
    obtain ⟨hd,ha,_⟩ := fam_mem.mp he
    exact mem_product.mpr ⟨(sfMem.mp (hU _ hd).1).1,(mem_filter.mp (mem_sdiff.mp ha).1).1⟩
  rintro ⟨d,a⟩ _ v hv
  by_cases h : d ∈ U
  · refine packRange (fun e => e.2.2) ?_ (count_inputs ht.sub (hU _ h).1 (hU _ h).2.1) ?_
    · intro e he
      have hd : e.1 = d := congrArg Prod.fst (hv _ he).2
      exact hd ▸ (fam_mem.mp (hv _ he).1).2.2
    · intro t ht w hw hx
      have hh := (hv _ ht).2.trans (hv _ hw).2.symm
      exact Prod.ext (Prod.mk.inj hh).1 (Prod.ext (Prod.mk.inj hh).2 hx)
  · have hv' : v = ∅ := eq_empty_iff_forall_notMem.mpr fun e he =>
      h ((show e.1 = d from congrArg Prod.fst (hv _ he).2) ▸ (fam_mem.mp (hv _ he).1).1)
    rw [hv',card_empty]
    exact Nat.zero_le _

theorem fam_thin (hl : Band n k r l D) (ht : Strip g u Z B k l)
    (hU : GoodSet g Q D U) {s : Finset Idx}
    (hs : s ⊆ family g u B U A) (hx : (s.image fun e => e.2.2).card ≤ 3^(n/3-100*k)) :
    s.card ≤ 3^(n/3+A-99*k) := by
  refine packStep (i := n/3-100*k) (t := s.image fun e => e.2.2) (j := k+A) (fun e => e.2.2) (fun _ h => mem_image_of_mem _ h) hx ?_
    (by have := hl.slack; omega)
  intro x h v hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  have hd := g.deg (ht.sub (mem_filter.mp (fam_mem.mp (hs he)).2.2).1) hl.fixed.small.pos
  have hm : (divs (g.eval e.2.2) ×ˢ M A).card ≤ 3^(k+A) := by
    rw [card_product,mCard,pow_add]
    exact Nat.mul_le_mul_right _ (hl.fixed.small.div _ (g.ne _) hd)
  refine packRange (fun t => (t.1,t.2.1)) ?_ hm ?_
  · intro t h
    obtain ⟨hu,ha,hi⟩ := fam_mem.mp (hs (hv _ h).1)
    rw [← (hv _ h).2]
    exact mem_product.mpr ⟨(div_mem (g.ne _)).mpr
      ⟨(mMem.mp (sfMem.mp (hU _ hu).1).1).1,(mem_filter.mp hi).2⟩,
      (mem_filter.mp (mem_sdiff.mp ha).1).1⟩
  · exact fun t h w h' hh => Prod.ext (Prod.mk.inj hh).1
      (Prod.ext (Prod.mk.inj hh).2 ((hv _ h).2.trans (hv _ h').2.symm))

def fail (s : Split g u k Q) (r D : ℕ) (e : Idx) :=
  ∃ z ∈ peaks (2*(r*k)) k Q, Link g D (boost r k) Q s.res s.shift ⟨z,e.1,e.2.2,e.2.1⟩

theorem fam_fail (hl : Band n k r l D) (s : Split g u k Q)
    {T : Finset Idx} (hT : ∀ e ∈ T, fail s r D e) :
    T.card ≤ 3^(n/3+boost r k-100*k) := by
  let I := peaks (2*(r*k)) k Q
  let f (p : R × Idx) : Node := ⟨p.1,p.2.1,p.2.2.2,p.2.2.1⟩
  let V := ((I ×ˢ T).image f).filter (Link g D (boost r k) Q s.res s.shift)
  have hs (t : Node) (ht : t ∈ V) : Link g D (boost r k) Q s.res s.shift t := (mem_filter.mp ht).2
  have hp (t : Node) (ht : t ∈ V) : t.z ∈ I := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact (mem_product.mp hp).1
  refine le_trans ?_ (incidence hl s.mon s.sf s.low s.high hs hp)
  apply card_le_card_of_surjOn (fun t => (t.d,t.a,t.x))
  intro e he
  obtain ⟨z,hz,hh⟩ := hT _ he
  exact ⟨f (z,e),mem_filter.mpr
    ⟨mem_image_of_mem f (show (z,e) ∈ I ×ˢ T from mem_product.mpr ⟨hz,he⟩),hh⟩,rfl⟩

theorem fam_low (hl : Band n k r l D) (ht : Strip g u Z B k l)
    (hU : GoodSet g Q D U) {T : Finset Idx}
    (hs : T ⊆ family g u B U A) (hx : ∀ e ∈ T, ¬high g k e.2.2) :
    T.card ≤ 3^(n/3+A-98*k) := by
  let P (e : Idx) := e.2.2 ∈ V (n/3-100*k)
  rw [← card_filter_add_card_filter_not P]
  refine (Nat.add_le_add (fam_thin hl ht hU ((filter_subset P T).trans hs) ?_)
    (fam_thin hl ht hU ((filter_subset (fun e => ¬P e) T).trans hs) ?_)).trans
    (add_npow (by have := hl.big; have := hl.slack; omega)
      (by have := hl.big; have := hl.slack; omega))
  · exact (card_le_card (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)).trans (vCard _).le
  · refine packRange (fun x => g.c*x-g.w) ?_ (vCard _).le
      (fun x _ y _ he => mul_left_cancel₀ g.mon.ne_zero (sub_left_inj.mp he))
    intro x hx'
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    exact by_contra fun h => hx _ h₁ ⟨h₂,h⟩

def average (s : Split g u k Q) (Z : R) (r : ℕ) (e : Idx) : ℝ :=
  (∑ b ∈ V (2*(r*k)), term g u Z (e.2.2+step s e.1 e.2.1 b)) / (3:ℝ)^(2*(r*k))

theorem avg_le (s : Split g u k Q) (Z : R) (r : ℕ) (e : Idx) : |average s Z r e| ≤ 1 := by
  rw [average,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3^(2*(r*k))),
    div_le_iff₀ (by positivity),one_mul]
  exact (abs_sum_card _ _ (fun _ _ => term_le ..)).trans (by rw [vCard]; push_cast; exact le_rfl)

theorem avg_good (hl : Band n k r l D) (ht : Strip g u Z B k l) (s : Split g u k Q)
    (hU : GoodSet g Q D U) (he : e ∈ family g u B U (boost r k))
    (hh : high g k e.2.2) (h : ¬fail s r D e) :
    (3:ℝ)^(20*k) * |average s Z r e| ≤ 1 := by
  obtain ⟨z,hz⟩ := fam_node hl ht s hU he
  have hf := off_peak hz.hz (show z ∉ peaks (2*(r*k)) k Q from fun hp => h ⟨_,hp,hz⟩)
  obtain ⟨w,hw,hw'⟩ := term_formula hl ht s hz.md hz.ha (mem_filter.mp (fam_mem.mp he).2.2).1 hh hz.fit
  rw [average,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3^(2*(r*k))),
    ← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,sum_congr rfl hw',← mul_sum,
    abs_mul,mul_left_comm]
  exact (mul_le_of_le_one_left (by positivity) hw).trans hf

theorem avg_point (hl : Band n k r l D) (ht : Strip g u Z B k l) (s : Split g u k Q)
    (hU : GoodSet g Q D U) (he : e ∈ family g u B U (boost r k)) :
    (3:ℝ)^(20*k) * |average s Z r e| ≤ 1 +
      (if ¬high g k e.2.2 then (3:ℝ)^(20*k) else 0) +
      (if fail s r D e then (3:ℝ)^(20*k) else 0) := by
  have h : (3:ℝ)^(20*k) * |average s Z r e| ≤ (3:ℝ)^(20*k) :=
    mul_le_of_le_one_right (by positivity) (avg_le ..)
  split_ifs with hh hf hf
  · linarith
  · rw [add_zero,add_zero]
    exact avg_good hl ht s hU he hh hf
  · linarith [show (0:ℝ) ≤ 3^(20*k) by positivity]
  · linarith

theorem avg_total (hl : Band n k r l D) (ht : Strip g u Z B k l) (s : Split g u k Q)
    (hU : GoodSet g Q D U) :
    (3:ℝ)^(20*k) * ∑ e ∈ family g u B U (boost r k), |average s Z r e| ≤
      3^(n/3+boost r k+4) := by
  rw [mul_sum]
  refine (sum_le_sum fun e he => avg_point hl ht s hU he).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  refine (add_le_add (add_le_add (real_pow (fam_size hl ht hU))
    (mul_le_mul_of_nonneg_right (real_pow (fam_low hl ht hU (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2))) (by positivity)))
    (mul_le_mul_of_nonneg_right (real_pow (fam_fail hl s (fun _ h => (mem_filter.mp h).2)))
      (by positivity))).trans ?_
  rw [← pow_add,← pow_add]
  have := hl.slack
  exact (add_le_add (add_pow (t := n/3+boost r k+3) le_rfl (by omega)) le_rfl).trans
    (add_pow le_rfl (by omega))

theorem avg_eq (hl : Band n k r l D) (ht : Strip g u Z B k l) (s : Split g u k Q)
    (hd : d ∈ M D) (ha : a ∈ M (boost r k)) :
    ∑ x ∈ inputs g B d, average s Z r (d,a,x) = ∑ x ∈ inputs g B d, term g u Z x := by
  have he (b : R) (hb : b ∈ V (2*(r*k))) :
      ∑ x ∈ inputs g B d, term g u Z (x+step s d a b) = ∑ x ∈ inputs g B d, term g u Z x := by
    refine sum_translate _ _ _ ?_
    intro x hx
    obtain ⟨hm,hi⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨step_mem hl ht s hd ha hb hm,Row.move hi ?_⟩
    rw [add_sub_cancel_left,step]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  unfold average
  dsimp only
  rw [← sum_div,sum_comm,sum_congr rfl he,sum_const,nsmul_eq_mul,vCard]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

def rowSum (g : Row n) (u Z : R) (B : Finset R) (d : R) : ℝ :=
  |∑ x ∈ inputs g B d, term g u Z x|

theorem lift_avg (hl : Band n k r l D) (ht : Strip g u Z B k l) (s : Split g u k Q)
    (hd : d ∈ M D) :
    (3:ℝ)^(boost r k-2*k)*rowSum g u Z B d ≤
      ∑ a ∈ aux (boost r k) (d*(u*g.v)), ∑ x ∈ inputs g B d, |average s Z r (d,a,x)| := by
  refine (mul_le_mul_of_nonneg_right (aux_size hl ht.row hd) (show 0 ≤ rowSum g u Z B d from abs_nonneg _)).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a ha => ?_
  rw [rowSum,← avg_eq hl ht s hd (mem_filter.mp (mem_sdiff.mp ha).1).1]
  exact abs_sum_le_sum_abs _ _

theorem sum_split (hl : Band n k r l D) (ht : Strip g u Z B k l) (s : Split g u k Q)
    (hU : GoodSet g Q D U) :
    ∑ d ∈ U, rowSum g u Z B d ≤ (3:ℝ)^(n/3-17*k) := by
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 3^(20*k) by positivity)).mp
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 3^(boost r k-2*k) by positivity)).mp
  rw [mul_left_comm,mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun d hd => lift_avg hl ht s (sfMem.mp (hU _ hd).1).1) (by positivity)).trans ?_
  have h := avg_total hl ht s hU
  rw [fam_sum] at h
  refine h.trans ?_
  rw [← pow_add,← pow_add]
  exact rPow (by have := hl.big; have := hl.slack; have := hl.boost_lo; omega)

end SliceShift
end

/-
SPDX-License-Identifier: Apache-2.0
Removing exceptional divisors and exceptional rows.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n k D l r m H i j t : ℕ} {Q z x y d a v u b Z c w : R} {g : Row n}
    {B U : Finset R}

theorem sum_pow {A : Type} {T : Finset A} {f : A → ℝ}
    (ht : T.card ≤ 3^i) (hf : ∀ a ∈ T, f a ≤ (3:ℝ)^j) (h : i+j ≤ t) :
    ∑ a ∈ T, f a ≤ (3:ℝ)^t := by
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (real_pow ht) (by positivity)).trans ?_
  rw [← pow_add]
  exact rPow h

theorem sum_cover {A Y : Type} [Nonempty Y] [DecidableEq Y] {S : Finset A} {T : Finset Y}
    {f : A → ℝ} (P : A → Y → Prop) (ht : T.card ≤ 3^i)
    (h : ∀ a ∈ S, ∃ y ∈ T, P a y)
    (hf : ∀ y ∈ T, ∀ v : Finset A, (∀ a ∈ v, a ∈ S ∧ P a y) → ∑ a ∈ v, f a ≤ (3:ℝ)^j)
    (hh : i+j ≤ t) : ∑ a ∈ S, f a ≤ (3:ℝ)^t := by
  choose! F hF hP using h
  rw [← sum_fiberwise_of_maps_to hF]
  refine sum_pow ht (fun y hy => hf y hy _ ?_) hh
  intro a ha
  obtain ⟨h₁,rfl⟩ := mem_filter.mp ha
  exact ⟨h₁,hP _ h₁⟩

theorem big_gcd (hs : Small n k) (hx : x ≠ 0) (hd : x.natDegree ≤ 20*n)
    (hm : 100*k ≤ m) (hU : U ⊆ V (m+1))
    (hg : ∀ u ∈ U, 100*k < (GCDMonoid.gcd x u).natDegree) :
    U.card ≤ 3^(m+1-99*k) := by
  refine cover (j := m+1-100*k) (fun u y => y ∣ u ∧ 100*k ≤ y.natDegree)
    (hs.div _ hx hd) ?_ ?_ (by omega)
  · intro u hu
    exact ⟨_,(div_mem hx).mpr ⟨common_mon (p := (x,u)) (fun h => hx (congrArg Prod.fst h)),
      gcd_dvd_left _ _⟩,gcd_dvd_right _ _,(hg _ hu).le⟩
  intro y _ v hv
  refine packV (fun _ h => hU (hv _ h).1) ?_
  intro u hu u' hu' hh
  by_contra hn
  have hd' := natDegree_le_of_dvd (dvd_sub (hv _ hu).2.1 (hv _ hu').2.1) (sub_ne_zero.mpr hn)
  have := vLt hh (sub_ne_zero.mpr hn)
  have := (hv _ hu).2.2
  omega

theorem row_bad (hl : Band n k r l D) (ht : Strip g u Z B k l)
    (hU : ∀ d ∈ U, d ∈ sfM D ∧ IsCoprime d g.c)
    (hg : ∀ d ∈ U, 100*k < (GCDMonoid.gcd (u*g.v) d).natDegree) :
    ∑ d ∈ U, rowSum g u Z B d ≤ (3:ℝ)^(n/3-90*k) := by
  by_cases hv : U.Nonempty
  · obtain ⟨a,ha⟩ := hv
    have hm := mMem.mp (sfMem.mp (hU _ ha).1).1
    have hD := (hg _ ha).le.trans ((natDegree_le_of_dvd (gcd_dvd_right _ _) hm.1.ne_zero).trans hm.2.le)
    have hdg := natDegree_mul_le.trans (Nat.add_le_add ht.row.ud ht.row.vd)
    have hc := big_gcd hl.fixed.small (mul_ne_zero ht.row.un g.vn) (hdg.trans (by omega))
      hD (fun d h => vOfLe (mMem.mp (sfMem.mp (hU _ h).1).1).2.le) hg
    refine sum_pow (j := n/3+2-D) hc ?_ (by have := hl.big; have := hl.slack; omega)
    exact fun d hd => (abs_sum_card _ _ (fun _ _ => term_le ..)).trans
      (real_pow (count_inputs ht.sub (hU _ hd).1 (hU _ hd).2))
  rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
  positivity

theorem row_clean (hl : Band n k r l D) (ht : Strip g u Z B k l)
    (hU : ∀ d ∈ U, d ∈ sfM D ∧ IsCoprime d g.c)
    (hg : ∀ d ∈ U, (GCDMonoid.gcd (u*g.v) d).natDegree ≤ 100*k) :
    ∑ d ∈ U, rowSum g u Z B d ≤ (3:ℝ)^(n/3-16*k) := by
  have hdg := natDegree_mul_le.trans (Nat.add_le_add ht.row.ud ht.row.vd)
  refine sum_cover (j := n/3-17*k) (fun d Q => Nonempty (Split g u k Q) ∧ IsCoprime Q d)
    (hl.fixed.small.div _ (mul_ne_zero ht.row.un g.vn) (hdg.trans (by omega)))
    (fun d hd => get_split ht.row (hg _ hd)) ?_ (by have := hl.slack; omega)
  intro Q _ v hv
  by_cases h : v.Nonempty
  · obtain ⟨d,hd⟩ := h
    obtain ⟨s⟩ := (hv _ hd).2.1
    exact sum_split hl ht s (fun d hd => ⟨(hU _ (hv _ hd).1).1,(hU _ (hv _ hd).1).2,(hv _ hd).2.2⟩)
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  positivity

theorem row_bound (hl : Band n k r l D) (ht : Strip g u Z B k l)
    (hU : ∀ d ∈ U, d ∈ sfM D ∧ IsCoprime d g.c) :
    ∑ d ∈ U, rowSum g u Z B d ≤ (3:ℝ)^(n/3-15*k) := by
  rw [← sum_filter_add_sum_filter_not U (fun d => (GCDMonoid.gcd (u*g.v) d).natDegree ≤ 100*k)]
  refine (add_le_add (row_clean hl ht (fun d h => hU d (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)) (row_bad hl ht (fun d h => hU d (mem_filter.mp h).1)
    (fun _ h => lt_of_not_ge (mem_filter.mp h).2))).trans ?_
  have := hl.big
  have := hl.slack
  exact add_pow (by omega) (by omega)

theorem heavy_small (hs : Small n k) (hm : 1000*k ≤ m) (hn : m ≤ n)
    (hU : U ⊆ V (m+1)) (hh : ∀ u ∈ U, heavy k u) :
    U.card ≤ 3^(m-200*k) := by
  let I := (range (m+1)).filter (fun j => 300*k ≤ j ∧ 2*j ≤ m)
  have hi : I.card ≤ 3^k :=
    (card_filter_le ..).trans (by rw [card_range]; exact (Nat.add_le_add_right hn 1).trans hs.poly)
  have hb : 10 ≤ k := hs.big
  rw [← card_filter_add_card_filter_not (fun u => u = 0)]
  have hz : (U.filter (fun u => u = 0)).card ≤ 3^0 := by
    rw [pow_zero]
    exact card_le_one.mpr fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
  refine (Nat.add_le_add hz (cover (j := m+1-300*k)
    (fun u j => ∃ y ∈ M j, y^2 ∣ u) hi ?_ ?_ (le_refl _))).trans (add_npow (by omega) (by omega))
  · intro u hu
    obtain ⟨hu',hnu⟩ := mem_filter.mp hu
    obtain ⟨y,hy,hdeg,hdv⟩ := hh _ hu'
    have hd := natDegree_le_of_dvd hdv hnu
    rw [natDegree_pow] at hd
    have := vLt (hU hu') hnu
    exact ⟨y.natDegree,mem_filter.mpr ⟨mem_range.mpr (by omega),hdeg,by omega⟩,y,mMem.mpr ⟨hy,rfl⟩,hdv⟩
  · intro j hj T hT
    obtain ⟨_,hj₁,hj₂⟩ := mem_filter.mp hj
    refine cover (j := m+1-2*j) (fun u y => y^2 ∣ u) (mCard j).le
      (fun _ h => (hT _ h).2) ?_ (by omega)
    intro y hy V' hv
    refine packV (fun _ h => hU (mem_filter.mp (hT _ (hv _ h).1).1).1) ?_
    intro a ha b hb hu
    by_contra hn'
    have hdeg := natDegree_le_of_dvd (dvd_sub (hv _ ha).2 (hv _ hb).2) (sub_ne_zero.mpr hn')
    rw [natDegree_pow,(mMem.mp hy).2] at hdeg
    exact (vLt hu (sub_ne_zero.mpr hn')).not_ge hdeg

def waste (m k : ℕ) := (V (m+1)).filter fun u => u ∈ V (m-100*k) ∨ heavy k u

theorem waste_small (hs : Small n k) (hm : 1000*k ≤ m) (hn : m ≤ n) :
    (waste m k).card ≤ 3^(m-90*k) := by
  rw [← card_filter_add_card_filter_not (fun u => u ∈ V (m-100*k))]
  have h : ((waste m k).filter fun u => u ∈ V (m-100*k)).card ≤ 3^(m-100*k) :=
    (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (vCard _).le
  have := hs.big
  refine (Nat.add_le_add h (heavy_small hs hm hn
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) ?_)).trans (add_npow (by omega) (by omega))
  exact fun u h => (mem_filter.mp (mem_filter.mp h).1).2.resolve_left (mem_filter.mp h).2

def reject (c b : R) (m k : ℕ) (u : R) : Prop :=
  u ∈ waste m k ∨ c*u-b ∈ waste m k ∨ 100*k < (GCDMonoid.gcd b u).natDegree

theorem reject_count (hs : Small n k) (hm : 1000*k ≤ m) (hn : m ≤ n)
    (hc : c ≠ 0) (hb : b ≠ 0) (hbd : b.natDegree ≤ m)
    (hU : U ⊆ V (m+1)) (hr : ∀ u ∈ U, reject c b m k u) :
    U.card ≤ 3^(m-80*k) := by
  rw [← card_filter_add_card_filter_not (fun u => u ∈ waste m k)]
  have hw := waste_small hs hm hn
  have h : (U.filter fun u => u ∈ waste m k).card ≤ 3^(m-90*k) :=
    (card_le_card (fun _ hu => (mem_filter.mp hu).2)).trans hw
  refine (Nat.add_le_add h ?_).trans (add_npow (by have := hs.big; omega)
    (show m-85*k+1 ≤ m-80*k by have := hs.big; omega))
  rw [← card_filter_add_card_filter_not (fun u => c*u-b ∈ waste m k)]
  have := hs.big
  refine (Nat.add_le_add (packRange (fun u => c*u-b) (fun _ h => (mem_filter.mp h).2)
    hw (fun _ _ _ _ h => mul_left_cancel₀ hc (sub_left_inj.mp h)))
    (big_gcd hs hb (by omega) (m := m) (by omega)
      (fun _ h => hU (mem_filter.mp (mem_filter.mp h).1).1) ?_)).trans (add_npow (by omega) (by omega))
  intro u hu
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
  exact ((hr _ h₃).resolve_left h₄).resolve_left h₂

theorem clear_of_not_waste (hu : u ∈ V (m+1)) (h : u ∉ waste m k) :
    u ≠ 0 ∧ u.natDegree ≤ m ∧ ¬heavy k u ∧ m ≤ u.natDegree+110*k := by
  have hn := not_or.mp (fun h' => h (mem_filter.mpr ⟨hu,h'⟩))
  have ht := not_or.mp (mt vIff.mpr hn.1)
  exact ⟨ht.1,Nat.le_of_lt_succ (vLt hu ht.1),hn.2,by have := ht.2; omega⟩

theorem gcd_cross (c b u : R) : GCDMonoid.gcd u (c*u-b) ∣ GCDMonoid.gcd b u := by
  apply dvd_gcd _ (gcd_dvd_left _ _)
  simpa using dvd_sub (dvd_mul_of_dvd_right (gcd_dvd_left u (c*u-b)) c) (gcd_dvd_right _ _)

theorem Row.clear (g : Row n) (hb : b ≠ 0) (hc : g.c.natDegree ≤ k)
    (he : g.v = g.c*u-b) (hu : u ∈ V (n/3+1)) (hv : g.v ∈ V (n/3+1))
    (hr : ¬reject g.c b (n/3) k u) : ClearRow g u k := by
  obtain ⟨h₁,h₂⟩ := not_or.mp hr
  obtain ⟨h₃,h₄⟩ := not_or.mp h₂
  obtain ⟨uhn,ud,uh,ul⟩ := clear_of_not_waste hu h₁
  obtain ⟨_,vd,vh,vl⟩ := clear_of_not_waste hv (he.symm ▸ h₃)
  refine ⟨uhn,ud,vd,uh,vh,ul,vl,?_,hc⟩
  rw [he]
  exact (natDegree_le_of_dvd (gcd_cross ..) (gcd_ne_zero_of_left hb)).trans (le_of_not_gt h₄)

def value (f : Bool) (Z c w b u x : R) := Z^3 * form f (c*x-w) (c*u-b)

def piece (f : Bool) (Z c w b : R) (B : Finset R) (u d : R) :=
  |∑ x ∈ B with d ∣ value f Z c w b u x, mu (form f x u)*mu (value f Z c w b u x)|

theorem value_eq (f : Bool) (Z c w b u x : R) :
    value f Z c w b u x = Z^3*(c^3*form f x u-form f w b) := by
  unfold value form
  rw [← G_scale c,← G_sub]
  cases f <;> rfl

structure Region (n l : ℕ) (f : Bool) (Z c w b : R) (B U : Finset R) : Prop where
  cm : c ∈ M l
  zn : Z ≠ 0
  zd : Z.natDegree = 0
  bn : b ≠ 0
  db : b.natDegree ≤ n/3
  dw : w.natDegree ≤ n/3
  cop : IsCoprime c (form f w b)
  sub : B ⊆ V (n/3+1)
  rows : U ⊆ V (n/3-l+1)
  add : ∀ x ∈ B, ∀ y ∈ V (n/3-l), x+y ∈ B
  left : ∀ u ∈ U, ∀ x ∈ B, form f x u ∈ M (n-3*l)
  right : ∀ u ∈ U, ∀ x ∈ B, value f Z c w b u x ∈ M n

variable {f : Bool}

theorem scalar_unit (hn : Z ≠ 0) (hz : Z.natDegree = 0) : IsUnit Z :=
  isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hn,hz]; rfl)

theorem Region.cop_dvd (h : Region n l f Z c w b B U) (hd : d ∣ value f Z c w b u x) :
    IsCoprime d c := by
  rw [value_eq] at hd
  have hi := (scalar_unit h.zn h.zd).pow 3
  have hd' := ((isCoprime_zero_left.mpr hi).of_isCoprime_of_dvd_left (dvd_zero d)).dvd_of_dvd_mul_left hd
  refine isCoprime_of_prime_dvd (fun he => (mMem.mp h.cm).1.ne_zero he.2) ?_
  intro p hp h₁ h₂
  have hh := dvd_sub (dvd_mul_of_dvd_left (h₂.trans (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)))
    (form f x u)) (h₁.trans hd')
  rw [sub_sub_cancel] at hh
  exact hp.not_isUnit (h.cop.isUnit_of_dvd' h₂ hh)

theorem Region.piece_eq (h : Region n l f Z c w b B U)
    (hg : g.flip = f) (hc : g.c = c) (hw : g.w = w) (hv : g.v = c*u-b) (d : R) :
    piece f Z c w b B u d = rowSum g u Z B d := by
  have he : (B.filter fun x => d ∣ value f Z c w b u x) = inputs g B d := by
    ext x
    rw [mem_filter,inputs,mem_filter,Row.eval,hg,hc,hw,hv,value]
    have hi := (scalar_unit h.zn h.zd).pow 3
    exact and_congr_right fun _ => ⟨((isCoprime_zero_left.mpr hi).of_isCoprime_of_dvd_left (dvd_zero d)).dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  rw [piece,he,rowSum]
  simp only [term,Row.eval,hg,hc,hw,hv,value]

theorem Region.triv (h : Region n l f Z c w b B U) (hs : Small n k) (hu : u ∈ U) (D : ℕ) :
    ∑ d ∈ sfM D, piece f Z c w b B u d ≤ (3:ℝ)^(n/3+1+k) := by
  let P (x d : R) := d ∣ value f Z c w b u x
  have he (d : R) (_ : d ∈ sfM D) :
      piece f Z c w b B u d ≤ ∑ x ∈ B, if P x d then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact abs_sum_card _ _ fun _ _ => prod_small (mu_le _) (mu_le _)
  refine (sum_le_sum he).trans ?_
  rw [sum_comm]
  refine sum_pow (card_le_card h.sub |>.trans (vCard _).le) ?_ le_rfl
  intro x hx
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  obtain ⟨hm,hd⟩ := mMem.mp (h.right u hu x hx)
  refine real_pow ((card_le_card ?_).trans (hs.div _ hm.ne_zero (by omega)))
  intro d hh
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
  exact (div_mem hm.ne_zero).mpr ⟨(mMem.mp (sfMem.mp h₁).1).1,h₂⟩

theorem Region.clean (h : Region n l f Z c w b B U)
    (hl : Band n k r l D) (hu : u ∈ U) (hr : ¬reject c b (n/3) k u) :
    ∑ d ∈ sfM D, piece f Z c w b B u d ≤ (3:ℝ)^(n/3-15*k) := by
  have hm := mMem.mp h.cm
  have ht : c*u-b ∈ V (n/3+1) :=
    vSub (vMul hm.2.le (h.rows hu) (by have := hl.width; have := hl.slack; omega)) (vOfLe h.db)
  have hv := (clear_of_not_waste ht (not_or.mp (not_or.mp hr).2).1)
  let g : Row n := ⟨f,c,w,c*u-b,hm.1,hv.1,
    hm.2.le.trans (by have := hl.width; have := hl.slack; omega),
    h.dw.trans (by omega),hv.2.1.trans (by omega)⟩
  have hst : Strip g u Z B k l :=
    ⟨g.clear h.bn (hm.2.le.trans hl.width) rfl (vMono (h.rows hu) (by omega)) ht hr,
      h.zn,h.zd,h.sub,h.add,h.left _ hu,h.right _ hu⟩
  let P (d : R) := IsCoprime d c
  have he (d : R) (_ : d ∈ sfM D) : piece f Z c w b B u d =
      if P d then rowSum g u Z B d else 0 := by
    split
    · exact h.piece_eq rfl rfl rfl rfl d
    rename_i hn
    unfold piece
    rw [filter_eq_empty_iff.mpr (fun x _ hx => hn (h.cop_dvd hx)),sum_empty,abs_zero]
  rw [sum_congr rfl he,← sum_filter]
  exact row_bound hl hst (fun _ hd => mem_filter.mp hd)

theorem Region.bound (h : Region n l f Z c w b B U) (hl : Band n k r l D) :
    ∑ u ∈ U, ∑ d ∈ sfM D, piece f Z c w b B u d ≤ (3:ℝ)^(size n-14*k) := by
  have := hl.big
  have := hl.slack
  have := size_low n
  have hu : U ⊆ V (n/3+1) := fun _ hx => vMono (h.rows hx) (by omega)
  rw [← sum_filter_add_sum_filter_not U (reject c b (n/3) k)]
  have hr := reject_count hl.fixed.small (m := n/3) (by omega) (by omega)
    (mMem.mp h.cm).1.ne_zero h.bn h.db ((filter_subset _ U).trans hu) (fun _ h => (mem_filter.mp h).2)
  refine (add_le_add (sum_pow hr (fun u hu => h.triv hl.fixed.small (mem_filter.mp hu).1 D) le_rfl)
    (sum_pow ((card_le_card ((filter_subset _ U).trans hu)).trans (vCard _).le)
      (fun u hu => h.clean hl (mem_filter.mp hu).1 (mem_filter.mp hu).2) le_rfl)).trans ?_
  exact add_pow (by omega) (by omega)

end SliceShift
end

/-
SPDX-License-Identifier: Apache-2.0
Reassembling the two coordinates. The same affine involution on
leading coefficients handles the shift and the reflection.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n k D l r m i j : ℕ} {Z h F P d u x b w c : R} {e : ZMod 3} {f : Bool}

def valid (n : ℕ) (e : ZMod 3) (h : R) : Prop :=
  (e = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (e = -1 ∧ h.natDegree ≤ n ∧ h.coeff n = 2)

def slots (h : R) : Prop := ∀ i : ℕ, i % 3 = 2 → h.coeff i = 0

structure Twist (n : ℕ) (Z h : R) : Prop where
  okn : ok n
  zn : Z ≠ 0
  zd : Z.natDegree = 0
  inv : Z * Z = 1
  hn : h ≠ 0
  hd : h.natDegree ≤ n
  shape : slots h
  direct : ∀ P ∈ M n, Z*P+h ∈ M n
  back : ∀ F ∈ M n, Z*(F-h) ∈ M n

theorem twist (ho : ok n) (he : e ≠ 0) (hh : valid n e h) (hf : slots h) :
    Twist n (C e) h := by
  have hd : h.natDegree ≤ n := hh.elim (fun h => h.2.2.le) (fun h => h.2.1)
  refine ⟨ho,C_ne_zero.mpr he,natDegree_C _,?_,?_,hd,hf,?_,?_⟩
  · rw [← C_mul,show e*e = 1 by rcases hh with h|h <;> simp [h.1],map_one]
  · rcases hh with h'|h'
    · exact h'.2.1
    intro hz
    have := h'.2.2
    rw [hz,coeff_zero] at this
    exact (by decide : (0 : ZMod 3) ≠ 2) this
  · intro P hP
    rw [mCoeff] at hP ⊢
    refine ⟨?_,fun i hi => ?_⟩
    · rw [coeff_add,coeff_C_mul,hP.1]
      rcases hh with h'|h'
      · rw [h'.1,coeff_eq_zero_of_natDegree_lt h'.2.2]; simp
      · rw [h'.1,h'.2.2]; decide
    rw [coeff_add,coeff_C_mul,hP.2 i hi,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),mul_zero,add_zero]
  · intro F hF
    rw [mCoeff] at hF ⊢
    refine ⟨?_,fun i hi => ?_⟩
    · rw [coeff_C_mul,coeff_sub,hF.1]
      rcases hh with h'|h'
      · rw [h'.1,coeff_eq_zero_of_natDegree_lt h'.2.2]; simp
      · rw [h'.1,h'.2.2]; decide
    rw [coeff_C_mul,coeff_sub,hF.2 i hi,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),sub_zero,
      mul_zero]

theorem Twist.cube (ht : Twist n Z h) : Z^3 = Z := by
  rw [show Z^3 = Z*Z*Z by ring,ht.inv,one_mul]

theorem Twist.fwd (ht : Twist n Z h) (P : R) : Z*(Z*P+h-h) = P := by
  rw [add_sub_cancel_right,← mul_assoc,ht.inv,one_mul]

theorem Twist.rev (ht : Twist n Z h) (P : R) : Z*(Z*(P-h))+h = P := by
  rw [← mul_assoc,ht.inv,one_mul,sub_add_cancel]

theorem scalar_slots (ht : slots F) (hz : Z.natDegree = 0) : slots (Z*F) := by
  rw [eq_C_of_natDegree_eq_zero hz]
  intro i hi
  rw [coeff_C_mul,ht i hi,mul_zero]

theorem Twist.direct_flat (ht : Twist n Z h) (hp : P ∈ flat n) : Z*P+h ∈ flat n := by
  obtain ⟨hm,hf⟩ := fMem.mp hp
  refine fMem.mpr ⟨ht.direct _ hm,fun i hi => ?_⟩
  rw [coeff_add,scalar_slots hf ht.zd i hi,ht.shape i hi,add_zero]

theorem Twist.back_flat (ht : Twist n Z h) (hf : F ∈ flat n) : Z*(F-h) ∈ flat n := by
  obtain ⟨hm,hf⟩ := fMem.mp hf
  refine fMem.mpr ⟨ht.back _ hm,scalar_slots (fun i hi => ?_) ht.zd⟩
  rw [coeff_sub,hf i hi,ht.shape i hi,sub_self]

theorem peel_monic (hc : c ∈ M l) (hf : F ∈ M (n-3*l)) (hl : 3*l ≤ n) :
    c^3*F ∈ M n := by
  obtain ⟨h₁,h₂⟩ := mMem.mp hc
  obtain ⟨h₃,h₄⟩ := mMem.mp hf
  exact mMem.mpr ⟨(h₁.pow 3).mul h₃,by
    rw [natDegree_mul (pow_ne_zero 3 h₁.ne_zero) h₃.ne_zero,natDegree_pow,h₂,h₄]; omega⟩

theorem peel_flat (_ho : ok n) (hc : c ∈ M l) (hf : F ∈ flat (n-3*l)) (hl : 3*l ≤ n) :
    c^3*F ∈ flat n := by
  refine fMem.mpr ⟨peel_monic hc (fMem.mp hf).1 hl,?_⟩
  obtain ⟨p,rfl⟩ := exists_G (fMem.mp hf).2
  rw [← G_scale]
  exact G_flat _

theorem Twist.orient (ht : Twist n Z h) :
    ∃ f : Bool, ∃ w b : R, b ≠ 0 ∧ w.natDegree ≤ n/3 ∧ b.natDegree ≤ n/3 ∧ form f w b = h := by
  obtain ⟨p,hp⟩ := exists_G ht.shape
  have h₁ : p.1.natDegree ≤ n/3 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [← G_x p i,hp]
    exact coeff_eq_zero_of_natDegree_lt (ht.hd.trans_lt (by omega))
  have h₂ : p.2.natDegree ≤ n/3 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [← G_y p i,hp]
    exact coeff_eq_zero_of_natDegree_lt (ht.hd.trans_lt (by omega))
  by_cases hy : p.2 = 0
  · exact ⟨true,p.2,p.1,fun hx => ht.hn (hp.symm.trans (by rw [show p = 0 from Prod.ext hx hy,G_zero])),
      h₂,h₁,hp⟩
  exact ⟨false,p.1,p.2,hy,h₁,h₂,hp⟩

def xs (n : ℕ) := if n % 3 = 0 then M (n/3) else V (n/3+1)
def ys (n : ℕ) := if n % 3 = 0 then V (n/3) else M (n/3)
def active (f : Bool) (n : ℕ) := if f then ys n else xs n
def fixed (f : Bool) (n : ℕ) := if f then xs n else ys n

theorem box_iff (n : ℕ) (f : Bool) (x u : R) :
    pair f x u ∈ box n ↔ x ∈ active f n ∧ u ∈ fixed f n := by
  unfold active fixed pair FlatThree.box xs ys
  cases f <;> split_ifs <;> simp [and_comm]

theorem box_ranges (n : ℕ) (f : Bool) :
    active f n ⊆ V (n/3+1) ∧ fixed f n ⊆ V (n/3+1) ∧
    ∀ x ∈ active f n, ∀ y ∈ V (n/3), x+y ∈ active f n := by
  have h₁ : M (n/3) ⊆ V (n/3+1) := fun _ hx => vOfLe (mMem.mp hx).2.le
  have h₂ : V (n/3) ⊆ V (n/3+1) := fun _ hx => vMono hx (by omega)
  have h₃ : ∀ x ∈ M (n/3), ∀ y ∈ V (n/3), x+y ∈ M (n/3) := fun _ hx _ hy => mAdd hx hy
  have h₄ : ∀ x ∈ V (n/3), ∀ y ∈ V (n/3), x+y ∈ V (n/3) := fun _ hx _ hy => vAdd hx hy
  have h₅ : ∀ x ∈ V (n/3+1), ∀ y ∈ V (n/3), x+y ∈ V (n/3+1) :=
    fun _ hx _ hy => vAdd hx (h₂ hy)
  unfold active fixed xs ys
  split_ifs <;> exact ⟨by first | assumption | exact Subset.rfl,
    by first | assumption | exact Subset.rfl,by assumption⟩

def compose (f : Bool) (p : Pt) := form f p.2 p.1

theorem compose_inj (f : Bool) : Function.Injective (compose f) := by
  intro p q h
  have he : pair f p.2 p.1 = pair f q.2 q.1 := G_inj h
  cases f
  · exact Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1
  · exact he

theorem compose_flat (ho : ok n) (f : Bool) :
    flat n = (fixed f n ×ˢ active f n).image (compose f) := by
  rw [flat_eq ho]
  ext F
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have he : ∃ x u : R, pair f x u = p := by
      cases f
      · exact ⟨p.1,p.2,rfl⟩
      · exact ⟨p.2,p.1,rfl⟩
    obtain ⟨x,u,rfl⟩ := he
    obtain ⟨hx,hu⟩ := (box_iff ..).mp hp
    exact mem_image.mpr ⟨(u,x),mem_product.mpr ⟨hu,hx⟩,rfl⟩
  · intro h
    obtain ⟨⟨u,x⟩,hp,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨pair f x u,(box_iff ..).mpr (mem_product.mp hp).symm,rfl⟩

def revertP (Z h c F : R) := Z*(c^3*F-h)

theorem Twist.region (ht : Twist n Z h) (hc : c ∈ M l) (hl : 3*l ≤ n)
    (hcop : IsCoprime c h) (hb : b ≠ 0) (hw : w.natDegree ≤ n/3)
    (hbd : b.natDegree ≤ n/3) (he : form f w b = h) :
    Region n l f Z c w b (active f (n-3*l)) (fixed f (n-3*l)) := by
  obtain ⟨hx,hu,ha⟩ := box_ranges (n-3*l) f
  have hm : (n-3*l)/3 = n/3-l := by omega
  have hf : ∀ u ∈ fixed f (n-3*l), ∀ x ∈ active f (n-3*l), form f x u ∈ M (n-3*l) :=
    fun u hu x hx => (G_box (ok_sub ht.okn hl)).mpr ((box_iff ..).mpr ⟨hx,hu⟩)
  refine ⟨hc,ht.zn,ht.zd,hb,hbd,hw,by rw [he]; exact hcop,
    fun _ h => vMono (hx h) (by omega),fun _ h => vMono (hu h) (by omega),
    fun _ h _ h' => ha _ h _ (vMono h' (by omega)),hf,?_⟩
  intro u hu x hx
  rw [value_eq,he,ht.cube]
  exact ht.back _ (peel_monic hc (hf _ hu _ hx) hl)

def doubleTerm (n l : ℕ) (Z h c d : R) : ℝ :=
  ∑ F ∈ flat (n-3*l) with d ∣ revertP Z h c F, mu F*mu (revertP Z h c F)

theorem double_sum (ht : Twist n Z h) (hc : c ∈ M l) (hcop : IsCoprime c h)
    (hl : Band n k r l D) :
    ∑ d ∈ sfM D, |doubleTerm n l Z h c d| ≤ (3:ℝ)^(size n-14*k) := by
  obtain ⟨f,w,b,hb,hw,hbd,he⟩ := ht.orient
  have hlen : 3*l ≤ n := by have := hl.slack; have := hl.width; omega
  have hreg := ht.region hc hlen hcop hb hw hbd he
  have hv (u x : R) : revertP Z h c (form f x u) = value f Z c w b u x := by
    rw [value_eq,ht.cube,he,revertP]
  refine le_trans ?_ (hreg.bound hl)
  rw [sum_comm (s := fixed f (n-3*l))]
  refine sum_le_sum fun d _ => ?_
  rw [doubleTerm,sum_filter,compose_flat (ok_sub ht.okn hlen) f,sum_image (compose_inj _).injOn,
    sum_product]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun u _ => ?_
  simp only [piece,sum_filter,hv,compose]
  exact le_rfl

theorem fixed_params (r : ℕ) (hr : 1 ≤ r) :
    ∃ K : ℕ, ∀ n k : ℕ, K ≤ k → 0 < n → n < r*r*(k+1) →
      FixedHyp n k r (2*(r*k)) ∧ MomentOK n r k := by
  let W := r*r
  have hW : 0 < W := Nat.mul_pos hr hr
  have hR : (1:ℝ) ≤ 33*(r:ℝ) := by
    exact_mod_cast (show 1 ≤ 33*r by omega)
  let ε : ℝ := 1 / W
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨B,_,hB⟩ := FullMoment.distinct_weight _ (ε/10) hR (by positivity)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt B (show (1:ℝ) < 3 by norm_num)
  obtain ⟨K,hK⟩ := uniform_params r W hW
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (max (2*r) (r^(2*r))) (show (1:ℕ) < 3 by decide)
  refine ⟨K+2*b+a+1,fun n k hk hn hu => ?_⟩
  obtain ⟨hs,hm⟩ := hK n k (by omega) hn hu
  have h₁ := ha.le.trans (nPow (show a ≤ k by omega))
  refine ⟨⟨hs,hr,?_,(le_max_left _ _).trans h₁,(le_max_right _ _).trans h₁,?_⟩,hm⟩
  · rw [show 2*(r*k)*r = r*r*(k+k) by ring]
    exact hu.le.trans (Nat.mul_le_mul_left _ (by omega))
  intro p hp hd
  have he : ε*n ≤ 2*k := rate_eps hW (by omega) hu
  have he' : ε/10*(p.natDegree:ℝ) ≤ ((k-b:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have h₁ : (p.natDegree:ℝ) ≤ n := by exact_mod_cast hd
    have h₂ : 2*(b:ℝ) ≤ k := by exact_mod_cast (show 2*b ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_left h₁ hε.le]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) he'
  rw [Real.rpow_natCast] at h
  refine (hB p hp).trans ((mul_le_mul hb.le h (by positivity) (by positivity)).trans ?_)
  rw [← pow_add,Nat.add_sub_of_le (show b ≤ k by omega)]

structure Rates (n r k : ℕ) : Prop where
  fixed : FixedHyp n k r (2*(r*k))
  mom : MomentOK n r k
  huge : 1000000 ≤ r
  low : r*(r*k) ≤ n
  high : n < r*r*(k+1)

theorem Rates.small (h : Rates n r k) : Small n k := h.fixed.small
theorem Rates.slack (h : Rates n r k) : 1000000*(r*k) ≤ n :=
  (Nat.mul_le_mul_right _ h.huge).trans h.low

theorem Rates.more (h : Rates n r k) : 1000000*k ≤ n := by
  have := Nat.le_mul_of_pos_left k h.fixed.pos
  have := h.slack
  omega

theorem Rates.band (h : Rates n r k) (hw : l ≤ k)
    (hd : D+100000*(r*k) ≤ n/3) : Band n k r l D :=
  ⟨h.fixed,by have := h.huge; omega,hw,hd⟩

theorem rate_choice (r : ℕ) (hr : 1000000 ≤ r) :
    ∃ (ν : ℝ) (n₀ : ℕ), 0 < ν ∧ ∀ n ≥ n₀, ∃ k, Rates n r k ∧ ν*n ≤ k := by
  have hrp : 0 < r := by omega
  have hW := Nat.mul_pos hrp hrp
  obtain ⟨K,hK⟩ := fixed_params r hrp
  refine ⟨(1/((r*r:ℕ):ℝ))/2,(K+1)*(r*r),by positivity,?_⟩
  intro n hn
  let k := n/(r*r)
  have hk : K+1 ≤ k := (Nat.le_div_iff_mul_le hW).mpr hn
  have hl : r*(r*k) ≤ n := (mul_assoc r r k).symm.le.trans (Nat.mul_div_le _ _)
  have hu : n < r*r*(k+1) := Nat.lt_mul_div_succ n hW
  have hnp := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos K) hW) hn
  obtain ⟨hs,hm⟩ := hK n k (by omega) hnp hu
  exact ⟨k,⟨hs,hm,hr,hl,hu⟩,by linarith [rate_eps hW (show 1 ≤ k by omega) hu]⟩

theorem double_gap {η : ℝ} (hη : 0 < η) (hr : 1000000 ≤ (r:ℝ)*η)
    (h : Rates n r k) (hd : (D:ℝ) ≤ (n:ℝ)/3-η*n) :
    D + 100000*(r*k) ≤ n/3 := by
  have h₁ : 1000000*((r*k:ℕ):ℝ) ≤ η*n := by
    have h₂ := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (r*k))
    have h₃ : (r:ℝ)*((r*k:ℕ):ℝ) ≤ n := by exact_mod_cast h.low
    exact h₂.trans (by rw [mul_comm (r:ℝ),mul_assoc]; exact mul_le_mul_of_nonneg_left h₃ hη.le)
  have hh : (3:ℝ)*D+3000000*((r*k:ℕ):ℝ) ≤ n := by linarith
  have h' : 3*D+3000000*(r*k) ≤ n := by exact_mod_cast hh
  omega

theorem double_result (η : ℝ) (hη : 0 < η) (_hη : η < 1/10) :
    ∃ (ν cη C₀ : ℝ), 0 < ν ∧ 0 < cη ∧ 0 < C₀ ∧ ∃ n₀ : ℕ,
      ∀ (n l D : ℕ) (e : ZMod 3) (h c : R),
      n₀ ≤ n → ok n → e ≠ 0 → valid n e h → slots h →
      c.Monic → c.natDegree = l → IsCoprime c h → (l:ℝ) ≤ ν*n → 3*l < n →
      (D:ℝ) ≤ (n:ℝ)/3-η*n →
      ∑ d ∈ sfM D, |doubleTerm n l (C e) h c d| ≤
        C₀*(3:ℝ)^((size n:ℝ)-2*l-cη*n) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 1000000 (1000000/η))
  have hr' : 1000000 ≤ r := by exact_mod_cast (le_max_left _ _).trans hr.le
  have hη' := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hr.le)
  obtain ⟨ν,n₀,hν,hN⟩ := rate_choice r hr'
  refine ⟨ν,ν,1,hν,hν,one_pos,n₀,?_⟩
  intro n l D e h c hn ho he hh hf hc hd hp hl _ hD
  obtain ⟨k,hk,hνk⟩ := hN n hn
  have hw : l ≤ k := by exact_mod_cast hl.trans hνk
  have hs := hk.band hw (double_gap hη hη' hk hD)
  refine (double_sum (twist ho he hh hf) (mMem.mpr ⟨hc,hd⟩) hp hs).trans ?_
  have hi : 14*k ≤ size n := by have := size_low n; have := hk.more; omega
  rw [one_mul,← Real.rpow_natCast,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (l:ℝ) ≤ k := by exact_mod_cast hw
  linarith

end SliceShift
