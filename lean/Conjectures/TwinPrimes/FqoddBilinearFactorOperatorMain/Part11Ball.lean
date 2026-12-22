import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part10ReduceGcd
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part06Layer
import Conjectures.TwinPrimes.FqoddExtractAndDetEquiv
-- SPDX-License-Identifier: Apache-2.0

-- Ball
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {D F G T : K[X]} {n j l : ℕ}

lemma length_mul (hd : D ≠ 0) :
    (D*T).degree < ↑n ↔ T.degree < ↑(n-D.natDegree) := by
  by_cases h : T=0
  · simp [h]
  rw [degree_eq_natDegree (mul_ne_zero hd h),natDegree_mul hd h,degree_eq_natDegree h]
  norm_cast
  omega

lemma agree_add_mul (hd : D ≠ 0) :
    Agree D n l (G+D*T) G ↔ T.degree < ↑(n-l-D.natDegree) := by
  simp only [Agree,add_sub_cancel_left,dvd_mul_right,true_and,length_mul hd]

variable [Fintype K] [DecidableEq K]

def ball (K : Type) [Field K] [Fintype K] (d : ℕ) :=
  (@Finset.image (Fin d → K) (K[X]) (Classical.decEq _)
    (fun x => ((degreeLTEquiv K d).symm x).val) univ)

omit [DecidableEq K] in
lemma mem_ball : T ∈ ball K n ↔ T.degree < ↑n := by
  let _ := Classical.decEq (K[X])
  rw [ball,mem_image,←mem_degreeLT]
  constructor
  · rintro ⟨x,_,rfl⟩;exact Subtype.property _
  intro h
  exact ⟨degreeLTEquiv K _ ⟨_,h⟩,mem_univ _,congrArg Subtype.val
    ((degreeLTEquiv K n).symm_apply_apply ⟨_,h⟩)⟩

omit [DecidableEq K] in
lemma ball_card (K : Type) [Field K] [Fintype K] (n : ℕ) :
    (ball K n).card = Fintype.card K ^ n := by
  let _ := Classical.decEq (K[X])
  rw [ball,card_image_of_injective _ (show Function.Injective
    (fun x => ((degreeLTEquiv K n).symm x).val) from
    Subtype.val_injective.comp (degreeLTEquiv K n).symm.injective),card_univ]
  simp

lemma monic_perturb (hg : G ∈ monics K n) (ht : T.degree < ↑n) : G+T ∈ monics K n := by
  obtain ⟨u,hu,rfl⟩ := mem_form.mp hg
  exact mem_form.mpr ⟨u+T,(degreeLT K n).add_mem hu (mem_degreeLT.mpr ht),(add_assoc _ _ _).symm⟩

lemma class_image (hd : D ≠ 0) (hg : G ∈ monics K j) :
    classSet D G j l = (ball K (j-l-D.natDegree)).image (fun T => G+D*T) := by
  ext F
  rw [classSet,mem_filter,mem_image]
  constructor
  · rintro ⟨_,⟨T,ht⟩,h⟩
    rw [ht] at h
    exact ⟨T,mem_ball.mpr ((length_mul hd).mp h),by rw [←ht]; abel⟩
  rintro ⟨T,hT,rfl⟩
  have h := (length_mul hd).mpr (mem_ball.mp hT)
  exact ⟨monic_perturb hg (h.trans_le (by exact_mod_cast Nat.sub_le j l)),
    (agree_add_mul hd).mpr (mem_ball.mp hT)⟩

lemma class_card (hd : D ≠ 0) (hg : G ∈ monics K j) :
    (classSet D G j l).card = Fintype.card K ^ (j-l-D.natDegree) := by
  rw [class_image hd hg,card_image_of_injective _ (fun _ _ h =>
    mul_left_cancel₀ hd (add_left_cancel h)),ball_card]

end
end ShiftFactor

-- Bands
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {P H : K[X]} {d w n C : ℕ} {η : ℝ}

def band (H : K[X]) (w C : ℕ) :=
  (Ico w (C*w)).biUnion (freeLayer H)

lemma mem_band : P ∈ band H w C ↔
    primeP P ∧ w ≤ P.natDegree ∧ P.natDegree < C*w ∧ ¬ P ∣ H := by
  constructor
  · intro h
    obtain ⟨j,hj,hP⟩ := mem_biUnion.mp h
    obtain ⟨hp,rfl,hn⟩ := mem_freeLayer.mp hP
    exact ⟨hp,(mem_Ico.mp hj).1,(mem_Ico.mp hj).2,hn⟩
  · rintro ⟨hp,hl,hr,hn⟩
    exact mem_biUnion.mpr ⟨P.natDegree,mem_Ico.mpr ⟨hl,hr⟩,mem_freeLayer.mpr ⟨hp,rfl,hn⟩⟩

lemma primeMass_layer (H : K[X]) (d : ℕ) :
    primeMass (freeLayer H d) = ((freeLayer H d).card:ℝ)/(Fintype.card K:ℝ)^d := by
  unfold primeMass
  calc
    _ = ∑ _P ∈ freeLayer H d, 1/(Fintype.card K:ℝ)^d :=
      sum_congr rfl fun P hP => by rw [normP,(mem_freeLayer.mp hP).2.1]
    _ = _ := by simp [div_eq_mul_inv]

lemma primeMass_band (H : K[X]) (w C : ℕ) :
    primeMass (band H w C) = ∑ d ∈ Ico w (C*w), primeMass (freeLayer H d) := by
  unfold band primeMass
  refine sum_biUnion ?_
  intro i _ j _ hij
  exact disjoint_left.mpr fun P hi hj => hij ((mem_freeLayer.mp hi).2.1.symm.trans
    (mem_freeLayer.mp hj).2.1)

lemma primeMass_upper (H : K[X]) (hw : 1 ≤ w) (C : ℕ) :
    primeMass (band H w C) ≤ C := by
  rw [primeMass_band]
  calc
    _ ≤ ∑ _d ∈ Ico w (C*w), (1:ℝ)/w := by
      refine sum_le_sum fun d hd => ?_
      have h := (mem_Ico.mp hd).1
      rw [primeMass_layer,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)).trans
        (free_upper H (hw.trans h))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,←mul_div_assoc,mul_one,
        div_le_iff₀ (by positivity)]
      exact_mod_cast Nat.sub_le (C*w) w

structure Supply (H : K[X]) (n w : ℕ) (η : ℝ) : Prop where
  h0 : H ≠ 0
  hdeg : H.natDegree ≤ n
  low : 1 ≤ w
  pos : 0 < η
  small : η ≤ 1
  ample : (n:ℝ)+n^2 ≤ η*(Fintype.card K:ℝ)^(w/2)

omit [DecidableEq K] in
lemma Supply.mono (s : Supply H n w η) (h : w ≤ d) : Supply H n d η := by
  refine ⟨s.h0,s.hdeg,s.low.trans h,s.pos,s.small,s.ample.trans ?_⟩
  have h1 : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (Nat.div_le_div_right h)) s.pos.le

lemma Supply.lower (s : Supply H n w η) (hw : w ≤ d) (hd : d ≤ n) :
    (1-η)/d ≤ primeMass (freeLayer H d) := by
  let q := (Fintype.card K:ℝ)
  have h1 : 1 ≤ q := by unfold q; exact_mod_cast Fintype.card_pos (α:=K)
  have hd0 := s.low.trans hw
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hh : (H.natDegree:ℝ) ≤ n := by exact_mod_cast s.hdeg
  have hx : (H.natDegree:ℝ)+(d:ℝ)^2*q^(d/2) ≤ η*q^d := by
    calc
      _ ≤ ((n:ℝ)+n^2)*q^(d/2) := by
        rw [add_mul]
        exact add_le_add (hh.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)))
          (by gcongr)
      _ ≤ (η*q^(d/2))*q^(d/2) := mul_le_mul_of_nonneg_right (s.mono hw).ample (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,←pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) s.pos.le
  rw [primeMass_layer,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold q at hx
  linarith only [free_lower s.h0 hd0,hx]

end
end ShiftFactor

-- Spread
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

lemma log_harmonic_inc {w n : ℕ} (hw : 1 ≤ w) (hn : w ≤ n) :
    Real.log n - Real.log w ≤ ∑ d ∈ Ico w n, (1:ℝ)/d := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have h : (0:ℝ) < d := by exact_mod_cast hw.trans hd
    have hr : (0:ℝ) < (d+1:ℕ) := by positivity
    have hs := Real.log_le_sub_one_of_pos (div_pos hr h)
    rw [Real.log_div hr.ne' h.ne',Nat.cast_add_one,add_div,div_self h.ne'] at hs
    rw [sum_Ico_succ_top hd,Nat.cast_succ]
    linarith

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {H : K[X]} {w n C : ℕ} {η : ℝ}

lemma Supply.band_lower (s : Supply H n w η) (hC : 1 ≤ C) (hle : C*w ≤ n) :
    (1-η)*Real.log C ≤ primeMass (band H w C) := by
  have hp : 0 < (w:ℝ) := by exact_mod_cast s.low
  have hc : 0 < (C:ℝ) := by exact_mod_cast hC
  have hl := log_harmonic_inc s.low (Nat.le_mul_of_pos_left w hC)
  rw [Nat.cast_mul, Real.log_mul hc.ne' hp.ne',add_sub_cancel_right] at hl
  rw [primeMass_band]
  refine (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr s.small)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd₁,hd₂⟩ := mem_Ico.mp hd
  rw [←mul_div_assoc,mul_one]
  exact s.lower hd₁ (hd₂.le.trans hle)

def bands (H : K[X]) (w C i : ℕ) := band H ((8*C)^i*w) C

lemma bands_disjoint (H : K[X]) (w C : ℕ) :
    Pairwise (Function.onFun Disjoint (bands H w C)) := by
  have aux (i j : ℕ) (h : i < j) :
      Disjoint (bands H w C i) (bands H w C j) := by
    refine disjoint_left.mpr fun P hi hj => ?_
    have hle : C*((8*C)^i*w) ≤ (8*C)^j*w := by
      by_cases hc : C = 0
      · simp [hc]
      have h1 := Nat.pow_le_pow_right (by positivity : 0 < 8*C) h
      rw [pow_succ] at h1
      rw [←mul_assoc,mul_comm C]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (by omega : C ≤ 8*C)).trans h1)
    exact not_lt.mpr ((mem_band.mp hj).2.1.trans' hle) (mem_band.mp hi).2.2.1
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact aux i j h
  exact (aux j i h).symm

lemma primeMass_union {ι : Type*} {B : ι → Finset (K[X])} (h : Pairwise (Function.onFun Disjoint B))
    (J : Finset ι) : primeMass (J.biUnion B) = ∑ i ∈ J, primeMass (B i) := by
  unfold primeMass
  exact sum_biUnion (fun _ _ _ _ h' => h h')

end
end ShiftFactor

-- Block
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {H : K[X]} {m a b d r C n w : ℕ} {η : ℝ}

def packets (H : K[X]) (w C m : ℕ) (i : Fin m) := bands H w C i

structure Coverage (H : K[X]) (B : Fin m → Finset (K[X])) (a b : ℕ) (η L : ℝ) : Prop where
  supply : ∀ i, L ≤ primeMass (B i)
  separated : Pairwise (Function.onFun Disjoint B)
  nonneg : 0 ≤ L
  bound : η ≤ 4
  admissible : ∃ d r : ℕ, SieveBox H (univ.biUnion B) a b d r ∧
    16 * primeMass (univ.biUnion B) ≤ r ∧
    ∀ P ∈ univ.biUnion B, 16 ≤ η * normP P

lemma accumulates (s : Supply H n w η) (hC : 1 ≤ C) (hd : C*(8*C)^m*w ≤ d)
    (hdn : d ≤ n) (h8 : (8:ℝ) ≤ η*(Fintype.card K:ℝ)^w/2)
    (hfit : (2*(16*m*C)+1)*d ≤ min a b) :
    Coverage H (packets H w C m) a b η ((1-η)*Real.log C) := by
  have hw := s.low
  have h8c : 0 < 8*C := by positivity
  have h1 (i : Fin m) : w ≤ (8*C)^i.val*w :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have h2 (i : Fin m) : C*((8*C)^i.val*w) ≤ d := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right w (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right h8c i.isLt.le))).trans hd
  have hdis : Pairwise (Function.onFun Disjoint (packets H w C m)) :=
    fun i j hij => bands_disjoint H w C (show i.val ≠ j.val from fun e => hij (Fin.ext e))
  refine ⟨fun i => (s.mono (h1 i)).band_lower hC ((h2 i).trans hdn),hdis,
    mul_nonneg (sub_nonneg.mpr s.small) (Real.log_nonneg (by exact_mod_cast hC)),
    by linarith [s.small],d,16*m*C,?_⟩
  let J := univ.biUnion (packets H w C m)
  have hz : ∀ P ∈ J, primeP P ∧ ¬P ∣ H ∧ P.natDegree ≤ d ∧ 16 ≤ η * normP P := by
    intro P hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨hpp,hl,hh,hnd⟩ := mem_band.mp hi
    refine ⟨hpp,hnd,hh.le.trans (h2 i),?_⟩
    have hq : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
    exact (show 16 ≤ η*(Fintype.card K:ℝ)^w by linarith).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq ((h1 i).trans hl)) s.pos.le)
  refine ⟨⟨fun P hp => (hz P hp).1,fun P hp => (hz P hp).2.1,?_,
    fun P hp => (hz P hp).2.2.1,hfit⟩,?_,fun P hp => (hz P hp).2.2.2⟩
  · intro P hp
    have hv : 0 ≤ normP P := by unfold normP;positivity
    linarith [(hz P hp).2.2.2,mul_le_mul_of_nonneg_right s.small hv]
  · rw [primeMass_union hdis]
    have hl : (∑ i : Fin m, primeMass (packets H w C m i)) ≤ ∑ _i : Fin m, (C:ℝ) :=
      sum_le_sum fun i _ => primeMass_upper H (hw.trans (h1 i)) C
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
    push_cast
    linarith

end
end ShiftFactor

-- Miss
namespace ShiftFactor
open Finset Polynomial ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {H : K[X]} {m a b k : ℕ} {η L : ℝ} {B : Fin m → Finset (K[X])}

def few (B : Fin m → Finset (K[X])) (k : ℕ) (H A M : K[X]) :=
  (hits B (A*M-H)).card < k

def uncovered (B : Fin m → Finset (K[X])) (k : ℕ) (H : K[X]) (x : Quad (K[X])) :=
  few B k H x.1.1 x.2.1 ∧ few B k H x.1.1 x.2.2 ∧
  few B k H x.1.2 x.2.1 ∧ few B k H x.1.2 x.2.2

def misses (H : K[X]) (B : Fin m → Finset (K[X])) (a b k : ℕ) :=
  (space K a b).filter (uncovered B k H)

omit [Fintype K] [DecidableEq K] in
lemma hit_of_prime {P f : K[X]} {i : Fin m} (hp : P ∈ B i) (hd : P ∣ f) :
    i ∈ hits B f := mem_filter.mpr
  ⟨mem_univ _,card_pos.mpr ⟨P,mem_filter.mpr ⟨hp,hd⟩⟩⟩

lemma miss_witness {x : Quad (K[X])} (hx : x ∈ misses H B a b k) :
    ∃ J : Finset (Fin m), (m:ℝ)-4*k ≤ J.card ∧ x ∈ rare H (J.biUnion B) a b := by
  obtain ⟨hx,h1,h2,h3,h4⟩ := mem_filter.mp hx
  let S := hits B (x.1.1*x.2.1-H)
  let T := hits B (x.1.1*x.2.2-H)
  let U := hits B (x.1.2*x.2.1-H)
  let V := hits B (x.1.2*x.2.2-H)
  let W := (S ∪ T) ∪ (U ∪ V)
  refine ⟨univ \ W,?_,mem_filter.mpr ⟨hx,?_⟩⟩
  · have h : W.card ≤ 4*k := by
      have hc := (card_union_le (S ∪ T) (U ∪ V)).trans
        (Nat.add_le_add (card_union_le S T) (card_union_le U V))
      change S.card < k at h1
      change T.card < k at h2
      change U.card < k at h3
      change V.card < k at h4
      exact hc.trans (by omega)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,sub_le_iff_le_add]
    exact_mod_cast (show m ≤ m-W.card+4*k by omega)
  · intro P hP
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hP
    have hn := (mem_sdiff.mp hi).2
    simp only [W,mem_union,not_or] at hn
    exact ⟨fun hd => hn.1.1 (hit_of_prime hp hd),fun hd => hn.1.2 (hit_of_prime hp hd),
      fun hd => hn.2.1 (hit_of_prime hp hd),fun hd => hn.2.2 (hit_of_prime hp hd)⟩

theorem Coverage.one (cov : Coverage H B a b η L) {J : Finset (Fin m)}
    (hj : (m:ℝ)-4*k ≤ J.card) :
    ((rare H (J.biUnion B) a b).card:ℝ) ≤
      2*(Fintype.card K:ℝ)^(2*(a+b))*Real.exp (-(4-η)*((m:ℝ)-4*k)*L) := by
  obtain ⟨d,r,box,hr,he⟩ := cov.admissible
  have hs : J.biUnion B ⊆ univ.biUnion B := biUnion_subset_biUnion_of_subset_left B (subset_univ _)
  have hr' : 16*primeMass (J.biUnion B) ≤ r := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hr
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by unfold normP;positivity
  have hl : ((m:ℝ)-4*k)*L ≤ primeMass (J.biUnion B) := by
    rw [primeMass_union cov.separated]
    have h0 := sum_le_sum (s:=J) (fun i _ => cov.supply i)
    rw [sum_const,nsmul_eq_mul] at h0
    exact (mul_le_mul_of_nonneg_right hj cov.nonneg).trans h0
  refine ((box.sub hs).saving hr' (fun P hp => he P (hs hp))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr (sub_nonneg.mpr cov.bound))

end
end ShiftFactor

-- Low
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {H : K[X]} {m a b k : ℕ} {η L : ℝ} {B : Fin m → Finset (K[X])}

theorem Coverage.total (cov : Coverage H B a b η L) (k : ℕ) :
    ((misses H B a b k).card:ℝ) ≤ (2:ℝ)^m *
      (2*(Fintype.card K:ℝ)^(2*(a+b))*Real.exp (-(4-η)*((m:ℝ)-4*k)*L)) := by
  let D := (univ : Finset (Finset (Fin m))).filter fun J => (m:ℝ)-4*k ≤ J.card
  let S (J : Finset (Fin m)) := rare H (J.biUnion B) a b
  have hs : misses H B a b k ⊆ D.biUnion S := by
    intro x hx
    obtain ⟨J,hj,hx⟩ := miss_witness hx
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨mem_univ _,hj⟩,hx⟩
  have hcnt : ((misses H B a b k).card : ℝ) ≤ ∑ J ∈ D, ((S J).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  refine hcnt.trans ((sum_le_sum (fun J hJ => cov.one (k:=k) (J:=J)
    (mem_filter.mp (show J ∈ D from hJ)).2)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hd : D.card ≤ 2^m := (card_filter_le _ _).trans_eq (by simp)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)

def entryProd (M : K[X] → K[X] → ℝ) (z : Quad (K[X])) :=
  M z.1.1 z.2.1 * M z.1.2 z.2.1 * (M z.1.1 z.2.2 * M z.1.2 z.2.2)

lemma rect_expand (M : K[X] → K[X] → ℝ) (a b : ℕ) :
    rect (monics K a) (monics K b) M = ∑ z ∈ space K a b, entryProd M z := by
  simp only [rect,row,sq,sum_mul_sum,space,sum_product,entryProd]

omit [Fintype K] [DecidableEq K] in
lemma entry_bound {M : K[X] → K[X] → ℝ} (h : ∀ x y, |M x y| ≤ 1)
    (z : Quad (K[X])) : entryProd M z ≤ 1 := by
  refine (le_abs_self _).trans ?_
  simp only [entryProd,abs_mul]
  have aux {x y : ℝ} (hx : x ≤ 1) (hp : 0 ≤ y) (hy : y ≤ 1) : x*y ≤ 1 :=
    (mul_le_mul_of_nonneg_right hx hp).trans (by rwa [one_mul])
  exact aux (aux (h _ _) (abs_nonneg _) (h _ _)) (by positivity)
    (aux (h _ _) (abs_nonneg _) (h _ _))

lemma rect_few {M : K[X] → K[X] → ℝ} (h : ∀ x y, |M x y| ≤ 1) :
    rect (monics K a) (monics K b) (mask (few B k H) M) ≤ (misses H B a b k).card := by
  rw [rect_expand]
  let I := misses H B a b k
  have he : (I.card:ℝ) = ∑ _z ∈ I, (1:ℝ) := by simp
  change _ ≤ (I.card:ℝ)
  rw [he]
  unfold I misses
  rw [sum_filter]
  refine sum_le_sum fun z _ => ?_
  by_cases h₁ : few B k H z.1.1 z.2.1
  · by_cases h₂ : few B k H z.1.1 z.2.2
    · by_cases h₃ : few B k H z.1.2 z.2.1
      · by_cases h₄ : few B k H z.1.2 z.2.2
        · simpa [uncovered,entryProd,mask,h₁,h₂,h₃,h₄] using entry_bound h z
        · simp [uncovered,entryProd,mask,h₄]
      · simp [uncovered,entryProd,mask,h₃]
    · simp [uncovered,entryProd,mask,h₂]
  · simp [uncovered,entryProd,mask,h₁]

end
end ShiftFactor
