import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part29Room
-- SPDX-License-Identifier: Apache-2.0

-- Gram
namespace ShiftFactor
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {I J : Type} {S : Finset I} {T : Finset J} {A : I → J → ℂ} {C : ℝ}

lemma schur_mixed {D : I → J → ℝ} (hp : ∀ i ∈ S, ∀ j ∈ T, 0 ≤ D i j)
    (hr : ∀ i ∈ S, ∑ j ∈ T, D i j ≤ C) (hc : ∀ j ∈ T, ∑ i ∈ S, D i j ≤ C)
    (x : I → ℝ) (y : J → ℝ) :
    2*(∑ i ∈ S, ∑ j ∈ T, x i*y j*D i j) ≤ C*((∑ i ∈ S, x i^2)+∑ j ∈ T, y j^2) := by
  simp only [mul_sum]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, (x i^2*D i j+y j^2*D i j) := by
      exact sum_le_sum fun i hi => sum_le_sum fun j hj => by
        rw [←mul_assoc,←add_mul]
        exact mul_le_mul_of_nonneg_right mixed_two (hp i hi j hj)
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [mul_add,mul_sum,mul_sum]
      refine add_le_add (sum_le_sum fun i hi => ?_) ?_
      · rw [←mul_sum,mul_comm C]
        exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)
      rw [sum_comm]
      exact sum_le_sum fun j hj => by
        rw [←mul_sum,mul_comm C]
        exact mul_le_mul_of_nonneg_left (hc j hj) (sq_nonneg _)

def gram (T : Finset J) (A : I → J → ℂ) (i k : I) := ∑ j ∈ T, A i j * conj (A k j)
def applyC (S : Finset I) (A : I → J → ℂ) (u : I → ℂ) (j : J) := ∑ i ∈ S, u i*A i j

lemma gram_flip (T : Finset J) (A : I → J → ℂ) (i k : I) :
    ‖gram T A k i‖=‖gram T A i k‖ := by
  rw [←Complex.norm_conj (gram T A k i),gram,gram,map_sum]
  exact congrArg norm (sum_congr rfl fun j _ => by simp [mul_comm])

lemma gram_energy (S : Finset I) (T : Finset J) (A : I → J → ℂ) (u : I → ℂ) :
    (mass T (applyC S A u):ℂ) =
      ∑ i ∈ S, ∑ k ∈ S, u i*conj (u k)*gram T A i k := by
  unfold mass
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ j ∈ T, ∑ i ∈ S, ∑ k ∈ S, u i*conj (u k)*(A i j*conj (A k j)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_pow,←Complex.mul_conj',applyC,map_sum,sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [map_mul];ring
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [sum_comm];simp_rw [gram,mul_sum]

lemma gram_bound (h : ∀ i ∈ S, ∑ k ∈ S, ‖gram T A i k‖ ≤ C) (u : I → ℂ) :
    mass T (applyC S A u) ≤ C*mass S u := by
  have h1 (k) (hk : k ∈ S) : ∑ i ∈ S, ‖gram T A i k‖ ≤ C := by
    rw [sum_congr rfl (g:=fun i => ‖gram T A k i‖) fun i _ => gram_flip T A k i]
    exact h k hk
  have h2 := schur_mixed (D:=fun i k => ‖gram T A i k‖) (fun _ _ _ _ => norm_nonneg _) h h1
    (fun i => ‖u i‖) (fun i => ‖u i‖)
  rw [←Real.norm_of_nonneg (mass_nonneg _ _),←Complex.norm_real,gram_energy]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  unfold mass
  linarith only [h2]

end
end ShiftFactor

-- MonicWave
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {s : ℕ}

def turn (a : Bool) (P : K[X]) := if a then -P else P

def monWave (s : ℕ) (a : Bool) (P : K[X]) (ω : Freq K s) := wave ω (turn a P)

lemma mon_gram (a : Bool) {P Q : K[X]} (hp : P ∈ monics K s) (hq : Q ∈ monics K s) :
    gram (dual (Digits K s)) (monWave s a) P Q =
      if P=Q then (Fintype.card K:ℂ)^s else 0 := by
  unfold gram monWave
  simp_rw [←wave_sub]
  cases a
  · simp only [turn,Bool.false_eq_true,ite_false,wave_orth (ball_diff hp hq),sub_eq_zero]
  simp only [turn,ite_true,neg_sub_neg,wave_orth (ball_diff hq hp),sub_eq_zero,eq_comm]

lemma mon_gram_bound (a : Bool) {P : K[X]} (hp : P ∈ monics K s) :
    ∑ Q ∈ monics K s, ‖gram (dual (Digits K s)) (monWave s a) P Q‖ ≤
      (Fintype.card K:ℝ)^s := by
  rw [sum_eq_single_of_mem P hp,mon_gram a hp hp,ite_eq_left rfl,norm_pow,Complex.norm_natCast]
  intro Q hq hn
  rw [mon_gram a hp hq,ite_eq_right (Ne.symm hn),norm_zero]

def monoFT (s : ℕ) (a : Bool) (f : K[X] → ℝ) (ω : Freq K s) :=
  ∑ P ∈ monics K s, monWave s a P ω * f P

lemma mono_mass (a : Bool) (f : K[X] → ℝ) (T : Finset (Freq K s)) :
    ∑ ω ∈ T, ‖monoFT s a f ω‖^2 ≤
      (Fintype.card K:ℝ)^s * ∑ P ∈ monics K s, f P^2 := by
  let v := fun P => (f P:ℂ)
  have he : monoFT s a f = applyC (monics K s) (monWave s a) v :=
    funext fun _ => sum_congr rfl fun _ _ => mul_comm ..
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (show T ⊆ dual (Digits K s) from fun _ _ => mem_dual _)
    (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (gram_bound (fun _ hp => mon_gram_bound a hp) v).trans_eq ?_
  simp [mass,v]

lemma transform_mass {I : Type} (U : Finset I) (a : Bool) (f : I → K[X] → ℝ)
    (T : Finset (Freq K s)) :
    ∑ ω ∈ T, mass U (fun i => monoFT s a (f i) ω) ≤
      (Fintype.card K:ℝ)^s * ∑ i ∈ U, ∑ P ∈ monics K s, f i P^2 := by
  unfold mass
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ _ => mono_mass ..

end
end ShiftFactor

-- WaveGram
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

lemma gram_bilinear {I J : Type} {S : Finset I} {T : Finset J} {A : I → J → ℂ} {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ i ∈ S, ∑ k ∈ S, ‖gram T A i k‖ ≤ B^2)
    (u : I → ℂ) (v : J → ℂ) :
    2*‖∑ i ∈ S, ∑ j ∈ T, A i j * (u i*v j)‖ ≤ B*(mass S u+mass T v) := by
  have he : (∑ i ∈ S, ∑ j ∈ T, A i j*(u i*v j)) = ∑ j ∈ T, applyC S A u j*v j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by
      rw [applyC,sum_mul];exact sum_congr rfl fun i _ => by ring
  rw [he]
  have hu := mass_nonneg S u
  have hv := mass_nonneg T v
  have h1 : ‖∑ j ∈ T, applyC S A u j*v j‖^2 ≤ B^2 * mass S u * mass T v := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
    simp only [norm_mul]
    exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul_of_nonneg_right (gram_bound h u) hv)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2^2)).trans
    (by nlinarith only [mul_nonneg (sq_nonneg B) (sq_nonneg (mass S u-mass T v))])

namespace Frame
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {f : Frame K} {s l h : ℕ}
  {ω : Freq K s} {u v : Point K}

def twistArea (ω : Freq K s) (u v : Point K) := wave ω (area u v)

lemma deck_translate (hv : v ∈ f.slab s) (g : Point K → ℂ) :
    ∑ z ∈ f.deck s, g (z+v) = ∑ z ∈ f.deck s, g z := by
  refine sum_bij (fun z _ => z+v) (fun z h => f.moved h hv)
    (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
  intro z hz
  exact ⟨z-v,by simpa [sub_eq_add_neg] using f.moved hz (f.slab_sub (f.slab_zero s) hv),
    sub_add_cancel ..⟩

lemma gram_vanish (hu : u ∈ f.deck s) (hv : v ∈ f.deck s)
    (hn : u-v ∉ f.radical s ω) : gram (f.deck s) (twistArea ω) u v=0 := by
  rw [mem_radical,and_iff_right (f.diff hu hv)] at hn
  push Not at hn
  obtain ⟨w,hw,hne⟩ := hn
  have he (z : Point K) : twistArea ω u z * conj (twistArea ω v z)=wave ω (area (u-v) z) := by
    rw [twistArea,twistArea,area_sub_left,wave_sub]
  rw [gram,sum_congr rfl (fun z _ => he z)]
  have ht := deck_translate hw (fun z => wave ω (area (u-v) z))
  simp only [area_add,wave_add,←sum_mul] at ht
  exact by_contra fun hn => hne (mul_left_cancel₀ hn (ht.trans (mul_one _).symm))

lemma gram_row (hb : f.balanced s h) (ht : h+h<s) (hl : l ≤ h) (hm : ω ∉ majors K s l)
    (hu : u ∈ f.deck s) :
    ∑ v ∈ f.deck s, ‖gram (f.deck s) (twistArea ω) u v‖ ≤ ((Fintype.card K:ℝ)^(s-l))^2 := by
  let T := (f.deck s).filter fun v => u-v ∈ f.radical s ω
  have hc : T.card ≤ Fintype.card K^(s-2*l) :=
    (card_le_card_of_injOn (fun v => u-v) (fun _ hv => (mem_filter.mp hv).2)
      (fun _ _ _ _ h => sub_right_injective h)).trans (radical_count hb ht hl hm)
  have he (v) (hv : v ∈ f.deck s) (hn : v ∉ T) :
      ‖gram (f.deck s) (twistArea ω) u v‖ = 0 := by
    rw [gram_vanish hu hv (fun h => hn (mem_filter.mpr ⟨hv,h⟩)),norm_zero]
  rw [←sum_subset (filter_subset _ _) he]
  refine (sum_le_sum (g:=fun _ => (Fintype.card K:ℝ)^s) ?_).trans ?_
  · intro v _
    refine (norm_sum_le _ _).trans ?_
    simp [twistArea,wave_norm,f.deck_card]
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
    (T.card:ℝ) ≤ (Fintype.card K:ℝ)^(s-2*l)) (by positivity)).trans_eq ?_
  rw [←pow_add,←pow_mul,show s-2*l+s=(s-l)*2 by omega]

end Frame

end
end ShiftFactor

-- Signal
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {s l h : ℕ} {f : Frame K}

def minorWave (K : Type) [Field K] [Fintype K] [DecidableEq K] (s l : ℕ) :=
  minor (major K s l)

def outside (K : Type) [Field K] [Fintype K] [DecidableEq K] (s l : ℕ) :=
  dual (Digits K s) \ majors K s l

lemma minor_sum {t : K[X]} (ht : t ∈ ball K s) (l : ℕ) :
    minorWave K s l t * (Fintype.card K:ℝ)^s =
      ∑ ω ∈ outside K s l, (wave ω t).re := by
  rw [minorWave,major,minor_project _ ht,project,div_mul_cancel₀ _ (by positivity)];rfl

lemma signal_term (s : ℕ) (t : K[X]) (u v : K[X] → ℝ) (ω : Freq K s) :
    ∑ B ∈ monics K s, ∑ A ∈ monics K s, (wave ω (t-(B-A))).re*(u B*v A) =
      (wave ω t * (monoFT s true u ω * monoFT s false v ω)).re := by
  rw [monoFT,monoFT,sum_mul_sum]
  simp only [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun B _ => sum_congr rfl fun A _ => ?_
  rw [show t-(B-A)=t+(-B)+A by abel,wave_add,wave_add]
  have he : (wave ω t * wave ω (-B) * wave ω A).re * (u B*v A) =
      ((wave ω t * wave ω (-B) * wave ω A) * ((u B*v A:ℝ):ℂ)).re := by
    conv => rhs;rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [he,Complex.ofReal_mul]
  simp only [monWave,turn,ite_true,Bool.false_eq_true,ite_false]
  congr 1
  ring

lemma signal_sum {t : K[X]} (ht : t ∈ ball K s) (l : ℕ) (u v : K[X] → ℝ) :
    (∑ B ∈ monics K s, ∑ A ∈ monics K s, minorWave K s l (t-(B-A))*(u B*v A)) *
      (Fintype.card K:ℝ)^s =
    ∑ ω ∈ outside K s l, (wave ω t * (monoFT s true u ω * monoFT s false v ω)).re := by
  simp_rw [←signal_term,sum_mul]
  rw [sum_comm (s:=outside K s l)]
  refine sum_congr rfl fun B hb => ?_
  rw [sum_comm (s:=outside K s l)]
  exact sum_congr rfl fun A ha => by rw [mul_right_comm,minor_sum (ball_sub ht (ball_diff hb ha)),sum_mul]

namespace Frame

def signal (f : Frame K) (s : ℕ) (u v : Point K → K[X] → ℝ) (ω : Freq K s) :=
  ∑ x ∈ f.deck s, ∑ y ∈ f.deck s, twistArea ω x y * (monoFT s true (u x) ω * monoFT s false (v y) ω)

def scalar (f : Frame K) (s l : ℕ) (u v : Point K → K[X] → ℝ) :=
  ∑ x ∈ f.deck s, ∑ y ∈ f.deck s, ∑ B ∈ monics K s, ∑ A ∈ monics K s,
    minorWave K s l (area x y-(B-A))*(u x B*v y A)

lemma scalar_eq (f : Frame K) (s l : ℕ) (u v : Point K → K[X] → ℝ) :
    f.scalar s l u v * (Fintype.card K:ℝ)^s =
      ∑ ω ∈ outside K s l, (f.signal s u v ω).re := by
  rw [scalar,sum_mul]
  simp only [signal,Complex.re_sum]
  rw [sum_comm (s:=outside K s l)]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_mul,sum_comm (s:=outside K s l)]
  exact sum_congr rfl fun y hy => signal_sum (f.deck_area hx hy) l _ _

end Frame

end
end ShiftFactor

-- Scalar
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

namespace Frame
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {s l h : ℕ} {f : Frame K}

def spend (f : Frame K) (s : ℕ) (u : Point K → K[X] → ℝ) :=
  ∑ x ∈ f.deck s, ∑ P ∈ monics K s, (u x P)^2

lemma signal_charge (hb : f.balanced s h) (ht : h+h<s) (hl : l ≤ h)
    (u v : Point K → K[X] → ℝ) (ω : Freq K s) (hm : ω ∈ outside K s l) :
    2*|(f.signal s u v ω).re| ≤ (Fintype.card K:ℝ)^(s-l) *
      (mass (f.deck s) (fun i => monoFT s true (u i) ω)+mass (f.deck s) (fun i => monoFT s false (v i) ω)) :=
  (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (gram_bilinear (by positivity) (fun _ hx => gram_row hb ht hl (mem_sdiff.mp hm).2 hx) _ _)

theorem scalar_bound (hb : f.balanced s h) (ht : h+h<s) (hl : l ≤ h)
    (u v : Point K → K[X] → ℝ) :
    2*|f.scalar s l u v| ≤ (Fintype.card K:ℝ)^(s-l)*(f.spend s u+f.spend s v) := by
  let Y := (Fintype.card K:ℝ)^s
  have hy : 0 < Y := by unfold Y; positivity
  apply le_of_mul_le_mul_right _ hy
  rw [mul_assoc 2,←abs_of_pos hy,←abs_mul,show Y=(Fintype.card K:ℝ)^s from rfl,f.scalar_eq]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (signal_charge hb ht hl u v)).trans ?_
  rw [←mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (transform_mass (f.deck s) true u (outside K s l)) (transform_mass (f.deck s) false v (outside K s l)))
      (by positivity)).trans_eq ?_
  rw [←mul_add,mul_comm ((Fintype.card K:ℝ)^s),←mul_assoc,abs_of_pos (by positivity)]
  rfl

end Frame

abbrev Site (K : Type) [Field K] := Point K × K[X]

def beam (K : Type) [Field K] [Fintype K] [DecidableEq K] (s l : ℕ) (x y : Site K) :=
  minorWave K s l (area x.1 y.1-(x.2-y.2))

def FormBound {I : Type} (S : Finset I) (M : I → I → ℝ) (B : ℝ) :=
  ∀ u v : I → ℝ, 2*|∑ i ∈ S, ∑ j ∈ S, M i j*(u i*v j)| ≤
    B*((∑ i ∈ S, u i^2) + ∑ j ∈ S, v j^2)

namespace Frame
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {s l h : ℕ} {f : Frame K}

theorem beam_bound (hb : f.balanced s h) (ht : h+h<s) (hl : l ≤ h) :
    FormBound (f.deck s ×ˢ monics K s) (beam K s l) ((Fintype.card K:ℝ)^(s-l)) := by
  intro u v
  simp only [sum_product]
  refine le_trans ?_ (scalar_bound hb ht hl (fun x P => u (x,P)) (fun y P => v (y,P)))
  refine le_of_eq (congrArg (fun a : ℝ => 2*|a|) ?_)
  unfold scalar
  exact sum_congr rfl fun _ _ => sum_comm

end Frame

end
end ShiftFactor

-- Chart
namespace ShiftFactor.Frame
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {f : Frame K} {s d y h : ℕ}
  {D : K[X]} {u v z w : Point K}

def follow (f : Frame K) (z w : Point K) (hz : (f.form z).Monic) : Frame K :=
  ⟨f.form z,f.form w,hz⟩

def pivot (z w : Point K) (D : K[X]) (v : Point K) : Point K :=
  (area v w,area z v/D)

def repels (f : Frame K) (z : Point K) (M : K[X]) (h : ℕ) :=
  ∀ v, area z v=M → f.form v ∉ ball K (f.height-h)

def openAt (f : Frame K) (z : Point K) (D : K[X]) (y h : ℕ) :=
  ∀ b ∈ ball K h, b ≠ 0 → f.repels z (D*b) (y-h)

omit [Fintype K] [DecidableEq K] in
lemma follow_form (f : Frame K) (z w : Point K) (hz : (f.form z).Monic) (v : Point K) :
    (f.follow z w hz).form v = f.form (combine z w v) := by
  rw [combine,f.form_add,f.form_mul,f.form_mul]
  change f.form z*v.1+f.form w*v.2=_;ring

lemma follow_height (hz : z ∈ f.deck s) (w : Point K) :
    (f.follow z w (mem_monics.mp (f.mem_deck.mp hz).2).1).height=f.height :=
  (mem_monics.mp (f.mem_deck.mp hz).2).2

lemma openAt.balanced (ha : f.openAt z D y h) (hz : z ∈ f.deck s) (hw : area z w=1) :
    (f.follow z (D • w) (mem_monics.mp (f.mem_deck.mp hz).2).1).balanced y h := by
  intro v hn hv
  rw [follow_height hz,follow_form]
  apply ha _ hv hn
  rw [combine,area_add,area_mul,area_self,mul_zero,zero_add,area_mul,area_mul,hw,mul_one,mul_comm]

omit [Fintype K] in
lemma pivot_back (hw : area z w=1) (he : D ∣ area z v) :
    combine z (D • w) (pivot z w D v)=v := by
  change area v w • z + (area z v/D) • (D • w) = v
  have h : D*(area z v/D)=area z v := by
    by_cases hd : D=0
    · subst D;rw [zero_mul,(zero_dvd_iff.mp he)]
    exact EuclideanDomain.mul_div_cancel' hd he
  rw [smul_smul,mul_comm,h]
  exact (combine_coords hw v).symm

lemma pivot_mem (hz : z ∈ f.deck s) (hw : area z w=1) (hd : D ≠ 0)
    (hs : D.natDegree+y=s) (hv : v ∈ f.deck s) (he : D ∣ area z v) :
    pivot z w D v ∈ (f.follow z (D • w) (mem_monics.mp (f.mem_deck.mp hz).2).1).deck y := by
  rw [mem_deck,follow_form,pivot_back hw he,follow_height hz]
  refine ⟨unmul_ball hd (i:=s) ?_ hs.ge,(f.mem_deck.mp hv).2⟩
  change D*(area z v/D) ∈ _
  rw [EuclideanDomain.mul_div_cancel' hd he]
  exact f.deck_area hz hv

omit [Fintype K] in
lemma pivot_area (hw : area z w=1) (hu : D ∣ area z u) (hv : D ∣ area z v) :
    area u v=D*area (pivot z w D u) (pivot z w D v) := by
  have h := area_combine z (D • w) (pivot z w D u) (pivot z w D v)
  rwa [pivot_back hw hu,pivot_back hw hv,area_mul,hw,mul_one] at h

omit [Fintype K] in
lemma pivot_inj (hw : area z w=1) (hu : D ∣ area z u) (hv : D ∣ area z v)
    (he : pivot z w D u=pivot z w D v) : u=v :=
  (pivot_back hw hu).symm.trans ((congrArg (combine z (D • w)) he).trans (pivot_back hw hv))

end
end ShiftFactor.Frame

-- LineSize
namespace ShiftFactor.Frame
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {f : Frame K} {w : Point K}
  {s r h : ℕ} {P D : K[X]} {S : Finset (Point K)}

lemma Axis.range_size (ha : Axis f s r w) (hs : S ⊆ f.deck s)
    (hp : P ≠ 0) (hh : ∀ v ∈ S, P ∣ area w v) :
    (S.image (area w)).card ≤ Fintype.card K^(s-r-P.natDegree) := by
  rcases eq_empty_or_nonempty S with he|⟨z,hz⟩
  · simp [he]
  refine le_trans ?_ (divides_ball hp (s-r))
  apply card_le_card_of_injOn (fun a => a-area w z)
  · intro a ha'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha'
    exact mem_filter.mpr ⟨by dsimp only;rw [←area_sub];exact ha.area_bound (f.diff (hs hv) (hs hz)),
      dvd_sub (hh _ hv) (hh _ hz)⟩
  exact fun _ _ _ _ he => sub_left_injective he

lemma Axis.line_bound (ha : Axis f s r w) (hs : S ⊆ f.deck s)
    (hp : primeP P) (hh : ∀ u ∈ S, ∀ v ∈ S, P ∣ area u v)
    (h1 : h ≤ r) (h2 : h ≤ s-r) (h3 : h ≤ P.natDegree) :
    S.card ≤ Fintype.card K^(s-h) := by
  have ht := ha.fits
  have hw (v) (hv : v ∈ S) (u) (hu : u ∈ S) (a : K[X]) (he : v-u=a • w) :
      a ∈ ball K r := (ha.along a).mp (he ▸ f.diff (hs hv) (hs hu))
  have hi (u) (hu : u ∈ S) : area w u ∈ S.image (area w) := mem_image_of_mem _ hu
  by_cases he : ∀ u ∈ S, P ∣ area w u
  · refine (line_count ha.prim hi hw).trans ?_
    rw [ball_card]
    refine (Nat.mul_le_mul_right _ (ha.range_size hs hp.2.ne_zero he)).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  push Not at he
  obtain ⟨z,hz,hn⟩ := he
  have hu (v) (hv : v ∈ S) (u) (hu : u ∈ S) (a : K[X]) (he : v-u=a • w) :
      a ∈ (ball K r).filter (fun x => P ∣ x) := by
    have h := dvd_sub (hh v hv z hz) (hh u hu z hz)
    rw [←area_sub_left,he,area_mul_left] at h
    exact mem_filter.mpr ⟨hw v hv u hu a he,(hp.2.prime.dvd_or_dvd h).resolve_right hn⟩
  refine (line_count ha.prim hi hu).trans ?_
  have h4 := ha.range_size hs (one_ne_zero (α:=K[X])) (fun _ _ => one_dvd _)
  rw [natDegree_one,Nat.sub_zero] at h4
  refine (Nat.mul_le_mul h4 (divides_ball hp.2.ne_zero r)).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

theorem line_bound {z : Point K} {y : ℕ}
    (hz : z ∈ f.deck s) (hi : indiv z) (ha : f.openAt z D y h) (ht : h+h<y)
    (hd : D ≠ 0) (he : D.natDegree+y=s)
    (hp : primeP P) (hc : ¬P ∣ D) (hl : h ≤ P.natDegree)
    (hs : S ⊆ f.deck s) (hu : ∀ x ∈ S, D ∣ area z x)
    (hh : ∀ x ∈ S, ∀ v ∈ S, P ∣ area x v) :
    S.card ≤ Fintype.card K^(y-h) := by
  obtain ⟨w,hw⟩ := hi.complement
  obtain ⟨r,q,hq,h1,h2⟩ := (ha.balanced hz hw).axis ht
  rw [←card_image_of_injOn (f:=pivot z w D) (s:=S)
    (fun _ hv _ ht he => pivot_inj hw (hu _ hv) (hu _ ht) he)]
  refine hq.line_bound (image_subset_iff.mpr fun x hx => pivot_mem hz hw hd he (hs hx) (hu _ hx))
    hp ?_ h1 h2 hl
  intro x hx v hv
  obtain ⟨u,hU,rfl⟩ := mem_image.mp hx
  obtain ⟨t,hT,rfl⟩ := mem_image.mp hv
  have h4 := hh u hU t hT
  rw [pivot_area hw (hu _ hU) (hu _ hT)] at h4
  exact (hp.2.prime.dvd_or_dvd h4).resolve_left hc

end
end ShiftFactor.Frame

-- Form
namespace ShiftFactor
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {I J : Type} {S : Finset I} {T : Finset J} {d : I → J}
  {M : I → I → ℝ} {N : J → J → ℝ} {B C : ℝ}

lemma extend_zero (hi : Set.InjOn d S) (u : I → ℝ) :
    ∃ f : J → ℝ, (∀ i ∈ S, f (d i)=u i) ∧ (∀ j, (∀ i ∈ S, d i ≠ j) → f j=0) := by
  let f (j : J) := if h : ∃ i ∈ S, d i=j then u h.choose else 0
  refine ⟨f,?_,?_⟩
  · intro i hi'
    have he : ∃ x ∈ S, d x=d i := ⟨i,hi',rfl⟩
    unfold f
    rw [dite_eq_left he,hi he.choose_spec.1 hi' he.choose_spec.2]
  intro j hj
  exact dite_eq_right (fun ⟨i,hi,h⟩ => hj _ hi h)

lemma sum_transfer (hi : Set.InjOn d S) (ht : ∀ i ∈ S, d i ∈ T) {g : J → ℝ}
    (hg : ∀ j, (∀ i ∈ S, d i ≠ j) → g j = 0) :
    ∑ j ∈ T, g j = ∑ i ∈ S, g (d i) := by
  rw [←sum_image (f:=g) hi]
  exact (sum_subset (image_subset_iff.mpr ht) (fun j _ hn => hg _ fun i h he =>
    hn (mem_image.mpr ⟨i,h,he⟩))).symm

lemma FormBound.pull (h : FormBound T N B) (hi : Set.InjOn d S)
    (ht : ∀ i ∈ S, d i ∈ T) (he : ∀ i ∈ S, ∀ j ∈ S, M i j=N (d i) (d j)) :
    FormBound S M B := by
  intro u v
  obtain ⟨f,hf,hf'⟩ := extend_zero hi u
  obtain ⟨g,hg,hg'⟩ := extend_zero hi v
  have hc (w : I → ℝ) (p : J → ℝ) (hp : ∀ i ∈ S, p (d i)=w i)
      (hp' : ∀ j, (∀ i ∈ S, d i ≠ j) → p j=0) :
      ∑ j ∈ T, p j^2 = ∑ i ∈ S, w i^2 := by
    rw [sum_transfer hi ht (g:=fun j => p j^2) (fun j hj => by simp [hp' j hj])]
    exact sum_congr rfl fun i hh => by rw [hp i hh]
  have hm : (∑ i ∈ T, ∑ j ∈ T, N i j*(f i*g j)) = ∑ i ∈ S, ∑ j ∈ S, M i j*(u i*v j) := by
    rw [sum_transfer hi ht (g:=fun i => ∑ j ∈ T, N i j*(f i*g j)) (fun i hh => by simp [hf' i hh])]
    refine sum_congr rfl fun i hi' => ?_
    rw [sum_transfer hi ht (g:=fun j => N (d i) j*(f (d i)*g j)) (fun j hh => by simp [hg' j hh])]
    exact sum_congr rfl fun j hj => by rw [hf i hi',hg j hj,he i hi' j hj]
  have hh := h f g
  rwa [hm,hc u f hf hf',hc v g hg hg'] at hh

lemma FormBound.weight (h : FormBound S M B) (hb : 0 ≤ B) {p : I → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (hc : ∀ i ∈ S, p i ≤ C) (u v : I → ℝ) :
    2*|∑ i ∈ S, ∑ j ∈ S, M i j*((p i*u i)*(p j*v j))| ≤
    B*C*((∑ i ∈ S, p i*u i^2)+∑ j ∈ S, p j*v j^2) := by
  have he (x : I → ℝ) :
      ∑ i ∈ S, (p i*x i)^2 ≤ C*∑ i ∈ S, p i*x i^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [mul_pow,sq (p i),←mul_assoc C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc i hi) (hp i hi)) (sq_nonneg _)
  rw [mul_assoc B,mul_add C]
  exact (h (fun i => p i*u i) (fun i => p i*v i)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (he u) (he v)) hb)

end
end ShiftFactor

-- LocalScalar
namespace ShiftFactor.Frame
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K I : Type} [Field K] [Fintype K] [DecidableEq K] {f : Frame K}
  {s y h l : ℕ} {z : Point K} {D : K[X]} {S : Finset I} {v : I → Point K} {b : I → K[X]}

theorem sheet_bound (hz : z ∈ f.deck s) (hi : indiv z) (ha : f.openAt z D y h)
    (ht : h+h<y) (hl : l ≤ h) (hd : D ≠ 0) (he : D.natDegree+y=s)
    (hv : ∀ i ∈ S, v i ∈ f.deck s) (hb : ∀ i ∈ S, b i ∈ monics K y)
    (hu : ∀ i ∈ S, D ∣ area z (v i)) (hj : Set.InjOn (fun i => (v i,b i)) S) :
    FormBound S (fun i j => minorWave K y l (area (v i) (v j)/D-(b i-b j)))
      ((Fintype.card K:ℝ)^(y-l)) := by
  obtain ⟨w,hw⟩ := hi.complement
  refine (beam_bound (ha.balanced hz hw) ht hl).pull
    (d:=fun i => (pivot z w D (v i),b i)) ?_ ?_ ?_
  · intro i h1 j h2 h3
    obtain ⟨h4,h5⟩ := Prod.mk.inj h3
    exact hj h1 h2 (Prod.ext (pivot_inj hw (hu i h1) (hu j h2) h4) h5)
  · intro i h1
    exact mem_product.mpr ⟨pivot_mem hz hw hd he (hv i h1) (hu i h1),hb i h1⟩
  intro i h1 j h2
  rw [pivot_area hw (hu i h1) (hu j h2),mul_div_cancel_left₀ _ hd]
  rfl

theorem sheet_weight (hz : z ∈ f.deck s) (hi : indiv z) (ha : f.openAt z D y h)
    (ht : h+h<y) (hl : l ≤ h) (hd : D ≠ 0) (he : D.natDegree+y=s)
    (hv : ∀ i ∈ S, v i ∈ f.deck s) (hb : ∀ i ∈ S, b i ∈ monics K y)
    (hu : ∀ i ∈ S, D ∣ area z (v i)) (hj : Set.InjOn (fun i => (v i,b i)) S)
    {p : I → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i) (hc : ∀ i ∈ S, p i ≤ 1/(Fintype.card K:ℝ)^y)
    (u w : I → ℝ) :
    2*|∑ i ∈ S, ∑ j ∈ S, minorWave K y l (area (v i) (v j)/D-(b i-b j))*
      ((p i*u i)*(p j*w j))| ≤
    1/(Fintype.card K:ℝ)^l*((∑ i ∈ S, p i*u i^2)+∑ j ∈ S, p j*w j^2) := by
  have hh := (sheet_bound hz hi ha ht hl hd he hv hb hu hj).weight (by positivity) hp hc u w
  rwa [pow_sub₀ _ (by positivity) (show l ≤ y by omega),←div_eq_mul_inv,div_mul_div_comm,
    mul_comm ((Fintype.card K:ℝ)^l),mul_div_mul_left _ _ (by positivity)] at hh

end
end ShiftFactor.Frame
