import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part07Hayes
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part08Correct
import Conjectures.TwinPrimes.FqoddExtractAndDetEquiv
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part06Layer
-- SPDX-License-Identifier: Apache-2.0

-- Twist
namespace ShiftFactor
open Polynomial Finset FqMonicThree.TrueL ExtractAux UniqueFactorizationMonoid
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {D W : K[X]} {l d : ℕ}

def restricted (χ : Char D l) (W F : K[X]) : ℂ :=
  if IsCoprime F W then ray χ F else 0

def twist (χ : Char D l) (W : K[X]) (lam : Bool) (F : K[X]) :=
  (value lam F : ℂ)*restricted χ W F

def model (χ : Char D l) (F : K[X]) := if χ = 1 then (1:ℂ) else ray χ F
def pole (χ : Char D l) : ℂ := if χ = 1 then Fintype.card K else 0

omit [Fintype K] in
lemma restricted_mul (χ : Char D l) (W : K[X]) {F G : K[X]} (hf : F.Monic) (hg : G.Monic) :
    restricted χ W (F*G) = restricted χ W F * restricted χ W G := by
  unfold restricted ray
  rw [IsCoprime.mul_left_iff,rayWeight_mul K D l χ hf hg]
  split_ifs <;> simp_all

omit [Fintype K] in
lemma liou_mul (χ : Char D l) (W : K[X]) {F G : K[X]} (hf : F.Monic) (hg : G.Monic) :
    twist χ W true (F*G) = twist χ W true F * twist χ W true G := by
  unfold twist
  rw [restricted_mul χ W hf hg]
  simp only [value,ite_true,normalizedFactors_mul hf.ne_zero hg.ne_zero,Multiset.card_add,pow_add,
    Complex.ofReal_mul]
  ring

lemma restricted_norm (χ : Char D l) (W : K[X]) (hD : D.Monic) (F : K[X]) :
    ‖restricted χ W F‖ ≤ 1 := by
  unfold restricted
  split
  · exact ray_bdd hD χ F
  norm_num

omit [Fintype K] in
lemma value_le (lam : Bool) (F : K[X]) : ‖(value lam F : ℂ)‖ ≤ 1 := by
  rw [value_eq]
  split_ifs <;> norm_num

lemma twist_le (χ : Char D l) (W : K[X]) (hD : D.Monic) (lam : Bool) (F : K[X]) :
    ‖twist χ W lam F‖ ≤ 1 := by
  rw [twist,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (value_le lam F)).trans (restricted_norm χ W hD F)

lemma model_le (χ : Char D l) (hD : D.Monic) (F : K[X]) : ‖model χ F‖ ≤ 1 := by
  unfold model
  split
  · simp
  exact ray_bdd hD χ F

lemma twist_cancel (χ : Char D l) (lam : Bool) {P : K[X]} (hP : P ∈ freeLayer (D*W) d) :
    twist χ W lam P = -model χ P := by
  obtain ⟨⟨hm,hi⟩,_,hn⟩ := mem_freeLayer.mp hP
  have hp := hi.coprime_iff_not_dvd.mpr hn
  obtain ⟨h1,h2⟩ := IsCoprime.mul_right_iff.mp hp
  simp only [twist,restricted,ite_eq_left h2,value_irreducible hi,Complex.ofReal_neg,
    Complex.ofReal_one,neg_one_mul,model]
  split
  · rename_i he
    subst χ
    simp [ray,rayWeight,hm,h1]
  rfl

omit [DecidableEq K] in
lemma pole_le (χ : Char D l) : ‖pole χ‖ ≤ (Fintype.card K:ℝ) := by
  unfold pole
  split <;> simp

lemma model_bound (χ : Char D l) (hD : D.Monic) (hd : 1 ≤ d) :
    ‖logSum (model χ) d - pole χ ^ d‖ ≤
      (D.natDegree + (l:ℝ))*Real.sqrt (Fintype.card K)^d := by
  by_cases he : χ = 1
  · have h1 : model χ = fun _ => 1 := funext fun _ => ite_eq_left he
    have h2 : pole χ = (Fintype.card K:ℂ) := ite_eq_left he
    rw [h1,h2,log_sum_one hd,sub_self,norm_zero]
    positivity
  have h1 : model χ = ray χ := funext fun _ => ite_eq_right he
  have h2 : pole χ = 0 := ite_eq_right he
  rw [h1,h2,zero_pow (by omega : d ≠ 0),sub_zero]
  exact logSum_control he hD hd

end
end ShiftFactor

-- LogTwist
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {D W : K[X]} {l d n : ℕ}

theorem log_twist (χ : Char D l) (hD : D.Monic) (hw : W ≠ 0) (hd : 1 ≤ d) (lam : Bool) :
    ‖logSum (twist χ W lam) d + pole χ ^ d‖ ≤ 2*(D*W).natDegree +
      (2*(d:ℝ)^2+D.natDegree+l)*Real.sqrt (Fintype.card K)^d := by
  have hm := model_bound χ hD hd
  have h1 := logSum_free (twist_le χ W hD lam) (mul_ne_zero hD.ne_zero hw) hd
  have h2 := logSum_free (model_le χ hD) (mul_ne_zero hD.ne_zero hw) hd
  have he : ∑ P ∈ freeLayer (D*W) d, twist χ W lam P =
      -(∑ P ∈ freeLayer (D*W) d, model χ P) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun P hp => twist_cancel χ lam hp
  rw [he,mul_neg,sub_neg_eq_add] at h1
  let X := (d:ℂ) * ∑ P ∈ freeLayer (D*W) d, model χ P
  have h3 := norm_add_le (logSum (twist χ W lam) d + X) (logSum (model χ) d - X)
  have h4 := norm_sub_le (logSum (twist χ W lam) d + logSum (model χ) d)
    (logSum (model χ) d - pole χ^d)
  rw [show logSum (twist χ W lam) d + X + (logSum (model χ) d - X) =
    logSum (twist χ W lam) d + logSum (model χ) d by ring] at h3
  rw [show logSum (twist χ W lam) d + logSum (model χ) d - (logSum (model χ) d - pole χ^d) =
    logSum (twist χ W lam) d + pole χ^d by ring] at h4
  unfold X at h3
  linarith only [h1,h2,h3,h4,hm]

lemma twist_triv (χ : Char D l) (W : K[X]) (hD : D.Monic) (hd : 1 ≤ d) (lam : Bool) :
    ‖logSum (twist χ W lam) d + pole χ ^ d‖ ≤ 2 * (Fintype.card K:ℝ)^d := by
  have h1 := logSum_triv (twist_le χ W hD lam) hd
  have h2 : ‖pole χ ^ d‖ ≤ (Fintype.card K:ℝ)^d := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (pole_le χ) d
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma simplify_log {x y u v z Q C : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : 1 ≤ z) (hQ : 1 ≤ Q) (hC : 1 ≤ C)
    (hxy : x ≤ u + v) (hh : u + v + y ≤ C) :
    2*x+(2*z+u+y)*Q ≤ 5*C*z*Q := by
  have h1 : 2*x ≤ 2*x*Q := le_mul_of_one_le_right (by positivity) hQ
  have h2 : 2*x+2*z+u+y ≤ 5*C*z := by nlinarith
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ Q)]

end
end ShiftFactor

-- Liouville
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {D W : K[X]} {l n : ℕ} {C T : ℝ}

lemma rad_le (K : Type) [Field K] [Fintype K] :
    1 ≤ Real.sqrt (Fintype.card K : ℝ) :=
  Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α:=K))

lemma liou_data (χ : Char D l) (hD : D.Monic) (hw : W ≠ 0) (hC : 1 ≤ C)
    (hn : 1 ≤ n) (hdeg : (D.natDegree:ℝ)+W.natDegree+l ≤ C*n) :
    Coeff.Bounds (Fintype.card K) (Real.sqrt (Fintype.card K)) (5*C) n
      (monSum (twist χ W true)) (logSum (twist χ W true)) (pole χ) := by
  refine ⟨log_recurrence _ (fun _ _ => liou_mul χ W),pole_le χ,monSum_triv (twist_le _ _ hD _),?_⟩
  intro i hi
  refine le_min (twist_triv χ W hD hi true) ((log_twist χ hD hw hi true).trans ?_)
  rw [mul_assoc 5 C]
  exact simplify_log (v:=(W.natDegree:ℝ)) (by positivity) (by positivity) (by positivity) (by positivity)
    (one_le_pow₀ (by exact_mod_cast hi)) (one_le_pow₀ (rad_le K))
    (one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast hn))
    (by exact_mod_cast (natDegree_mul_le (p:=D) (q:=W))) hdeg

theorem liou_bound (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hC : 1 ≤ C) (hT : 1 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ (D W : K[X]) (l : ℕ) (χ : Char D l),
      D.Monic → W ≠ 0 → (D.natDegree:ℝ)+W.natDegree+l ≤ C*n →
      ∀ j : ℕ, ‖monSum (twist χ W true) j‖ ≤
        (1+(Fintype.card K:ℝ))*T^n * (Real.sqrt (Fintype.card K)*T^2)^j := by
  have hq : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  filter_upwards [eventually_ge_atTop 1,Coeff.eventual hq (rad_le K)
    (by positivity : 0 < 5*C) hT] with n hn hb D W l χ hd hw he
  exact hb _ _ _ (liou_data χ hd hw hC hn he)

end
end ShiftFactor

-- Moebius
namespace ShiftFactor
open Finset Polynomial Filter ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {D P W : K[X]} {l j : ℕ} {E B T C : ℝ}

lemma mob_sum (χ : Char D l) (W : K[X]) (j : ℕ) :
    monSum (twist χ W false) j =
      ∑ S ∈ (smallPrimes K j).powerset,
        (-1:ℂ)^S.card * ∑ f ∈ (monics K j).filter (block S ^ 2 ∣ ·), twist χ W true f := by
  rw [←exclusion_sum (small_primeSet K j)]
  refine sum_congr rfl fun f hf => ?_
  unfold avoidsPowers
  rw [←squarefree_test hf]
  by_cases hs : Squarefree f <;> simp [twist,value,hs]

lemma multiple_bound (χ : Char D l) (hD : D.Monic)
    (hb : 0 < B) (he : 0 ≤ E)
    (h : ∀ n : ℕ, ‖monSum (twist χ W true) n‖ ≤ E * B^n) (hp : P.Monic) :
    ‖∑ f ∈ (monics K j).filter (P ∣ ·), twist χ W true f‖ ≤ E*B^j / B^P.natDegree := by
  by_cases ht : j < P.natDegree
  · rw [empty_multiples K ht,sum_empty,norm_zero]
    positivity
  have hd := le_of_not_gt ht
  have hw : (∑ f ∈ (monics K j).filter (P ∣ ·), twist χ W true f) =
      twist χ W true P * monSum (twist χ W true) (j-P.natDegree) := by
    rw [sum_multiple hp hd,monSum,mul_sum]
    exact sum_congr rfl fun g hg => liou_mul χ W hp (mem_monics.mp hg).1
  rw [hw,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (twist_le χ W hD true P)).trans
    ((h _).trans_eq ?_)
  rw [eq_div_iff (by positivity),mul_assoc,←pow_add,Nat.sub_add_cancel hd]

lemma mob_bound (χ : Char D l) (hD : D.Monic)
    (hb : 0 < B) (hq : (Fintype.card K:ℝ) ≤ B^2) (he : 0 ≤ E)
    (h : ∀ n : ℕ, ‖monSum (twist χ W true) n‖ ≤ E * B^n) (j : ℕ) :
    ‖monSum (twist χ W false) j‖ ≤ (j+1:ℝ)*(E*B^j) := by
  rw [mob_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have hs := small_primeSet K j
  refine le_trans (block_sum_le (n:=j) (R:=fun d => E*B^j / B^(2*d)) hs _
    (fun _ => by positivity) ?_ ?_) ?_
  · intro S _ hS
    have hd : j < ((block S)^2).natDegree := by rw [natDegree_pow];omega
    rw [empty_multiples K hd,sum_empty,norm_zero]
  · intro d _ S hS
    obtain ⟨ht,hd⟩ := mem_filter.mp hS
    have hp := (hs.sub (mem_powerset.mp ht)).monic
    have hv := multiple_bound (j:=j) χ hD hb he h (hp.pow 2)
    rwa [natDegree_pow,hd] at hv
  · calc
      _ ≤ ∑ _d ∈ range (j+1), E*B^j := by
        apply sum_le_sum
        intro d _
        rw [←mul_div_assoc,div_le_iff₀ (by positivity),pow_mul,mul_comm ((Fintype.card K:ℝ)^d)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq d) (by positivity)
      _ = _ := by simp

theorem sign_bound (K : Type) [Field K] [Fintype K] [DecidableEq K] (hC : 1 ≤ C) (hT : 1 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ (D W : K[X]) (l : ℕ) (χ : Char D l) (lam : Bool),
      D.Monic → W ≠ 0 → (D.natDegree:ℝ)+W.natDegree+l ≤ C*n →
      ∀ j : ℕ, ‖monSum (twist χ W lam) j‖ ≤
        (j+1:ℝ)*((1+(Fintype.card K:ℝ))*T^n * (Real.sqrt (Fintype.card K)*T^2)^j) := by
  filter_upwards [liou_bound K hC hT] with n hn D W l χ lam hd hw he j
  have h := hn D W l χ hd hw he
  cases lam
  · refine mob_bound _ hd (by positivity) ?_ (by positivity) h j
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hT.le))
  exact (h j).trans (le_mul_of_one_le_left (by positivity) (by simp))

end
end ShiftFactor

-- Congruent
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {D F G : K[X]} {j l : ℕ}

def Agree (D : K[X]) (j l : ℕ) (F G : K[X]) :=
  D ∣ F-G ∧ (F-G).degree < ↑(j-l)

lemma reverse_test (hf : F.natDegree = j) (hg : G.natDegree = j) (l : ℕ) :
    (X:K[X])^(l+1) ∣ F.reverse-G.reverse ↔ (F-G).degree < ↑(j-l) := by
  rw [X_pow_dvd_iff,degree_lt_iff_coeff_zero]
  simp only [coeff_sub,coeff_reverse,hf,hg]
  constructor
  · intro h m hm
    by_cases he : m ≤ j
    · have hh := h (j-m) (by omega)
      rwa [revAt_le (Nat.sub_le _ _),Nat.sub_sub_self he] at hh
    rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < m),
      coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < m),sub_zero]
  · intro h m hm
    apply h
    by_cases he : m ≤ j
    · rw [revAt_le he];omega
    rw [revAt_eq_self_of_lt (by omega : j < m)]
    omega

def label (D : K[X]) (l : ℕ) (F : K[X]) (hf : F.Monic) (hc : IsCoprime F D) :
    Class D l := mixedRayAt K l D ⟨F,hf,hc⟩

lemma label_iff {hf : F.Monic} {hg : G.Monic} {hfc : IsCoprime F D} {hgc : IsCoprime G D}
    (hf' : F.natDegree = j) (hg' : G.natDegree = j) :
    label D l F hf hfc = label D l G hg hgc ↔ Agree D j l F G := by
  unfold label mixedRayAt Agree
  simp only [Prod.mk.injEq]
  have ha : residueUnit K F D hfc = residueUnit K G D hgc ↔ D ∣ F-G := by
    rw [←Units.val_inj,residueUnit_val,residueUnit_val,AdjoinRoot.mk_eq_mk]
  have hb : reciprocalAt K l F hf = reciprocalAt K l G hg ↔ (F-G).degree < ↑(j-l) := by
    rw [←Subtype.val_inj,←Units.val_inj,reciprocalAt_val,reciprocalAt_val,←reverse_test hf' hg']
    exact AdjoinRoot.mk_eq_mk
  exact and_congr ha hb

lemma Agree.coprime (he : Agree D j l F G) (hg : IsCoprime G D) : IsCoprime F D := by
  obtain ⟨Q,hq⟩ := he.1
  obtain ⟨a,b,hab⟩ := hg
  refine ⟨a,b-a*Q,?_⟩
  linear_combination a*hq+hab

lemma Agree.mul {p : K[X]} (hp : p ≠ 0) :
    Agree (p*D) j l (p*F) (p*G) ↔ Agree D (j-p.natDegree) l F G := by
  unfold Agree
  rw [←mul_sub,mul_dvd_mul_iff_left hp]
  apply and_congr_right
  intro _
  by_cases h : F-G=0
  · simp [h]
  rw [degree_eq_natDegree (mul_ne_zero hp h),natDegree_mul hp h,degree_eq_natDegree h]
  norm_cast
  omega

end
end ShiftFactor

-- ClassSum
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet FqMonicThree.RayApprox FqMonicThree.TrueL
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {D F G : K[X]} {j l : ℕ}

def classSet (D G : K[X]) (j l : ℕ) :=
  (monics K j).filter fun F => Agree D j l F G

lemma char_orth {A : Type} [CommGroup A] [Fintype A] [i : Fintype (A →* ℂˣ)] (x y : A) :
    ∑ χ : A →* ℂˣ, (χ (x⁻¹) : ℂ) * (χ y : ℂ) =
      if y=x then (Fintype.card A:ℂ) else 0 := by
  have he := dual_orthogonality (x⁻¹*y)
  rw [Subsingleton.elim (dualFintype (G:=A)) i] at he
  simp only [map_mul,Units.val_mul] at he
  by_cases h : y=x
  · subst y; simpa using he
  have hn : x⁻¹*y ≠ 1 := mt inv_mul_eq_one.mp (Ne.symm h)
  simpa [hn,h] using he

lemma char_detect [Fintype (AdjoinRoot D)ˣ] [Fintype (Char D l)] {hg : G.Monic}
    {hgc : IsCoprime G D} (hf : F ∈ monics K j) (hd : G.natDegree = j) :
    (∑ χ : Char D l, (χ (label D l G hg hgc)⁻¹ : ℂ) * ray χ F) =
      if Agree D j l F G then (Fintype.card (Class D l):ℂ) else 0 := by
  obtain ⟨hm,hj⟩ := mem_monics.mp hf
  by_cases hc : IsCoprime F D
  · have hr (χ : Char D l) : ray χ F = (χ (label D l F hm hc) : ℂ) := dite_eq_left ⟨hm,hc⟩
    simp_rw [hr]
    rw [char_orth]
    split <;> rename_i h
    · exact (ite_eq_left ((label_iff hj hd).mp h)).symm
    · exact (ite_eq_right (fun he => h ((label_iff hj hd).mpr he))).symm
  have hn : ¬ Agree D j l F G := fun he => hc (he.coprime hgc)
  simp [ray,rayWeight,hn,hc]

lemma class_bound (hD : D.Monic) (hg : G ∈ monics K j) (hgc : IsCoprime G D)
    {w : K[X] → ℂ} {R : ℝ}
    (hw : ∀ χ : Char D l, ‖∑ f ∈ monics K j, w f * ray χ f‖ ≤ R) :
    ‖∑ f ∈ classSet D G j l, w f‖ ≤ R := by
  let _ := residueUnitsFintype D hD
  let _ : Fintype (Char D l) := Fintype.ofFinite _
  obtain ⟨hm,hd⟩ := mem_monics.mp hg
  let x := label D l G hm hgc
  have he : (∑ χ : Char D l, (χ x⁻¹ : ℂ) * ∑ f ∈ monics K j, w f * ray χ f) =
      (Fintype.card (Class D l):ℂ) * ∑ f ∈ classSet D G j l, w f := by
    simp_rw [mul_sum]
    rw [sum_comm,classSet,sum_filter]
    refine sum_congr rfl fun F hF => ?_
    have h := congrArg (· * w F) (char_detect (l:=l) (hg:=hm) (hgc:=hgc) hF hd)
    rw [sum_mul] at h
    calc
      _ = (if Agree D j l F G then (Fintype.card (Class D l):ℂ) else 0) * w F := by
        rw [←h]
        exact sum_congr rfl fun χ _ => by unfold x; ring
      _ = _ := by split <;> simp
  have hcard : Fintype.card (Char D l) = Fintype.card (Class D l) := by
    simpa only [Nat.card_eq_fintype_card] using
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Class D l) ℂ
  have hp : 0 < (Fintype.card (Class D l):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  conv => lhs; rw [←Complex.norm_natCast,←norm_mul,←he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _χ : Char D l, R := by
      refine sum_le_sum fun χ _ => ?_
      rw [norm_mul,norm_eval_character,one_mul]
      exact hw χ
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,hcard]

end
end ShiftFactor
