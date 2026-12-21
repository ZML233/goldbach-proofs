import Conjectures.Goldbach.FcxValues.ShortSeparate

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.ShortArithmetic.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Compare with distinct profile names.
A comparison for a family of directions on the square. Normalizing the
height by half the product formula makes the archimedean and finite
contributions invariant under inversion.
-/
noncomputable section
namespace LargeProfile
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open NumberField Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted Cyclic.Bridge
open scoped Classical BigOperators

def row {K : Type*} [One K] (t : K) : Fin 2 → K := ![1,t]

def cost (t : ℂ) := (log (1+‖t‖^2) - log ‖t‖)/2

def Gain (p : Nat.Primes) (t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ (w : ℝ) (A : Flag), 0 ≤ w ∧ A.pivot (row t) ≠ 0 ∧
    VBound p.val (A.slope (row t)) 0 ∧
    ∀ F : Jets.Fontaine p, Column.PayGLG F ((A.slope (row t) : PadicAlgCl p.val) : ℂ_[p]) .D w
      (Energy.RGLG .D * g + Shape.square.penalty A*w)

def Net (p : Nat.Primes) (t : PadicAlgCl p.val) (d : ℝ) :=
  Gain p t (d + |padVal t|/2)

variable {K : Type} [Field K] [NumberField K]

def correction (t : K) (v : FinPlace K) : ℝ :=
  delta v (row t) + log (v.abv t)/2

omit [NumberField K] in
lemma size_square (t : K) (σ : K →+* ℂ) :
    size .square σ (row t) = 1 + ‖σ t‖^2 := by
  have hd : Shape.square.D = 2 := by norm_num [Shape.D,Shape.e]
  norm_num [size,Shape.Q,hd,Shape.e,row,norm_mul]
  ring

lemma total (t : K) :
    ∃ C, Total (correction t) C ∧ ht .square (row t)/2 + C =
      (𝔼 σ : K →+* ℂ, cost (σ t)) := by
  have hd := total_wsum (finite_delta (row t))
  refine ⟨_,hd.add ((total_log t).div 2),?_⟩
  simp only [ht,cost,size_square,← Finset.expect_div,Finset.expect_sub_distrib]
  ring

lemma corr_val (t : K) (v : FinPlace K) :
    correction t v = -(|padVal (v.embedding t)|/2 * lp v) := by
  have hp := lp_pos v
  change 0 < log v.resPrime.val at hp
  rw [correction,delta,padVal,v.norm_embedding,abs_div,abs_of_pos hp,abs_neg,OrderTriple.lp]
  change -log (max (v.abv 1) (v.abv t)) + _ = _
  rw [map_one,div_right_comm,div_mul_cancel₀ _ hp.ne']
  rcases le_total 1 (v.abv t) with h|h
  · rw [max_eq_right h,abs_of_nonneg (log_nonneg h)]
    ring
  rw [max_eq_left h,log_one,abs_of_nonpos (log_nonpos (v.abv.nonneg t) h)]
  ring

lemma quote {t : K} {v : FinPlace K} {d : ℝ}
    (h : Net v.resPrime (v.embedding t) d) :
    QuoteGLG .D (row t) v (d * lp v - correction t v) := by
  obtain ⟨w,A,hw,hp,hb,hf⟩ := h
  have he : (fun i => v.embedding (row t i)) = row (v.embedding t) := by
    ext i
    fin_cases i <;> simp [row]
  refine ⟨w,A,hw,?_,?_,fun F => ?_⟩
  · rw [← he,← Flag.map_pivot] at hp
    exact (map_ne_zero _).mp hp
  · rwa [Flag.map_slope,he]
  rw [Flag.map_slope,he,sub_add_cancel,corr_val,sub_neg_eq_add,← add_mul,
    ← mul_assoc,mul_div_cancel_right₀ _ (lp_pos v).ne']
  exact hf F

variable {ι : Type} [Fintype ι]
def Earnings (p : Nat.Primes) (t : ι → PadicAlgCl p.val) (g : ℝ) :=
  ∃ d : ι → ℝ, (∀ i, Net p (t i) (d i)) ∧ g ≤ ∑ i, d i

lemma in_field [IsGalois ℚ K] {i : K} {t : ι → K} {H : ℝ} {g : Nat.Primes → ℝ}
    (h : MarkBoundGLG .D K (-0.413 - Cover.feeGLG .D))
    (hi : i^2 = -1) (hw : ∃ w : K, Shape.hex.Root w) (h₂ : ∃ a : K, a^2 = 2)
    (hs : ∀ j, Separated i (t j)) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : K →+* ℂ, ∑ j, cost (σ (t j)) ≤ H)
    (hl : ∀ v : FinPlace K, Earnings v.resPrime (fun j => v.embedding (t j)) (g v.resPrime)) :
    primeSum g ≤ H - Fintype.card ι * 0.413 := by
  have hn (j) : row (t j) 0 ≠ 0 ∧ ∀ r : ℚ, row (t j) 1 ≠ r*row (t j) 0 := by
    refine ⟨one_ne_zero,fun r => ?_⟩
    change t j ≠ (r:K)*1
    rw [mul_one]
    exact nonrational hi (hs j) r
  have hr (j) : ReadyGLG (row (t j)) := by
    refine ⟨hw,h₂,?_⟩
    intro _
    change Nonempty (Split (t j / 1))
    rw [div_one]
    exact splitting hi (hs j)
  choose C hC he using fun j => total (t j)
  have hp : Total (fun v : FinPlace K => g v.resPrime * lp v) (primeSum g) :=
    total_resPrime K (hg.mul_left (fun p => log p.val))
  have hb := h.sum hn hr (hp.sub (Total.sum (s:=Finset.univ) fun j _ => hC j)) (by
    intro v
    obtain ⟨d,hd,hg'⟩ := hl v
    refine ⟨_,fun j => quote (t:=t j) (hd j),?_⟩
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hg' (lp_pos v).le) le_rfl)
  have ha' := Finset.expect_le Finset.univ_nonempty (fun σ _ => ha σ)
  rw [Finset.expect_sum_comm] at ha'
  simp_rw [← he] at ha'
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha' hb
  linarith only [ha',hb]

local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

def Identifies (i t : Qbar) :=
  ∀ σ τ : Qbar →+* ℂ, σ t = τ t → σ i = τ i

private lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

lemma sep [IsGalois ℚ K] (f : K →+* Qbar) {i t : K} (h : Identifies (f i) (f t)) :
    Separated i t := by
  intro σ τ he
  let η : K →+* ℂ := Classical.ofNonempty
  obtain ⟨σ',hσ⟩ := Emb.exists_comp_eq f (η.comp σ.toRingEquiv.toRingHom)
  obtain ⟨τ',hτ⟩ := Emb.exists_comp_eq f (η.comp τ.toRingEquiv.toRingHom)
  have hh (x : K) : σ' (f x) = η (σ x) := DFunLike.congr_fun hσ x
  have ht (x : K) : τ' (f x) = η (τ x) := DFunLike.congr_fun hτ x
  exact η.injective ((hh i).symm.trans ((h σ' τ' (by rw [hh,ht,he])).trans (ht i)))

theorem comparison {i : Qbar} {t : ι → Qbar} {H : ℝ} {g : Nat.Primes → ℝ}
    (hi : i^2 = -1) (hs : ∀ j, Identifies i (t j)) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : Qbar →+* ℂ, ∑ j, cost (σ (t j)) ≤ H)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      Earnings p (fun j => σ (t j)) (g p)) :
    primeSum g ≤ H - Fintype.card ι * 0.413 := by
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_pow_nat_eq (2:Qbar) (show 0<2 by decide)
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨K,_,_,_,f,hf,hK⟩ := realizationGLG
    ((((Set.finite_range t).insert i).insert a).insert w)
    (Realization.suffices_boundGLG .D) (sub_pos.mpr (fee_upperGLG .D))
  obtain ⟨w',rfl⟩ := hf (Set.mem_insert _ _)
  obtain ⟨a',rfl⟩ := hf (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨i',rfl⟩ := hf (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  choose z hz using fun j => hf (show t j ∈ _ from .inr (.inr (.inr ⟨j,rfl⟩)))
  have hw' : Shape.hex.Root w' := f.injective (by simpa [Shape.Root] using hw)
  refine in_field (t:=z) (i:=i') (hK (totally_complex hw'))
    (f.injective (by rw [map_pow,map_neg,map_one,hi])) ⟨w',hw'⟩
    ⟨a',f.injective (by rw [map_pow,map_ofNat,ha'])⟩ ?_ hg ?_ ?_
  · exact fun j => sep f (by rw [hz]; exact hs j)
  · intro σ
    obtain ⟨τ,rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply,hz] using ha τ
  intro v
  obtain ⟨τ,hτ⟩ := Emb.exists_comp_eq f v.embedding
  rw [← hτ]
  simpa only [RingHom.comp_apply,hz] using hl v.resPrime τ

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Fibre with distinct profile names.
A degree-twelve factor of the Gaussian cover. Its four marked directions
are rational in the squared coordinate. Products count roots with multiplicity.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal.Cyclic
open Finset

abbrev Index := Fin 12

variable {K : Type*} [Field K]

def A (a : K) := a^2 - 2*a + 2
def B (a : K) := 4*a^3 - 27*A a
def M (a : K) := a^2 - 2*a + 3
def L (a : K) := a^2 - 4*a + 6
def C (a : K) := a^3 - 27*A a
def Z (a : K) := L a * C a
def mark (i a e : K) := i * (A a - (a-1)*e)

lemma A_sq (a : K) : A a = (a-1)^2 + 1 := by unfold A; ring
lemma M_sq (a : K) : M a = (a-1)^2 + 2 := by unfold M; ring

lemma pythagoras (a : K) : M a * Z a ^ 2 + A a * B a ^ 3 = a ^ 12 := by
  unfold M Z L C B A
  ring

variable {i e a Y : K}

lemma recip (he : e^2 = M a) :
    (A a - (a-1)*e)*(A a + (a-1)*e) = 1 := by
  rw [mul_comm,← sq_sub_sq,mul_pow,he,A_sq,M_sq]
  ring

lemma mark_relation (hi : i^2 = -1) (he : e^2 = M a) :
    mark i a e ^2 - 1 = 2*i*A a*mark i a e := by
  unfold mark
  linear_combination recip he - ((A a - (a-1)*e)*(A a + (a-1)*e))*hi

lemma mark_ne (hi : i^2 = -1) (he : e^2 = M a) : mark i a e ≠ 0 := by
  intro h
  have hh := mark_relation hi he
  rw [h] at hh
  norm_num at hh

structure Point (Y a e : K) : Prop where
  rel : A a * B a ^ 3 = Y * a ^ 12
  aux : e^2 = M a
  nz : a ≠ 0

lemma Point.square (h : Point Y a e) : (e*Z a)^2 = (1-Y)*a^12 := by
  rw [mul_pow,h.aux]
  linear_combination pythagoras a - h.rel

lemma Point.ne (h : Point Y a e) (hy : Y ≠ 0) : A a ≠ 0 ∧ B a ≠ 0 := by
  have hh : A a * B a ^ 3 ≠ 0 := h.rel.symm ▸ mul_ne_zero hy (pow_ne_zero _ h.nz)
  exact ⟨left_ne_zero_of_mul hh,fun he => hh (by simp [he])⟩

structure Family (Y : K) (a e : Index → K) : Prop where
  pt : ∀ j, Point Y (a j) (e j)
  constant : Y * ∏ j, a j = 2^4*3^9
  prodA : ∏ j, A (a j) = 2^12
  plus : Y * ∏ j, (1-a j) = Y - A 1 * B 1 ^ 3
  minus : Y * ∏ j, (-1-a j) = Y - A (-1) * B (-1) ^ 3

variable {F : Type*} [Field F]

lemma Point.map (σ : K →+* F) (h : Point Y a e) : Point (σ Y) (σ a) (σ e) := by
  refine ⟨?_,?_,(map_ne_zero σ).mpr h.nz⟩
  · simpa [A,B,map_ofNat] using congrArg σ h.rel
  simpa [M,map_ofNat] using congrArg σ h.aux

lemma map_mark (σ : K →+* F) (i a e : K) :
    σ (mark i a e) = mark (σ i) (σ a) (σ e) := by simp [mark,A,map_ofNat]

lemma Family.map {a e : Index → K} (σ : K →+* F) (h : Family Y a e) :
    Family (σ Y) (fun j => σ (a j)) (fun j => σ (e j)) := by
  refine ⟨fun j => (h.pt j).map σ,?_,?_,?_,?_⟩
  · simpa [map_ofNat] using congrArg σ h.constant
  · simpa [A,map_ofNat] using congrArg σ h.prodA
  · simpa [A,B,map_ofNat] using congrArg σ h.plus
  simpa [A,B,map_ofNat] using congrArg σ h.minus

private lemma enumerate (m : Multiset K) {n : ℕ} (hc : m.card = n) :
    ∃ a : Fin n → K, ∀ z, ∏ j, (z-a j) = (m.map (z-·)).prod := by
  classical
  have he : m.toList.length = n := by simp [hc]
  subst n
  refine ⟨fun j => m.toList.get (Fin.cast he.symm j),?_⟩
  intro z
  rw [← Fin.prod_ofFn]
  have h (l : List K) {n : ℕ} (h : l.length = n) :
      List.ofFn (fun j => z-l.get (Fin.cast h.symm j)) = l.map (z-·) := by
    subst n
    simp
  rw [h _ he]
  simp [← Multiset.prod_coe,← Multiset.map_coe]

open Polynomial in
private lemma choose_a [IsAlgClosed K] (Y : K) (hy : Y ≠ 0) :
    ∃ a : Index → K, ∀ z, Y * ∏ j, (z-a j) = Y*z^12 - A z * B z ^ 3 := by
  let P : K[X] := X^2 - 2*X + 2
  let Q : K[X] := 4*X^3 - 27*P
  let G : K[X] := Polynomial.C Y⁻¹ * P * Q^3
  have hG : G.natDegree ≤ 11 := by
    unfold G Q P
    compute_degree!
  let f : K[X] := X^12 - G
  have hf : f.Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show G.natDegree < 12 by omega)))
  have hd : f.natDegree = 12 := by
    rw [show f = X^12 - G from rfl,natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_X_pow]; omega),natDegree_X_pow]
  have hs := IsAlgClosed.splits f
  obtain ⟨a,ha⟩ := enumerate f.roots (hs.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨a,fun z => ?_⟩
  rw [ha,← hs.eval_eq_prod_roots_of_monic hf]
  simp [f,G,Q,P,A,B]
  field_simp

lemma family [CharZero K] [IsAlgClosed K] (Y : K) (hy : Y ≠ 0) (hi : i^2 = -1) :
    ∃ a e : Index → K, Family Y a e := by
  obtain ⟨a,ha⟩ := choose_a Y hy
  choose e he using fun j => IsAlgClosed.exists_pow_nat_eq (M (a j)) (by decide : 0 < 2)
  refine ⟨a,e,?_,?_,?_,?_,?_⟩
  · intro j
    have h := ha (a j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _),mul_zero] at h
    exact ⟨(sub_eq_zero.mp h.symm).symm,he j,fun hn => by norm_num [hn,A,B] at h⟩
  · have h := ha 0
    norm_num [Finset.prod_neg,Index,A,B] at h ⊢
    exact h
  · have hm : A (1+i) = 0 := by rw [A_sq]; simp [hi]
    have hn : A (1-i) = 0 := by rw [A_sq]; simp [hi]
    have hp (z : K) (hz : A z = 0) : ∏ j, (z-a j) = z^12 := by
      apply mul_left_cancel₀ hy
      simpa [hz] using ha z
    have hA (j) : A (a j) = (1+i-a j)*(1-i-a j) := by
      unfold A
      linear_combination hi
    simp_rw [hA]
    rw [Finset.prod_mul_distrib,hp _ hm,hp _ hn,← mul_pow,show (1+i)*(1-i) = 2 by
      linear_combination -hi]
  · simpa using ha 1
  simpa [show (-1:K)^12=1 by norm_num] using ha (-1)

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Payment with distinct profile names.
Explicit readings of the two adjacent bands. The overlapped reading at 2
uses the simultaneous first and second jet columns of OrderTriple.Column.
-/
noncomputable section
namespace LargeProfile
open OrderTriple OrderTriple.Column Real MeasureTheory
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral Jets
open scoped Classical Matrix

def income (s w c d : ℝ) :=
  cut 1 2 w d + cut 1 2 w (2*c-d) + cut 2 3 w c -
    (log 2 + (log 3 - log 2)/2 + s)*w

theorem income_eq (s w c d : ℝ) (hd : d ≤ c) :
    income s w c d = amount 1 2 (two w c d) + amount 2 3 (one w c) - s*w := by
  have hv : amount 1 2 (two w c d) = cut 1 2 w d + cut 1 2 w (2*c-d) - log 2*w := by
    have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (log 1) (log 2) :=
      Continuous.intervalIntegrable (by fun_prop) ..
    rw [amount,cut,cut,← intervalIntegral.integral_add (hi _) (hi _),
      show log 2 * w = ∫ _t in log 1..log 2, w by simp,
      ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [two, sub_mul]
    have h := mul_le_mul_of_nonneg_right hd (exp_pos (-t)).le
    grind
  have hu : amount 2 3 (one w c) = cut 2 3 w c - (log 3 - log 2)*(w/2) := by
    have hi : Continuous fun t => min w (c * exp (-t)) := by fun_prop
    rw [amount,cut, show (log 3 - log 2)*(w/2) = ∫ _t in log 2..log 3, w/2 by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub (hi.intervalIntegrable ..) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [one]
    grind
  rw [hv,hu,income]
  ring

lemma scaling (s w d c : ℝ) (hc : 0 ≤ c) :
    income s (c*w) c (c*d) = c * income s w 1 d := by
  unfold income
  rw [show 2*c-c*d=c*(2*1-d) by ring,cut_smul _ _ _ _ hc,cut_smul _ _ _ _ hc,
    show cut 2 3 (c*w) c = c * cut 2 3 w 1 by
      simpa only [mul_one] using cut_smul 2 3 w 1 hc]
  ring

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {g g' c d s w : ℝ}

def Chart (t : PadicAlgCl p.val) (s c d : ℝ) : Prop :=
  ∃ A : Flag, Shape.square.penalty A = s ∧ A.pivot (row t) ≠ 0 ∧
    JBound (A.slope (row t)) c d

lemma Gain.mono (h : Gain p t g) (e : g' ≤ g) : Gain p t g' := by
  obtain ⟨w,A,hw,hp,hv,h⟩ := h
  refine ⟨w,A,hw,hp,hv,fun F => ?_⟩
  have he := add_le_add_left (mul_le_mul_of_nonneg_left e (Energy.mass_posGLG .D).le)
    (Shape.square.penalty A*w)
  cases h F with
  | iso hf hh hg => exact .iso hf hh (he.trans hg)
  | dyad hp hf hh hg => exact .dyad hp hf hh (he.trans hg)

lemma Net.mono (h : Net p t g) (e : g' ≤ g) : Net p t g' :=
  Gain.mono h (add_le_add_left e _)

lemma Chart.iso (h : Chart t s c d) (hc : 0 ≤ c) (hd : d ≤ c) (hw : 0 ≤ w)
    (hg : 7/6*g ≤ income s w c d) : Gain p t g := by
  obtain ⟨A,rfl,hp,hj⟩ := h
  refine ⟨w,A,hw,hp,hj.val.mono hc,fun F => .iso
    (two_seg F hj.val.coe (deriv_val F hj) hc hw _ _) (one_seg F hj.val.coe _ _ _) ?_⟩
  rw [income_eq _ _ _ _ hd] at hg
  rw [Energy.R_valGLG]
  exact le_sub_iff_add_le.mp hg

lemma Chart.rate {a b : ℝ} (h : Chart t s c d) (hc : 0 ≤ c)
    (ha : a ≤ 1) (hd : c*a ≤ d) (hw : 0 ≤ w) (hg : 7/6*b ≤ income s w 1 a) :
    Gain p t (c*b) := by
  have hh : Chart t s c (c*a) := by
    obtain ⟨A,he,hp,hj⟩ := h
    exact ⟨A,he,hp,hj.mono le_rfl hd⟩
  refine hh.iso hc (mul_le_of_le_one_right hc ha) (mul_nonneg hc hw) ?_
  rw [scaling _ _ _ _ hc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hg hc

lemma Chart.loss (h : Chart t s c d) (hc : 0 ≤ c) (hd : d ≤ 0) :
    Gain p t (3/7*d) := by
  obtain ⟨A,rfl,hp,hj⟩ := h
  have hj' := hj.mono hc (show -(-d) ≤ d by linarith)
  refine ⟨0,A,le_rfl,hp,hj'.val,fun F => .iso
    (two_seg F hj'.val.coe (deriv_val F hj') le_rfl le_rfl _ _)
    (one_seg F hj'.val.coe _ _ _) ?_⟩
  rw [Energy.R_valGLG,amount,zero_two (by norm_num) (by norm_num) (neg_nonneg.mpr hd)]
  simp [amount,one]
  linarith

lemma Chart.dyad (h : Chart t s c d) (hp' : p.val = 2) (hc : 0 ≤ c)
    (hg : 7/6*g ≤ joint (1/2) 0 c d * (1-((3:ℝ)/2)⁻¹) + min 0 d * (((3:ℝ)/2)⁻¹-2⁻¹)) :
    Gain p t g := by
  obtain ⟨A,rfl,hp,hj⟩ := h
  refine ⟨0,A,le_rfl,hp,hj.val.mono hc,fun F => ?_⟩
  obtain ⟨δ,hδ,he⟩ := choose_deriv F (deriv_val F hj) c
  have hd := joint_seg F hj.val.coe he hδ le_rfl (by simpa using hc : 2*0 ≤ c)
    (a:=1) (b:=3/2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (p.val:ℝ) = 2 by exact_mod_cast hp'] at hd
  have hu : Segment (Two F ((A.slope (row t) : PadicAlgCl p.val) : ℂ_[p])) 0 (3/2) 2
      (two 0 0 (-(-min 0 d))) :=
    two_seg F (hj.val.mono hc).coe ((deriv_val F hj).mono (by simp))
      le_rfl le_rfl _ _
  refine .dyad hp' hd hu ?_
  rw [Energy.R_valGLG,mul_zero,add_zero,amount,amount,zero_two (by norm_num) (by norm_num)
    (neg_nonneg.mpr (min_le_left _ _)),neg_neg]
  exact hg.trans_eq (by rw [← jointF_zero (by norm_num : (0:ℝ) < 3/2)]; rfl)

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Charts with distinct profile names.
The four integral charts on the square, including both short directions.
-/
noncomputable section
namespace LargeProfile
open Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral
open scoped Matrix

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {c d g : ℝ}

lemma Chart.direct (h : JBound t c d) : Chart t 0 c d := by
  let A := Shape.bare !![1,0;0,1] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h

lemma Chart.inverse (ht : t ≠ 0) (h : JBound t⁻¹ c d) : Chart t 0 c d := by
  let A := Shape.bare !![0,-1;1,0] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row,ht]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h.neg

lemma Chart.right (h : JBound (t-1) c d) : Chart t (log 2/2) c d := by
  let A := Shape.bare !![1,1;0,1] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h

lemma Chart.left (h : JBound (t+1) c d) : Chart t (log 2/2) c d := by
  let A := Shape.bare !![1,-1;0,1] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h

lemma Chart.change (h : Chart t c g d) {g' d' : ℝ} (hv : g' ≤ g) (hd : d' ≤ d) :
    Chart t c g' d' := by
  obtain ⟨A,h₁,h₂,h₃⟩ := h
  exact ⟨A,h₁,h₂,h₃.mono hv hd⟩

lemma Gain.net (h : Gain p t g) (hv : VExact p.val t 0) : Net p t g := by
  rw [Net,show padVal t = 0 from hv.log_eq,abs_zero,zero_div,add_zero]
  exact h

lemma Gain.adjust (h : Gain p t g) (hv : VExact p.val t c) :
    Net p t (g - |c|/2) := by
  rw [Net,show padVal t = c from hv.log_eq,sub_add_cancel]
  exact h

end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Rates with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace LargeProfile
open OrderTriple Real
open OAI.NumberTheory.Beal

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {c d : ℝ}

private lemma log250d189 : 279713901/1000000000 ≤ log ((250:ℝ)/189) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 250 189 279713901 279713904 (by decide) (by decide +kernel)).1

private lemma log50d27 : 616186138/1000000000 ≤ log ((50:ℝ)/27) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 27 616186138 616186141 (by decide) (by decide +kernel)).1

theorem value_short :
    7/6*0.36572 ≤ income 0 (63/100) 1 (5/6) := by
  rw [income,cut_eval (z:=250/189),cut_eval (z:=50/27),cut_eval (z:=2)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log250d189,log50d27]

lemma Chart.short (h : Chart t 0 c d) (hc : 0 ≤ c)
    (hd : c*(5/6) ≤ d) : Gain p t (c*0.36572) :=
  h.rate hc (by norm_num) hd (by norm_num) value_short

private lemma log50d33 : 415515442/1000000000 ≤ log ((50:ℝ)/33) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 33 415515442 415515445 (by decide) (by decide +kernel)).1

private lemma log25d11 : 820980551/1000000000 ≤ log ((25:ℝ)/11) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 11 820980551 820980554 (by decide) (by decide +kernel)).1

theorem value_long :
    7/6*0.18061 ≤ income (log 2/2) (11/25) 1 (2/3) := by
  rw [income,cut_eval (z:=50/33),cut_eval (z:=2),cut_eval (z:=25/11)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log50d33,log25d11]

lemma Chart.long (h : Chart t (log 2/2) c d) (hc : 0 ≤ c)
    (hd : c*(2/3) ≤ d) : Gain p t (c*0.18061) :=
  h.rate hc (by norm_num) hd (by norm_num) value_long

private lemma log100d81 : 210721030/1000000000 ≤ log ((100:ℝ)/81) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 100 81 210721030 210721033 (by decide) (by decide +kernel)).1

theorem value_short3 :
    7/6*0.32369 ≤ income 0 (27/50) 1 (2/3) := by
  rw [income,cut_eval (z:=100/81),cut_eval (z:=2),cut_eval (z:=2)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log100d81]

lemma Chart.short3 (h : Chart t 0 c d) (hc : 0 ≤ c)
    (hd : c*(2/3) ≤ d) : Gain p t (c*0.32369) :=
  h.rate hc (by norm_num) hd (by norm_num) value_short3

private lemma log10d9 : 105360514/1000000000 ≤ log ((10:ℝ)/9) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 10 9 105360514 105360517 (by decide) (by decide +kernel)).1

private lemma log20d9 : 798507695/1000000000 ≤ log ((20:ℝ)/9) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 20 9 798507695 798507698 (by decide) (by decide +kernel)).1

theorem value_short2 :
    7/6*0.27450 ≤ income 0 (9/20) 1 (1/2) := by
  rw [income,cut_eval (z:=10/9),cut_eval (z:=2),cut_eval (z:=20/9)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log10d9,log20d9]

lemma Chart.short2 (h : Chart t 0 c d) (hc : 0 ≤ c)
    (hd : c*(1/2) ≤ d) : Gain p t (c*0.27450) :=
  h.rate hc (by norm_num) hd (by norm_num) value_short2

private lemma log25d19 : 274436844/1000000000 ≤ log ((25:ℝ)/19) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 19 274436844 274436847 (by decide) (by decide +kernel)).1

private lemma log50d19 : 967584025/1000000000 ≤ log ((50:ℝ)/19) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 19 967584025 967584028 (by decide) (by decide +kernel)).1

theorem value_long2 :
    7/6*0.15128 ≤ income (log 2/2) (19/50) 1 (1/2) := by
  rw [income,cut_eval (z:=25/19),cut_eval (z:=2),cut_eval (z:=50/19)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log25d19,log50d19]

lemma Chart.long2 (h : Chart t (log 2/2) c d) (hc : 0 ≤ c)
    (hd : c*(1/2) ≤ d) : Gain p t (c*0.15128) :=
  h.rate hc (by norm_num) hd (by norm_num) value_long2

private lemma log25d9 : 1021651246/1000000000 ≤ log ((25:ℝ)/9) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 9 1021651246 1021651249 (by decide) (by decide +kernel)).1

theorem value_longLow :
    7/6*0.09758 ≤ income (log 2/2) (9/25) 1 (1/3) := by
  rw [income,cut_eval (z:=1),cut_eval (z:=2),cut_eval (z:=25/9)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log25d9]

lemma Chart.longLow (h : Chart t (log 2/2) c d) (hc : 0 ≤ c)
    (hd : c*(1/3) ≤ d) : Gain p t (c*0.09758) :=
  h.rate hc (by norm_num) hd (by norm_num) value_longLow


end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Differential with distinct profile names.
Calculus for the valued first jets of OAI.NumberTheory.Beal. The error
in a derivative of a power contains the valuation of the exponent.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cyclic
open Real

section
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    {x y : K} {a b c : ℝ}

omit [Fact p.Prime] in
lemma align (hx : VExact p x a) (he : y = x) (hu : b = a) : VExact p y b := by
  rwa [he,hu]

lemma val_add [IsUltrametricDist K] (hx : VExact p x a) (hy : VBound p y b) (h : a < b) :
    VExact p (x+y) a := hx.add_of_lt hy h

lemma cancel (hx : VExact p x a) (h : VBound p (x*y) b) (hle : a+c ≤ b) : VBound p y c :=
  hx.cancel_left (h.mono hle)

lemma forced [IsUltrametricDist K] {z : K} (hx : VBound p x a) (hy : VExact p y b)
    (hz : VBound p z c) (he : x+y=z) (hb : b < a) (hc : b < c) : False := by
  have h := hy.bound_iff.mp (show VBound p y (min a c) from by
    rw [show y=z-x by rw [← he]; ring,min_comm]
    exact hz.sub_min hx)
  exact (not_lt_of_ge h) (lt_min hb hc)

end

section
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p}
    {a b c l d e : ℝ} {j : Jet p} {dx dy : ℂ_[p]}

lemma exactJet (h : JExact x a d) (hy : y = x) (hb : b = a) (he : e = d) :
    JExact y b e := by rwa [hy,hb,he]

lemma proxy (h : JBound x a d) (j : Jet p) (hl : l ≤ a) (hd : l ≤ d) :
    j.Proxy x 0 l := ⟨h.val.mono hl,by rw [sub_zero]; exact (h.der j).mono hd⟩

lemma constant (j : Jet p) (n : ℕ) : j.Proxy (n : PadicAlgCl p) 0 0 :=
  proxy (JBound.natCast _) j le_rfl le_rfl

lemma lift_power (n : ℕ) (hx : VBound p x a) (hy : VBound p y b)
    (hx' : VBound p (j.D x - dx) d) (hy' : VBound p (j.D y - dy) e)
    (hn : VBound p (n : PadicAlgCl p) c)
    (h₀ : l ≤ a+n*b) (h₁ : l ≤ d+n*b) (h₂ : l ≤ a+c+(↑(n-1 : ℕ):ℝ)*b+e) :
    VBound p (j.D (x*y^n) - ((y : ℂ_[p])^n*dx +
      (x : ℂ_[p])*n*(y : ℂ_[p])^(n-1)*dy)) l := by
  have h := ((j.proxy hx).mul ((j.proxy hy).pow n)).err.mono h₀
  have h' := (hx'.mul (hy.coe.pow n)).mono h₁
  have h'' := (((hx.coe.mul hn.coe).mul (hy.coe.pow (n-1))).mul hy').mono h₂
  apply ((h.add h').add h'').congr
  simp only [PadicComplex.coe_eq,map_pow,map_natCast]
  ring

lemma solve_power {n : ℕ} (hx : VBound p x a) (hy : VBound p y b)
    (hx' : VBound p (j.D x) d) (hy' : VBound p (j.D y - dy) e)
    (hn : VBound p (n : PadicAlgCl p) c)
    (h₀ : l ≤ a+n*b) (h₁ : l ≤ d+n*b) (h₂ : l ≤ a+c+(↑(n-1 : ℕ):ℝ)*b+e) :
    VBound p (j.D (x*y^n) - ((x : ℂ_[p])*n*(y : ℂ_[p])^(n-1)*dy)) l := by
  simpa only [mul_zero,zero_add] using lift_power n hx hy
    (show VBound p (j.D x-0) d by rwa [sub_zero]) hy' hn h₀ h₁ h₂

lemma integral_unit {x : PadicAlgCl p} (h : JBound x 0 0) (v : VExact p x 0) :
    JExact x 0 (0-1) := (h.exact v).mono (by norm_num)

lemma jpow {x : PadicAlgCl p} (h : JBound x 0 0) (n : ℕ) : JBound (x^n) 0 0 := by
  induction n with
  | zero => rw [pow_zero]; exact JExact.one.bound
  | succ n ih =>
    rw [pow_succ]
    simpa using ih.mul h

lemma jmul {x y : PadicAlgCl p} (h : JBound x 0 0) (k : JBound y 0 0) :
    JBound (x*y) 0 0 := by simpa using h.mul k

lemma junit {x : PadicAlgCl p} (h : JExact x 0 0) : JBound x⁻¹ 0 0 := by
  simpa using h.inv.bound

lemma unit_sub {x : PadicAlgCl p} (j : Jet p) (h : VBound p x 0) :
    j.Proxy (x-1) (j.D x) 0 := by
  simpa using (j.proxy h).sub Jet.Proxy.one

end
section
variable {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p}
    {a b z : ℝ} {j : Jet p} {q : ℕ}

lemma scaled_const (j : Jet p) (n l k : ℕ) (hq : VExact p (q : PadicAlgCl p) z)
    (hz : 0 ≤ z) (h : n = q^(l+1)*k) : j.Proxy (n : PadicAlgCl p) 0 (l*z) := by
  have ha := (JBound.natCast q).exact hq
  have he := (show JExact (q : PadicAlgCl p) z (z-z) by simpa using ha).pow_loss (l+1)
  have hh := he.bound.mul_loss ((JBound.natCast k).mono le_rfl (show 0-z ≤ 0 by linarith))
  rw [h,Nat.cast_mul,Nat.cast_pow]
  exact proxy hh j (by push_cast; linarith) (by push_cast; linarith)

lemma threes {p : ℕ} [Fact p.Prime] :
    VExact p (3 : PadicAlgCl p) (if p = 3 then 1 else 0) := by
  simpa using (VExact.prime (p:=p) (by decide : Nat.Prime 3))

lemma numer (q : ℕ) : VBound p (q : PadicAlgCl p) 0 :=
  (JBound.natCast q).val

end
end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Entries with distinct profile names.
Local input from a primitive square, cube and high power. The parameters
x, y, n are the valuations of the full powers.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real Finset

def toll (r : ℝ) : ℝ := if r = 0 then 0 else 1

structure Entry {p : ℕ} [Fact p.Prime] (Y : PadicAlgCl p) (x y n : ℝ) : Prop where
  square : JExact (1-Y) (x-n) (x-n-toll (x-n))
  cube : JExact Y (y-n) (y-n-toll (y-n))
  sx : x = 0 ∨ 2 ≤ x
  sy : y = 0 ∨ y = 3 ∨ y = 6 ∨ 9 ≤ y
  sn : n = 0 ∨ n = 11 ∨ 12 ≤ n
  pair : (x = 0 ∧ y = 0) ∨ (y = 0 ∧ n = 0) ∨ (x = 0 ∧ n = 0)

namespace Entry
variable {p : ℕ} [Fact p.Prime] {Y : PadicAlgCl p} {x y n : ℝ} (u : Entry Y x y n)
include u

lemma x0 : 0 ≤ x := by rcases u.sx with h|h <;> linarith
lemma y0 : 0 ≤ y := by rcases u.sy with h|h|h|h <;> linarith
lemma n0 : 0 ≤ n := by rcases u.sn with h|h|h <;> linarith

lemma at_x (h : 0 < x) : y = 0 ∧ n = 0 := by
  rcases u.pair with v|v|v <;> first | exact v | linarith [v.1]

lemma at_y (h : 0 < y) : x = 0 ∧ n = 0 := by
  rcases u.pair with v|v|v <;> first | exact v | linarith [v.1,v.2]

lemma at_n (h : 0 < n) : x = 0 ∧ y = 0 := by
  rcases u.pair with v|v|v <;> first | exact v | linarith [v.2]

lemma high (h : 0 < n) : 11 ≤ n := by rcases u.sn with h|h|h <;> linarith
lemma y3 (h : 0 < y) : 3 ≤ y := by rcases u.sy with h|h|h|h <;> linarith
lemma x2 (h : 0 < x) : 2 ≤ x := by rcases u.sx with h|h <;> linarith
lemma ratY : JExact Y (y-n) (y-n-1) := by
  apply u.cube.mono
  unfold toll
  split <;> linarith

lemma ratX : JExact (1-Y) (x-n) (x-n-1) := by
  apply u.square.mono
  unfold toll
  split <;> linarith

lemma square_root {z f : ℝ} {S : PadicAlgCl p}
    (hS : S^2 = 1-Y) (h2 : VExact p (2 : PadicAlgCl p) z)
    (he : f ≤ (x-n)/2-toll (x-n)-z) : JExact S ((x-n)/2) f := by
  have h := u.square
  rw [← hS] at h
  have hh := h.of_pow (show VExact p ((2:ℕ) : PadicAlgCl p) z by simpa using h2)
  norm_num at hh
  exact hh.mono he

lemma integral_root {S : PadicAlgCl p} (hS : S^2 = 1-Y)
    (h2 : VExact p (2 : PadicAlgCl p) 0) (hn : n = 0) :
    JExact S ((x-n)/2) 0 := by
  apply u.square_root hS h2
  unfold toll
  rcases u.sx with h|h
  · simp [h,hn]
  split <;> linarith

end Entry

section
variable {p : ℕ} [Fact p.Prime] {Y a e i : PadicAlgCl p} {x y n r h k b z : ℝ}

lemma val (h : a ≠ 0) : VExact p a (padVal a) := VExact.of_log h

lemma equation (u : Entry Y x y n) (v : Point Y a e)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hB : VExact p (B a) b) :
    k+3*b = y-n+12*h := by
  have hh := hA.mul (hB.pow 3)
  rw [v.rel] at hh
  simpa using hh.unique (u.cube.val.mul (ha.pow 12))

lemma i_unit (hi : i^2 = -1) : VExact p i 0 := by
  have he : VExact p (i^2) 0 := by rw [hi]; exact VExact.one.neg
  simpa using he.of_pow (by decide)

lemma i_jet (hi : i^2 = -1) (h2 : VExact p (2 : PadicAlgCl p) z) :
    JExact i 0 (-z) := by
  have he : JExact (i^2) 0 (0-0) := by rw [hi,sub_zero]; exact JExact.one.neg
  simpa using he.of_pow (show VExact p ((2:ℕ) : PadicAlgCl p) z by simpa using h2)

lemma prod_val {a : Index → PadicAlgCl p} (s : Finset Index)
    (ha : ∀ j, a j ≠ 0) :
    VExact p (∏ j ∈ s, a j) (∑ j ∈ s, padVal (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact VExact.one
  | insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj]
    exact (val (ha j)).mul ih

lemma prod_constant {a e : Index → PadicAlgCl p} (u : Entry Y x y n) (f : Family Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) r) (h3 : VExact p (3 : PadicAlgCl p) z) :
    ∑ j, padVal (a j) = 4*r+9*z-y+n := by
  have hv := u.cube.val.mul (prod_val univ fun j => (f.pt j).nz)
  rw [f.constant] at hv
  have hq := hv.unique ((h2.pow 4).mul (h3.pow 9))
  push_cast at hq
  linarith

lemma prod_A {a e : Index → PadicAlgCl p} (u : Entry Y x y n) (f : Family Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) r) :
    ∑ j, padVal (A (a j)) = 12*r := by
  have hv := prod_val univ fun j => ((f.pt j).ne u.cube.val.ne).1
  rw [f.prodA] at hv
  simpa using hv.unique (h2.pow 12)

end
end LargeProfile
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Arithmetic with distinct profile names.
Arithmetic input for the square profile. Signed lifts allow either
order of the two powers and normalize their difference to be positive.
-/
noncomputable section
namespace LargeProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple

def parameter (K : Type*) [Field K] (X Y : ℤ) : K := -(Y:K)/((X:K)-Y)

variable {p : ℕ} [Fact p.Prime] {t u v y : ℕ} {X Y : ℤ}

lemma quotient {a b : PadicAlgCl p} (ht : 0 < t) (hu : 0 < u) (hc : t.Coprime u)
    (ha : JExact a (u.factorization p) ((u.factorization p:ℝ)-1))
    (hb : JExact b (t.factorization p) ((t.factorization p:ℝ)-1))
    (ha' : ¬p ∣ u → JExact a 0 0) (hb' : ¬p ∣ t → JExact b 0 0) :
    JExact (a/b) ((u.factorization p:ℝ)-t.factorization p)
      ((u.factorization p:ℝ)-t.factorization p-toll ((u.factorization p:ℝ)-t.factorization p)) := by
  unfold toll
  split
  next h =>
    have he : u.factorization p = t.factorization p := by exact_mod_cast sub_eq_zero.mp h
    have hp := Fact.out (p:=p.Prime)
    have hv : ¬p ∣ u := by
      intro hd
      have h₁ := hp.factorization_pos_of_dvd hu.ne' hd
      rw [he,vanishes (cop_not hc.symm hd)] at h₁
      omega
    have hw : ¬p ∣ t := by
      intro hd
      have h₁ := hp.factorization_pos_of_dvd ht.ne' hd
      rw [← he,vanishes hv] at h₁
      omega
    simp only [h,sub_zero]
    simpa using (ha' hv).div (hb' hw)
  exact ha.div_loss hb

lemma even_term (g : Signed t u v X Y) (fv : Full 2 v) (hp : p=2) :
    2 ≤ (v.factorization p:ℝ) ∨ 0 < (u.factorization p:ℝ) ∨ 0 < (t.factorization p:ℝ) := by
  subst p
  by_cases h : 2 ∣ t
  · exact .inr (.inr (by exact_mod_cast Nat.prime_two.factorization_pos_of_dvd g.sum.a_pos.ne' h))
  by_cases h' : 2 ∣ u
  · exact .inr (.inl (by exact_mod_cast Nat.prime_two.factorization_pos_of_dvd g.sum.b_pos.ne' h'))
  exact .inl (by exact_mod_cast fv _ Nat.prime_two (g.even h h'))

lemma cube_shape (p y : ℕ) : ((y^3).factorization p : ℝ) = 0 ∨
    ((y^3).factorization p : ℝ) = 3 ∨ ((y^3).factorization p : ℝ) = 6 ∨
    9 ≤ ((y^3).factorization p : ℝ) := by
  norm_cast
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  omega

lemma arithmetic (g : Signed t (y^3) v X Y) (fv : Full 2 v) (ft : Full 11 t) :
    Entry (parameter (PadicAlgCl p) X Y) (v.factorization p) ((y^3).factorization p)
      (t.factorization p) := by
  have hp := Fact.out (p:=p.Prime)
  constructor
  · have hd := (g.jet_diff (p:=p)).val.ne
    rw [parameter,show 1- -(Y:PadicAlgCl p)/(X-Y) = (X:PadicAlgCl p)/(X-Y) by
      field_simp; ring]
    exact quotient g.sum.a_pos g.sum.c_pos g.sum.ac g.jet_left g.jet_diff g.at_left g.at_diff
  · exact quotient g.sum.a_pos g.sum.b_pos g.sum.ab g.jet_right.neg g.jet_diff
      (fun h => (g.at_right h).neg) g.at_diff
  · by_cases hv : p ∣ v
    · exact .inr (by exact_mod_cast fv p hp hv)
    exact .inl (by simp [vanishes hv])
  · exact cube_shape p y
  · by_cases ht : p ∣ t
    · have h := ft p hp ht
      norm_cast
      omega
    exact .inl (by simp [vanishes ht])
  by_cases hv : p ∣ v
  · exact .inr (.inl (by simp only [Nat.cast_zero,and_self,vanishes (cop_not g.sum.bc.symm hv),
      vanishes (cop_not g.sum.ac.symm hv)]))
  by_cases ht : p ∣ t
  · exact .inl (by simp only [Nat.cast_zero,and_self,vanishes hv,vanishes (cop_not g.sum.ab ht)])
  exact .inr (.inr (by simp [vanishes hv,vanishes ht]))

end LargeProfile
end
