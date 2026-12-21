import Conjectures.Erdos.Oai14OrderTriple.Column
import Conjectures.Erdos.Oai14OrderTriple.FourthRoots

/-
SPDX-License-Identifier: Apache-2.0
Reduction to the absolute spectral inequality on a single nonrational
mark. The pointwise hypotheses here use only actual column readings.
-/

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column

variable {E : Type} [Field E] [NumberField E] {k : Cover}

def Read (k : Cover) (y : Fin 2 → E) (v : FinPlace E) (w r : ℝ) : Prop :=
  ∃ A : Flag, 0 ≤ w ∧ A.pivot y ≠ 0 ∧
    VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, Pay F (v.embedding (A.slope y)) k w
      ((r + contact k v.resPrime/2)/lp v + Shape.hex.penalty A*w)

/-- The two fixed-profile cases of the absolute volume inequality,
with the reflection kernel bounded by its positive version. -/
def Absolute (k : Cover) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.Ready y →
    ∀ (w r : FinPlace K → ℝ) (T : ℝ), w.HasFiniteSupport → Total r T →
      (∀ v, Read k y v (w v) (r v)) → T ≤ R k * (ht .hex y/2) + arch k/2

private lemma quote_read {y : Fin 2 → E} {v : FinPlace E} {g : ℝ} (h : Quote k y v g) :
    ∃ w, Read k y v w (R k*g-contact k v.resPrime/2) := by
  obtain ⟨A,c,d,hc,_,ha,hj,ho⟩ := h
  obtain ⟨w,hw,h⟩ := one_charge (p:=v.resPrime) hj.val.coe hc
    (fun F => deriv_val F hj) ho
  refine ⟨w,A,hw,ha,hj.val.mono hc,fun F => ?_⟩
  rw [sub_add_cancel,show R k*g/lp v = g/lp v * R k by ring]
  exact h F

private lemma free_read (k : Cover) {y : Fin 2 → E} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace E in cofinite, Read k y v 0 (R k*0-contact k v.resPrime/2) := by
  let A := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  filter_upwards [ae_jet (A.slope y)] with v hv
  refine ⟨A,le_rfl,?_,hv.val,fun F => ?_⟩
  · simpa [A,Shape.bare,Flag.pivot,Flag.β] using hy
  rw [sub_add_cancel,mul_zero,zero_div,mul_zero,add_zero]
  have h := two_seg F hv.val.coe (deriv_val F hv) le_rfl (le_refl 0)
  cases k
  · exact .isoD (h _ _) (one_seg F hv.val.coe _ _ _) (by simp [amount,two,one])
  exact .isoX (h _ _) (by simp [amount,two])

lemma fee_eq (k : Cover) : (arch k + C k)/(2*R k) = k.fee := by
  cases k
  · rw [C_d,← add_assoc]; exact arch_d
  · rw [C_x,← add_assoc]; exact arch_x

theorem Absolute.single (h : Absolute k) : Single k := by
  intro K _ _ _ _ y hy hir hq' g G hg hq
  have he (v : FinPlace K) : ∃ w, Read k y v w (R k*g v-contact k v.resPrime/2) :=
    quote_read (hq v)
  have hh (v : FinPlace K) : ∃ w, Read k y v w (R k*g v-contact k v.resPrime/2) ∧
      (Read k y v 0 (R k*g v-contact k v.resPrime/2) → w = 0) := by
    by_cases h₀ : Read k y v 0 (R k*g v-contact k v.resPrime/2)
    · exact ⟨0,h₀,fun _ => rfl⟩
    exact ⟨_,(he v).choose_spec,fun h' => (h₀ h').elim⟩
  choose w hw hw₀ using hh
  have hf : w.HasFiniteSupport := by
    refine eventually_cofinite.mp ?_
    filter_upwards [hg.eventually,free_read k hy] with v hv hz
    exact hw₀ v (by rwa [hv])
  have hb := h y hy hir hq' w _ _ hf ((hg.mul (R k)).sub ((total_contact K k).div 2)) hw
  rw [← fee_eq,← sub_le_iff_le_add',le_div_iff₀ (by have := mass_pos k; positivity)]
  linarith only [hb]

theorem of_absolute (h : ∀ k, Absolute k) {a b c : ℕ}
    (hs : PrimitiveSum a b c) (e : a+b=c) (fa : Full 3 a) (fb : Full 3 b) (fc : Full 3 c) :
    c^4362877 < (2^42 : ℕ)^4362877 * (base (a*b*c))^17550000 :=
  of_single (Absolute.single (h .D)) (Absolute.single (h .X)) hs e fa fb fc

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Upper bounds on a tested column. Multiplication by ξ twice
annihilates both lower readings and costs two in each upper one.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
variable {p : Nat.Primes} {F : Fontaine p} {R z : F.A}
variable {x g a b c : ℝ} {s : ℂ_[p]}

lemma scaled (hr : VExact p (F.θ R) x) (hs : VExact p s c)
    (h : One F s x g) (ht : R ∈ F.T) : g ≤ x/2 ∧ g ≤ c-x/2 := by
  have hu := h R ht hr 1 0
  have hv := h R ht hr 0 1
  simp only [first,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] at hu hv
  constructor
  · linarith only [hr.bound_iff.mp hu]
  linarith only [hs.bound_iff.mp hv]

lemma test_low (hr : VExact p (F.θ R) x) (hs : VExact p s c)
    (h : PairBound F s R a b) : a ≤ x ∧ b ≤ x ∧ a ≤ c ∧ b ≤ c := by
  have hu := h.one 1 0
  have hv := h.one 0 1
  simp only [first,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] at hu hv
  have hu' := h.two F.param 0 (by simp [first])
  have hv' := h.two 0 F.param (by simp [first])
  simp only [second,map_mul,map_zero,mul_zero,snd_zero,DualNumber.snd_mul,F.fst_dual,F.θ_param,
    F.snd_dual_param,mul_neg,mul_one,add_zero,zero_add] at hu' hv'
  exact ⟨hr.bound_iff.mp hu,hr.neg.bound_iff.mp hu',hs.bound_iff.mp hv,hs.neg.bound_iff.mp hv'⟩

lemma shift_exact (F : Fontaine p) {k : ℕ} (hk : 0 < k) :
    VExact p (F.θ (F.frob k F.param)) 1 := by
  rw [Fontaine.param,map_sub,map_natCast,F.frob_teich _ (F.bracket_mem _),map_sub,
    map_natCast,map_pow,θp]
  refine one_p.sub_of_lt (one_p.bound.pow _) ?_
  rw [mul_one]
  exact_mod_cast one_lt_pow₀ p.prop.one_lt hk.ne'

lemma low_zero (F : Fontaine p) (s : ℂ_[p]) {A B : F.A}
    (ha : F.param ^ 2 ∣ A) (hb : F.param ^ 2 ∣ B) : Both F s A B := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  simp [Both,first,second,pow_two]

lemma test_next (hr : VExact p (F.θ R) x) (hs : VExact p s c) (ht : R ∈ F.T)
    {k : ℕ} (hk : 0 < k) (h : Next F s R x k g) :
    g ≤ x/2 + 2/(p.val^k : ℕ) ∧ g ≤ c/(p.val^k : ℕ) - x/2 + 2/(p.val^k : ℕ) := by
  have hu := h (F.param^2) 0 (low_zero F s (dvd_mul_left ..) (dvd_zero _))
  have hv := h 0 (F.param^2) (low_zero F s (by simp) (dvd_refl _))
  simp only [first,map_mul,map_zero,mul_zero,add_zero,zero_add,map_pow,F.frob_teich _ ht] at hu hv
  have he := (shift_exact F hk).pow 2
  have hu' := ((hr.pow _).mul he).bound_iff.mp hu
  have hv' := (hs.mul he).bound_iff.mp hv
  have hp : (0:ℝ) < (p.val^k : ℕ) := by exact_mod_cast pow_pos p.prop.pos k
  norm_num only [Nat.cast_ofNat,mul_one] at hu' hv'
  constructor
  · rw [← sub_le_iff_le_add',le_div_iff₀ hp]
    linarith only [hu']
  rw [sub_add_eq_add_sub,← add_div,le_sub_iff_add_le,le_div_iff₀ hp]
  linarith only [hv']

lemma test_four (h : Four F s g) : g ≤ 4 / p.val := by
  obtain ⟨b,u,v,h,hg⟩ := h
  have hb := h.low.two F.param 0 (by simp [first])
  simp [second] at hb
  have hb' : b ≤ 0 := (VExact.one (p:=p.val) (K:=ℂ_[p])).bound_iff.mp (by simpa [VBound] using hb)
  have hu := h.one (F.param^2) 0 (low_zero F s (dvd_refl _) (dvd_zero _))
  have hv := h.two (F.param^2*F.ξ 1) 0
    (low_zero F s (dvd_mul_right ..) (dvd_zero _)) (by simp [first])
  simp [first] at hu
  simp [second] at hv
  have hx := (shift_exact F (k:=1) zero_lt_one).pow 2
  have hu' := hx.bound_iff.mp hu
  have hv' := hx.bound_iff.mp (by simpa [VBound] using hv : VBound p _ v)
  norm_num at hu' hv'
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  exact hg.trans ((add_le_of_nonpos_left hb').trans
    (div_le_div_of_nonneg_right (by linarith) hp.le))

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
A dense set of shifted Witt inputs suffices on every open interval.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real Set Filter Topology MeasureTheory
variable {p : Nat.Primes} (F : Fontaine p)

lemma realize_rat {q : ℚ} (hq : 0 ≤ q) : ∃ R ∈ F.T, VExact p (F.θ R) (q:ℝ) := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((p.val : ℂ_[p]) ^ q.num.natAbs) q.den_pos
  have he : VExact p x (q:ℝ) := by
    have hw := one_p (p:=p) |>.pow q.num.natAbs
    rw [← hx] at hw
    have hu : (q.num.natAbs:ℝ) = (q.num:ℝ) := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
    have hh := hw.of_pow q.den_pos.ne'
    rwa [mul_one,hu,← Rat.cast_def] at hh
  refine ⟨_,F.bracket_mem x,?_⟩
  rw [F.bracket_spec (zero_iff.mp (he.bound.mono (by exact_mod_cast hq)))]
  exact he

lemma realize_dense {w t a b : ℝ} (hw : 0 ≤ w) (h : t ∈ Ioo a b) :
    ∃ r ∈ Ioo a b, ∃ R ∈ F.T, VExact p (F.θ R) (w * exp r) := by
  rcases hw.eq_or_lt with h₀|h₀
  · subst w
    exact ⟨t,h,1,F.T.one_mem,by rw [zero_mul,map_one]; exact VExact.one⟩
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn
    (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (h.1.trans h.2)) h₀)
  have hq : 0 < (q:ℝ) := (by positivity : 0 < w * exp a).trans h₁
  have hu : 0 < (q:ℝ)/w := by positivity
  refine ⟨log ((q:ℝ)/w),⟨(lt_log_iff_exp_lt hu).mpr ((lt_div_iff₀' h₀).mpr h₁),
    (log_lt_iff_lt_exp hu).mpr ((div_lt_iff₀' h₀).mpr h₂)⟩,?_⟩
  rw [exp_log hu,mul_div_cancel₀ _ h₀.ne']
  exact realize_rat F (by exact_mod_cast hq.le)

lemma integral_bound {test : ℝ → ℝ → Prop} {w a b A L : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hb : a ≤ b) (hw : 0 ≤ w) (hf : Segment test w a b f)
    (h : ∀ x g R, R ∈ F.T → VExact p (F.θ R) x → test x g → g ≤ A + L*x) :
    amount a b f ≤ A*(a⁻¹-b⁻¹)+L*w*(log b-log a) := by
  have hu : Continuous (fun r => A*exp (-r)+L*w) := by fun_prop
  have h' : amount a b (fun r => A*exp (-r)+L*w) =
      A*(a⁻¹-b⁻¹)+L*w*(log b-log a) := by
    rw [amount,intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) ..) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg,integral_exp,
      exp_neg,exp_neg,exp_log ha,exp_log (ha.trans_le hb),intervalIntegral.integral_const,
      smul_eq_mul,mul_comm (log b-log a)]
  rw [← h']
  refine intervalIntegral.integral_mono_on_of_le_Ioo (log_le_log ha hb)
    (hf.1.intervalIntegrable ..) (hu.intervalIntegrable ..) ?_
  intro t ht
  by_contra! hlt
  have ho := (isOpen_Ioo.inter (isOpen_lt hu hf.1)).mem_nhds ⟨ht,hlt⟩
  obtain ⟨l,u,hl,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
  obtain ⟨r,hr,R,hT,hR⟩ := realize_dense F hw hl
  obtain ⟨ha',ht'⟩ := he hr
  have hx := h _ _ R hT hR (hf.2 _ (Ioo_subset_Icc_self ha'))
  have hv : (A*exp (-r)+L*w)*exp r < f r*exp r := mul_lt_mul_of_pos_right ht' (exp_pos r)
  rw [add_mul,mul_assoc,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',mul_one] at hv
  linarith

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Column bounds integrated over each component of a profile.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real

variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]}
variable {x g w c a b L m n : ℝ} {f : ℝ → ℝ}

def Caps (a b L m n w c g : ℝ) : Prop :=
  g ≤ L*(a⁻¹-b⁻¹)+n/2*w*(log b-log a) ∧
  g ≤ (L+m*c)*(a⁻¹-b⁻¹)+(-(n/2))*w*(log b-log a)

lemma caps (F : Fontaine p) {test : ℝ → ℝ → Prop}
    (ha : 0 < a) (hb : a ≤ b) (hw : 0 ≤ w) (hf : Segment test w a b f)
    (h : ∀ x g R, R ∈ F.T → VExact p (F.θ R) x → test x g →
      g ≤ L+n/2*x ∧ g ≤ L+m*c+(-(n/2))*x) :
    Caps a b L m n w c (amount a b f) :=
  ⟨integral_bound F ha hb hw hf (fun x g R hr ht hg => (h x g R hr ht hg).1),
   integral_bound F ha hb hw hf (fun x g R hr ht hg => (h x g R hr ht hg).2)⟩

lemma caps_one (hs : VExact p s c) (ha : 0 < a) (hb : a ≤ b) (hw : 0 ≤ w)
    (hf : Segment (One F s) w a b f) :
    Caps a b 0 1 1 w c (amount a b f) := by
  refine caps F ha hb hw hf ?_
  intro x g R ht hr hg
  obtain ⟨hu,hv⟩ := scaled hr hs hg ht
  constructor <;> linarith

lemma cap_two {R : F.A} (ht : R ∈ F.T) (hr : VExact p (F.θ R) x)
    (hs : VExact p s c) (hg : Two F s x g) : g ≤ x ∧ g ≤ 2*c-x := by
  obtain ⟨a,b,h,h'⟩ := hg R ht hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := test_low hr hs h
  constructor <;> linarith

lemma caps_two (hs : VExact p s c) (ha : 0 < a) (hb : a ≤ b) (hw : 0 ≤ w)
    (hf : Segment (Two F s) w a b f) :
    Caps a b 0 2 2 w c (amount a b f) := by
  refine caps F ha hb hw hf ?_
  intro x g R ht hr hg
  obtain ⟨hu,hv⟩ := cap_two ht hr hs hg
  constructor <;> linarith

lemma caps_three (hs : VExact p s c) (ha : 0 < a) (hb : a ≤ b) (hw : 0 ≤ w)
    (hf : Segment (Three F s) w a b f) :
    Caps a b (2/p.val) (2+1/p.val) 3 w c (amount a b f) := by
  refine caps F ha hb hw hf ?_
  intro x g R ht hr hg
  obtain ⟨a,b,r,h,h',he⟩ := hg R ht hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := test_low hr hs h
  obtain ⟨hu,hv⟩ := test_next hr hs ht zero_lt_one h'
  rw [pow_one] at hu hv
  rw [show c/(p.val:ℝ) = 1/p.val*c by ring] at hv
  constructor <;> linarith

lemma caps_extra (hs : VExact p s c) (hp : p.val = 2) (ha : 0 < a) (hb : a ≤ b)
    (hw : 0 ≤ w) (hf : Segment (Extra F s) w a b f) :
    Caps a b (3/2) (11/4) 4 w c (amount a b f) := by
  refine caps F ha hb hw hf ?_
  intro x g R ht hr hg
  obtain ⟨a,b,r,r',h,h',h'',he⟩ := hg R ht hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := test_low hr hs h
  obtain ⟨hu,hv⟩ := test_next hr hs ht zero_lt_one h'
  obtain ⟨hu',hv'⟩ := test_next hr hs ht (by decide) h''
  norm_num [hp] at hu hv hu' hv'
  constructor <;> linarith

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
The positive and negative shift bounds with scalar contacts included.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real Energy

def B : Cover → ℝ
  | .D => log 2 + log 5
  | .X => 2*log 4

def scalar (k : Cover) (p : Nat.Primes) := overlap k p.val + overlap k (p.val^2 : ℕ)

lemma scalar_nonneg (k : Cover) (p : Nat.Primes) : 0 ≤ scalar k p := by
  have h (a b : Cell) (q : ℝ) (ha : 0 ≤ a.order) (hb : 0 ≤ b.order) :
      0 ≤ intersection a b q :=
    mul_nonneg (mul_nonneg ha hb) (le_max_left ..)
  cases k <;> unfold scalar overlap <;> repeat' first | apply add_nonneg | apply h
  all_goals norm_num [DL,DH,X]

variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]} {g w c : ℝ} {k : Cover}

lemma envelope (hs : VExact p s c) (hc : 0 ≤ c) (hw : 0 ≤ w) (h : Pay F s k w g) :
    g ≤ scalar k p+B k/2*w ∧ g ≤ scalar k p+R k*c-B k/2*w := by
  have hh := scalar_nonneg k p
  cases h with
  | isoD hf hh' hg =>
    obtain ⟨h₁,h₂⟩ := caps_two hs (by norm_num) (by norm_num) hw hf
    obtain ⟨h₃,h₄⟩ := caps_one hs (by norm_num) (by norm_num) hw hh'
    rw [B,R_d]
    norm_num at h₁ h₂ h₃ h₄
    constructor <;> linarith
  | isoX hf hg =>
    obtain ⟨h₁,h₂⟩ := caps_two hs (by norm_num) (by norm_num) hw hf
    rw [B,R_x]
    norm_num at h₁ h₂
    constructor <;> linarith
  | d2 hp hf hh' hg =>
    obtain ⟨h₁,h₂⟩ := caps_extra hs hp (by norm_num) (by norm_num) hw hf
    obtain ⟨h₃,h₄⟩ := caps_three hs (by norm_num) (by norm_num) hw hh'
    rw [B,R_d]
    have hl : log 4 = 2 * log 2 := by
      rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num),two_mul]
    norm_num [hp,scalar,overlap,intersection,DL,DH] at h₁ h₂ h₃ h₄ ⊢
    rw [log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),hl] at h₁ h₂ h₃ h₄
    constructor <;> linarith
  | d3 hp hf hh' hj hg =>
    obtain ⟨h₁,h₂⟩ := caps_three hs (by norm_num) (by norm_num) hw hf
    obtain ⟨h₃,h₄⟩ := caps_two hs (by norm_num) (by norm_num) hw hh'
    obtain ⟨h₅,h₆⟩ := caps_one hs (by norm_num) (by norm_num) hw hj
    rw [B,R_d]
    norm_num [hp,scalar,overlap,intersection,DL,DH] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    rw [log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)] at h₁ h₂ h₃ h₄
    constructor <;> linarith
  | x2 hp hu hg =>
    have hx := test_four hu
    rw [R_x]
    norm_num [hp,scalar,overlap,intersection,X] at hx ⊢
    constructor <;> linarith
  | x3 hp hu hv hg =>
    have hx := test_four hu
    have hr : VExact p (F.θ 1) 0 := by rw [map_one]; exact VExact.one
    have hy := (cap_two F.T.one_mem hr hs hv).1
    rw [R_x]
    norm_num [hp,scalar,overlap,intersection,X] at hx ⊢
    constructor <;> linarith

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Determinant depth for a fixed rational line.
Adapted from OpenAI/math (Cyclic/BridgeMetric and BridgeStability)
under the Apache-2.0 license.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Shape
open Spectral Real
variable (s : Shape)
lemma wedge_le (x y : Fin 2 → ℂ) :
    ‖x 0 * y 1 - x 1 * y 0‖^2 ≤ s.Q x * s.Q y := by
  let a := s.D * ‖x 0‖
  let b := ‖2 * x 1 + s.e * x 0‖
  let c := s.D * ‖y 0‖
  let d := ‖2 * y 1 + s.e * y 0‖
  have h : 2 * ‖x 0 * y 1 - x 1 * y 0‖ ≤ ‖x 0‖ * d + b * ‖y 0‖ := by
    have e : 2 * (x 0 * y 1 - x 1 * y 0) =
        x 0 * (2 * y 1 + s.e * y 0) - (2 * x 1 + s.e * x 0) * y 0 := by ring
    rw [← Complex.norm_ofNat 2, ← norm_mul, e]
    simpa only [norm_mul] using norm_sub_le (x 0 * (2 * y 1 + s.e * y 0))
      ((2 * x 1 + s.e * x 0) * y 0)
  have := s.D_pos
  rw [Q, Q, div_mul_div_comm, ← sq, le_div_iff₀ (by positivity), ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ a*d + b*c from ?_) _).trans ?_
  · dsimp only [a,c]
    linear_combination s.D * h
  · change _ ≤ (a^2 + b^2) * (c^2 + d^2)
    linear_combination sq_nonneg (a*c - b*d)

end OAI.NumberTheory.Beal.Cyclic.Shape

namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
variable {K : Type} [Field K] [NumberField K]

def depth (A : Flag) (y : Fin 2 → K) (v : FinPlace K) : ℝ :=
  -log (v.abv (A.cross y)) - delta v y

variable {y : Fin 2 → K}

lemma depth_nonneg (A : Flag) (hA : A.cross y ≠ 0) (v : FinPlace K) :
    0 ≤ depth A y v :=
  sub_nonneg.mpr (neg_le_neg (log_le_log (v.abv.pos hA) (A.abv_cross_le ..)))

lemma total_depth (s : Shape) (A : Flag) (hA : A.cross y ≠ 0) (hy : y ≠ 0) :
    ∃ D, Weighted.Total (depth A y) D ∧ D ≤ ht s y / 2 + s.penalty A := by
  refine ⟨_, (total_log (A.cross y)).neg.sub (total_wsum (finite_delta y)), ?_⟩
  have h (σ : K →+* ℂ) : log ‖σ (A.cross y)‖ ≤ log (size s σ y) / 2 + s.penalty A := by
    have hw : ‖σ (A.cross y)‖^2 ≤ s.Q (fun k ↦ A.α k) * size s σ y := by
      rw [A.map_cross]
      exact s.wedge_le (fun i ↦ A.α i) (fun i ↦ σ (y i))
    have hl := log_le_log (pow_pos (norm_pos_iff.mpr ((map_ne_zero σ).mpr hA)) 2) hw
    rw [log_pow, log_mul (s.Q_pos A.α_ne_zero).ne' (size_pos s σ hy).ne'] at hl
    rw [s.penalty_eq]
    rw [Nat.cast_ofNat] at hl; linear_combination hl / 2
  have he := Finset.expect_le_expect (s := Finset.univ) (fun σ _ ↦ h σ)
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div] at he
  unfold ht
  linarith only [he]

lemma nonzero (A : Flag) (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0) :
    A.cross y ≠ 0 := by
  rw [Flag.cross,Ne,sub_eq_zero]
  intro he
  by_cases h : A.α 0 = 0
  · rw [h,Int.cast_zero,zero_mul] at he
    have h₁ := (mul_eq_zero.mp he.symm).resolve_right h₀
    apply A.α_ne_zero (R:=K)
    ext i
    fin_cases i
    · change (A.α 0 : K) = 0; simp [h]
    exact h₁
  have ha : (A.α 0 : K) ≠ 0 := by exact_mod_cast h
  apply hi (A.α 1 / (A.α 0 : ℚ))
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,div_mul_eq_mul_div,eq_div_iff ha,
    mul_comm,he]

lemma penalty_nonneg (A : Flag) : 0 ≤ Shape.hex.penalty A := by
  rw [Shape.penalty_eq,Shape.Q_alpha]
  apply div_nonneg _ (by norm_num)
  apply log_nonneg
  rw [one_le_div Shape.hex.D_pos]
  have hq : (0:ℤ) < (A.α 0)^2 + A.α 0*A.α 1 + (A.α 1)^2 := by
    by_cases h : A.α 0 = 0
    · have h₁ : A.α 1 ≠ 0 := by
        intro hh
        exact A.α_ne_zero (R:=ℤ) (by ext i; fin_cases i <;> simp [h,hh])
      rw [h]; simpa using sq_pos_of_ne_zero h₁
    nlinarith [sq_pos_of_ne_zero h,sq_nonneg (A.α 0+2*A.α 1)]
  have h₁ : (1:ℝ) ≤ (A.α 0:ℝ)^2 + (A.α 0:ℝ)*A.α 1 + (A.α 1:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ (A.α 0)^2 + A.α 0*A.α 1 + (A.α 1)^2 by omega)
  have h₂ := Shape.hex.D_sq
  norm_num [Shape.e] at h₂ ⊢
  nlinarith

end OrderTriple.Mass
end

/-
SPDX-License-Identifier: Apache-2.0
Depth, slopes and linewise upper bounds for the two profiles.
-/

noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Column Energy
variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : Cover} {v : FinPlace K} {w r : ℝ} {A : Flag}

def Aligned (A A' : Flag) := A.α = A'.α ∨ A.α = - A'.α

lemma aligned_eq {A A' : Flag} (h : Aligned A A') (y : Fin 2 → K) (v : FinPlace K) :
    depth A y v = depth A' y v ∧ Shape.hex.penalty A = Shape.hex.penalty A' := by
  rcases h with h|h
  · simp only [depth,Flag.cross,Shape.penalty,h,and_self]
  have he : A.cross y = -(A'.cross y) := by
    simp only [Flag.cross,h,Pi.neg_apply,Int.cast_neg]
    ring
  rw [depth,depth,he,v.abv.map_neg]
  exact ⟨rfl,by simp [Shape.penalty,h]⟩

def Accept (k : Cover) (y : Fin 2 → K) (v : FinPlace K) (w r : ℝ) (A : Flag) : Prop :=
  0 ≤ w ∧ A.pivot y ≠ 0 ∧ VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, Pay F (v.embedding (A.slope y)) k w
      ((r + contact k v.resPrime/2)/lp v + Shape.hex.penalty A*w)

lemma val_slope (hn : A.cross y ≠ 0) (hh : Accept k y v w r A) :
    VExact v.resPrime.val (v.embedding (A.slope y)) (depth A y v/lp v) := by
  obtain ⟨_,hp,hv,_⟩ := hh
  have he : ‖v.embedding (A.slope y)‖ ≤ 1 := by simpa [VBound] using hv
  rw [v.norm_embedding,Flag.slope,map_div₀,
    div_le_iff₀ (v.abv.pos hp),one_mul] at he
  have hn' : v.embedding (A.slope y) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hn hp)
  have hl : -log ‖v.embedding (A.slope y)‖ = depth A y v := by
    rw [depth,delta,v.norm_embedding,Flag.slope,map_div₀,log_div (v.abv.pos hn).ne'
      (v.abv.pos hp).ne',A.max_abv_eq,max_eq_left he]
    ring
  rw [← hl]
  exact VExact.of_log hn'

lemma local_caps (hn : A.cross y ≠ 0) (h : Accept k y v w r A) :
    r ≤ contact k v.resPrime/2 + Column.B k/2*(w*lp v) - Shape.hex.penalty A*(w*lp v) ∧
    r ≤ contact k v.resPrime/2 + R k*depth A y v - Column.B k/2*(w*lp v) -
      Shape.hex.penalty A*(w*lp v) := by
  obtain ⟨F⟩ := Jets.nonempty_fontaine v.resPrime
  have hs := (val_slope hn h).coe
  have hp := lp_pos v
  obtain ⟨hu,hv⟩ := envelope hs (hs.bound_iff.mp h.2.2.1.coe) h.1 (h.2.2.2 F)
  have he : contact k v.resPrime = lp v*scalar k v.resPrime := contact_eq k _
  have hu' := mul_le_mul_of_nonneg_right hu hp.le
  have hv' := mul_le_mul_of_nonneg_right hv hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hu' hv'
  rw [sub_mul,add_mul,mul_assoc (R k),div_mul_cancel₀ _ hp.ne'] at hv'
  rw [he] at hu' hv' ⊢
  constructor <;> linarith only [hu',hv']

end OrderTriple.Mass
end

/-
SPDX-License-Identifier: Apache-2.0
The scalar bound for the two profiles.
-/

noncomputable section
namespace OrderTriple.Mass
open Real Energy Column

lemma base_nonneg (k : Cover) : 0 ≤ B k := by
  cases k
  · exact add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))
  exact mul_nonneg (by norm_num) (log_nonneg (by norm_num))

lemma scalar_bound (k : Cover) : C k - B k*R k ≤ arch k := by
  have hΓ : Γ ≤ 2.8 := by
    have h := log_le_log (by positivity : 0 < 2*π) (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow,Nat.cast_ofNat] at h
    unfold Γ
    linarith only [h,log_two_lt_d9,eulerMascheroniConstant_lt_two_thirds]
  have he := fee_eq k
  cases k
  · rw [B,C_d,R_d]
    rw [C_d,R_d,Cover.fee,phiD] at he
    rw [div_eq_iff (by norm_num)] at he
    have h₇ := log_le_log (by norm_num : (0:ℝ)<5) (show (5:ℝ) ≤ 7 by norm_num)
    linarith only [he,hΓ,h₇,log_two_gt_d9,log_three_lt_d9,log_five_gt_d9]
  rw [B,C_x,R_x,show log 4 = 2*log 2 by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num),two_mul]]
  rw [C_x,R_x,Cover.fee,phiX] at he
  rw [div_eq_iff (by norm_num)] at he
  linarith only [he,hΓ,log_two_gt_d9,log_three_lt_d9,log_five_lt_d9]

end OrderTriple.Mass
end

/-
SPDX-License-Identifier: Apache-2.0
Unrestricted rational flag weights for the two profiles, from
the balanced case only. Equality in the mass constraint is included
in the elementary single-column argument.
-/

noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Energy Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : Cover} {v : FinPlace K}

def excess (A : Flag) (f : FinPlace K → Flag) (w : FinPlace K → ℝ) (v : FinPlace K) :=
  if Aligned A (f v) then w v*lp v else -(w v*lp v)

def Balanced (k : Cover) (f : FinPlace K → Flag) (w : FinPlace K → ℝ) : Prop :=
  ∀ A : Flag, wsum (excess A f w) < R k

lemma column_bound (A : Flag) (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w : FinPlace K → ℝ} {r : ℝ}
    (h : Accept k y v (w v) r (f v)) :
    r ≤ contact k v.resPrime/2 + R k*depth A y v -
      (Column.B k/2+Shape.hex.penalty A)*excess A f w v := by
  obtain ⟨h₁,h₂⟩ := local_caps (nonzero _ h₀ hi) h
  rw [excess]
  split
  next h =>
    rw [(aligned_eq h y v).1,(aligned_eq h y v).2]
    linarith only [h₂]
  have hw := mul_nonneg h.1 (lp_pos v).le
  linarith only [h₁,mul_nonneg (mass_pos k).le (depth_nonneg A (nonzero A h₀ hi) v),
    mul_nonneg (penalty_nonneg A) hw, mul_nonneg (penalty_nonneg (f v)) hw]

lemma unbalanced (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w r : FinPlace K → ℝ} {T : ℝ}
    (hw : w.HasFiniteSupport) (hr : Total r T) (h : ∀ v, Accept k y v (w v) (r v) (f v))
    (hu : ¬Balanced k f w) : T ≤ R k * (ht .hex y/2) + arch k/2 := by
  unfold Balanced at hu
  push Not at hu
  obtain ⟨A,hA⟩ := hu
  have hx := total_wsum' (f:=excess A f w) (by
    filter_upwards [(total_wsum hw).eventually] with v hv
    simp [excess,hv])
  have hy : y ≠ 0 := fun e => h₀ (by rw [e]; rfl)
  obtain ⟨D,hD,hd⟩ := total_depth .hex A (nonzero A h₀ hi) hy
  have hs := hr.le ((((total_contact K k).div 2).add (hD.mul (R k))).sub
    (hx.mul (Column.B k/2 + Shape.hex.penalty A))) (fun v => column_bound A h₀ hi (h v))
  have hm := mul_le_mul_of_nonneg_left hd (mass_pos k).le
  have hp := mul_le_mul_of_nonneg_left hA
    (add_nonneg (div_nonneg (base_nonneg k) (by norm_num : (0:ℝ) ≤ 2)) (penalty_nonneg A))
  linarith only [scalar_bound k,hs,hm,hp]

def BalancedBound (k : Cover) : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    (y : Fin 2 → E), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.Ready y →
    ∀ (f : FinPlace E → Flag) (w r : FinPlace E → ℝ) (T : ℝ),
      w.HasFiniteSupport → Total r T → (∀ v, Accept k y v (w v) (r v) (f v)) →
      Balanced k f w → T ≤ R k * (ht .hex y/2) + arch k/2

theorem balanced_absolute (h : BalancedBound k) : Absolute k := by
  intro E _ _ _ _ y h₀ hi hq' w r T hw hr hv
  have he (v) : ∃ A, Accept k y v (w v) (r v) A := hv v
  choose f hf using he
  by_cases hh : Balanced k f w
  · exact h y h₀ hi hq' f w r T hw hr hf hh
  exact unbalanced h₀ hi hw hr hf hh

theorem of_balanced (h : ∀ k, BalancedBound k) {a b c : ℕ}
    (hs : PrimitiveSum a b c) (e : a+b=c) (fa : Full 3 a) (fb : Full 3 b) (fc : Full 3 c) :
    c^4362877 < (2^42 : ℕ)^4362877 * (base (a*b*c))^17550000 :=
  of_absolute (fun i => balanced_absolute (h i)) hs e fa fb fc

end OrderTriple.Mass
end
