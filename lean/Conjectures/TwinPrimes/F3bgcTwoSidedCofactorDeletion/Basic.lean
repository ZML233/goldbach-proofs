import Conjectures.TwinPrimes.F3bgcFlatSliceShiftedPrimes
import Conjectures.TwinPrimes.F3bgcFracEnergyAndCubicScaling
import Conjectures.TwinPrimes.F3bgcTwoSidedCofactorDeletion.Inverse

/-
SPDX-License-Identifier: Apache-2.0
Finite estimates for monic polynomials. We measure all losses in integer
powers of three. A fixed number of iterations of square extraction suffices
to bound the number of polynomials supported on a prescribed divisor.
-/
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

namespace Cofactor
open FlatThree

variable {a b c d n k j i m s : ℕ} {x y z l : ℤ} {A B P Q F g f : R}

def q (x : ℤ) : ℝ := (3:ℝ)^x

theorem qp (x : ℤ) : 0 < q x := by unfold q; positivity
theorem qn (x : ℤ) : 0 ≤ q x := (qp x).le
theorem qne (x : ℤ) : q x ≠ 0 := (qp x).ne'
theorem qle (h : x ≤ y) : q x ≤ q y := zpow_le_zpow_right₀ (by norm_num) h
theorem qiff : q x ≤ q y ↔ x ≤ y := zpow_le_zpow_iff_right₀ (by norm_num)
theorem qm (x y : ℤ) : q x * q y = q (x+y) := (zpow_add₀ (by norm_num : (3:ℝ) ≠ 0) x y).symm
theorem qd (x y : ℤ) : q x / q y = q (x-y) := (zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0) x y).symm
theorem qi (x : ℤ) : (q x)⁻¹ = q (-x) := (zpow_neg _ x).symm
theorem qpow (x : ℤ) (j : ℕ) : q x ^ j = q (x*j) := by
  unfold q
  rw [zpow_mul,zpow_natCast]
@[simp] theorem qzero : q 0 = 1 := zpow_zero _
theorem qone : q 1 = 3 := zpow_one _
theorem qnat (n : ℕ) : q n = (3:ℝ)^n := zpow_natCast _ _
theorem cqnat (n : ℕ) : (q n : ℂ) = 3^n := by rw [qnat]; push_cast; rfl
theorem qlarge (h : 0 ≤ x) : 1 ≤ q x := qzero ▸ qle h
theorem qadd (h : x < z) (g : y < z) : q x + q y ≤ q z := by
  have ht : q z = q (z-1) * 3 := by rw [← qone,qm,sub_add_cancel]
  rw [ht]
  linarith [qle (show x ≤ z-1 by omega),qle (show y ≤ z-1 by omega),qp (z-1)]
theorem qmul {a b : ℝ} (h : a ≤ q x) (g : b ≤ q y) (ha : 0 ≤ a) :
    a*b ≤ q (x+y) := by rw [← qm]; exact (mul_le_mul_of_nonneg_left g ha).trans (mul_le_mul_of_nonneg_right h (qn _))
theorem qsum {a b : ℝ} (h : a ≤ q x) (g : b ≤ q y) (h₁ : x < z) (h₂ : y < z) :
    a+b ≤ q z := (add_le_add h g).trans (qadd h₁ h₂)
theorem qv (k : ℕ) : ((V k).card:ℝ) = q k := by rw [vCard,qnat]; norm_cast
theorem qM (k : ℕ) : ((M k).card:ℝ) = q k := by rw [mCard,qnat]; norm_cast

variable {ι υ : Type} {T : Finset ι} {U₁ : Finset υ}

theorem card_sub (hT : (T.card:ℝ) ≤ q x) (p : ι → Prop) [DecidablePred p] :
    ((T.filter p).card:ℝ) ≤ q x := le_trans (by exact_mod_cast card_filter_le T p) hT

theorem cardV (p : R → Prop) [DecidablePred p] (n : ℕ) :
    (((V n).filter p).card:ℝ) ≤ q n := card_sub (qv n).le p

theorem cardM (p : R → Prop) [DecidablePred p] (n : ℕ) :
    (((M n).filter p).card:ℝ) ≤ q n := card_sub (qM n).le p

theorem card_prod (hT : (T.card:ℝ) ≤ q x) (hU : (U₁.card:ℝ) ≤ q y) :
    ((T ×ˢ U₁).card:ℝ) ≤ q (x+y) := by
  rw [card_product,Nat.cast_mul]
  exact qmul hT hU (by positivity)

theorem sum_q {f : ι → ℝ} (hT : (T.card:ℝ) ≤ q x) (hf : ∀ i ∈ T, f i ≤ q y) :
    ∑ i ∈ T, f i ≤ q (x+y) := by
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,nsmul_eq_mul,← qm]
  exact mul_le_mul_of_nonneg_right hT (qn _)

theorem norm_q {f : ι → ℂ} (hT : (T.card:ℝ) ≤ q x) (hf : ∀ i ∈ T, ‖f i‖ ≤ q y) :
    ‖∑ i ∈ T, f i‖ ≤ q (x+y) := (norm_sum_le _ _).trans (sum_q hT hf)

theorem sum_q' {f : ι → ℝ} (hT : (T.card:ℝ) ≤ q x) (hf : ∀ i ∈ T, f i ≤ q y)
    (h : x+y ≤ z) : ∑ i ∈ T, f i ≤ q z := (sum_q hT hf).trans (qle h)

theorem norm_q' {f : ι → ℂ} (hT : (T.card:ℝ) ≤ q x) (hf : ∀ i ∈ T, ‖f i‖ ≤ q y)
    (h : x+y ≤ z) : ‖∑ i ∈ T, f i‖ ≤ q z := (norm_q hT hf).trans (qle h)

theorem prod_q {f : ι → ℝ} {g : ι → ℤ} (hf : ∀ i ∈ T, 0 ≤ f i)
    (hu : ∀ i ∈ T, f i ≤ q (g i)) :
    ∏ i ∈ T, f i ≤ q (∑ i ∈ T, g i) := by
  refine (Finset.prod_le_prod₀ hf hu).trans ?_
  clear hu hf
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [prod_insert ha,sum_insert ha,← qm]
    exact mul_le_mul_of_nonneg_left ih (qn _)

theorem card_by [DecidableEq υ] {f : ι → υ} (hf : ∀ i ∈ T, f i ∈ U₁) (hU : (U₁.card:ℝ) ≤ q x)
    (hT : ∀ u ∈ U₁, ((T.filter fun i => f i = u).card:ℝ) ≤ q y) :
    (T.card:ℝ) ≤ q (x+y) := by
  have he := card_eq_sum_card_fiberwise (f := f) (s := T) (t := U₁) hf
  rw [he,Nat.cast_sum]
  exact sum_q hU hT

theorem support_iter (hs : Small (5*n) k) (he : F.Monic) (hd : F.natDegree ≤ 100*n)
    (m b : ℕ) : (smoothSet F m).card ≤ 3^(m / 2^b + 1 + b*k) := by
  induction b generalizing m with
  | zero =>
    simp only [pow_zero,Nat.div_one,zero_mul,add_zero]
    exact (card_filter_le _ _).trans (vCard _).le
  | succ b ih =>
    let T := smoothSet F (m/2) ×ˢ divs F
    have hi : smoothSet F m ⊆ T.image (fun z => z.1^2*z.2) := by
      intro p hp
      obtain ⟨hm,hdeg,j,hj⟩ := smooth_mem.mp hp
      obtain ⟨r,v,h₁,h₂,hsv⟩ := square_part hm.ne_zero
      have hv := (h₁.pow 2).of_mul_monic_left (show (r^2*v).Monic from hsv ▸ hm)
      have hv' : v ∣ p := ⟨r^2,hsv.trans (mul_comm _ _)⟩
      have hdegx := congrArg natDegree hsv
      rw [(h₁.pow 2).natDegree_mul hv,natDegree_pow] at hdegx
      refine mem_image.mpr ⟨(r,v),mem_product.mpr ⟨smooth_mem.mpr ⟨h₁,by dsimp;omega,j,?_⟩,?_⟩,hsv.symm⟩
      · exact dvd_trans (show r ∣ p from hsv.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) hj
      · exact (div_mem he.ne_zero).mpr ⟨hv,h₂.isRadical j _ (hv'.trans hj)⟩
    refine (card_le_card hi).trans (card_image_le.trans ?_)
    unfold T
    rw [card_product,pow_succ' (2:ℕ),← Nat.div_div_eq_div_mul,Nat.succ_mul,
      ← add_assoc _ _ k,pow_add _ _ k]
    exact Nat.mul_le_mul (ih _) (hs.div _ he.ne_zero (by omega))

structure Budget (n s : ℕ) : Prop where
  big : 10 ≤ s
  pos : 0 < n
  poly : 100*n+1 ≤ 3^s
  div : ∀ f : R, f ≠ 0 → f.natDegree ≤ 100*n → (divs f).card ≤ 3^s
  div9 : ∀ f : R, f ≠ 0 → f.natDegree ≤ 100*n → (divs f).card ^ 9 ≤ 3^s
  smooth : ∀ f : R, f.Monic → f.natDegree ≤ 100*n →
    (smoothSet f (100*n)).card ≤ 3^s

theorem Budget.dv (h : Budget n s) (hf : f ≠ 0) (hd : f.natDegree ≤ 100*n) :
    ((divs f).card:ℝ) ≤ q s := by rw [qnat]; exact_mod_cast h.div _ hf hd

theorem Budget.sm (h : Budget n s) (hf : f.Monic) (hd : f.natDegree ≤ 100*n)
    (hm : m ≤ 100*n) : ((smoothSet f m).card:ℝ) ≤ q s := by
  rw [qnat]
  have hi : smoothSet f m ⊆ smoothSet f (100*n) := by
    intro g hg
    obtain ⟨h₁,h₂,h₃⟩ := smooth_mem.mp hg
    exact smooth_mem.mpr ⟨h₁,h₂.trans hm,h₃⟩
  exact_mod_cast (card_le_card hi).trans (h.smooth f hf hd)

theorem Budget.num (h : Budget n s) (hm : m ≤ 100*n+1) :
    (m:ℝ) ≤ q s := by rw [qnat]; exact_mod_cast hm.trans h.poly

theorem Budget.rg (h : Budget n s) (hm : m ≤ 100*n+1) :
    ((range m).card:ℝ) ≤ q s := by rw [card_range]; exact h.num hm

theorem Budget.diag (h : Budget n s) (ha : a ≤ n) (hb : b ≤ a) :
    (((EEFR.SS a b ×ˢ EEFR.SS a b).filter
      (fun z => EEFR.UU z.1 * EEFR.PP z.2 = EEFR.UU z.2 * EEFR.PP z.1)).card:ℝ)
      ≤ q (2*(a:ℤ)+2*b+10*s) := by
  have hd (p : R) (hp : p.Monic) (hk : p.natDegree ≤ 2*a+b) :
      (EEFR.Dv p).card ≤ 3^s := by
    have he : EEFR.Dv p = divs p := by
      ext d
      rw [EEFR.mem_Dv hp.ne_zero,div_mem hp.ne_zero]
    rw [he]
    exact h.div _ hp.ne_zero (by omega)
  have h' := EEFR.Nexact_bound a b (3^s) (by exact Nat.one_le_pow _ _ (by decide)) hd
  have hb' : b-a = 0 := by omega
  have hh : (a+1)^2 ≤ (3^s)^2 := Nat.pow_le_pow_left ((show a+1 ≤ 100*n+1 by omega).trans h.poly) _
  have hi : 2 * ((a+1)^2 * (3^s)^7 * 3^(2*a+2*b+(b-a))) ≤ 3^(2*a+2*b+10*s) := by
    have h2 : 2 ≤ 3^s := le_trans (by decide : 2 ≤ 3^1) (Nat.pow_le_pow_right (by decide) (by have := h.big; omega))
    refine (Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))).trans ?_
    simp only [hb',add_zero,← pow_mul,← pow_add]
    exact (congrArg (fun x : ℕ => (3:ℕ)^x) (by omega : s+(s*2+s*7+(2*a+2*b))=2*a+2*b+10*s)).le
  rw [show 2*(a:ℤ)+2*b+10*s = ((2*a+2*b+10*s:ℕ):ℤ) by omega,qnat]
  exact_mod_cast h'.trans hi


theorem budget_params (W : ℕ) (hW : 0 < W) :
    ∃ K : ℕ, ∀ n s : ℕ, K ≤ s → 0 < n → n < W*(s+1) → Budget n s := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (400*W) (show (1:ℕ) < 2 by decide)
  have hbp : 0 < b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hb
    omega
  obtain ⟨K,hK⟩ := uniform_params 1 (5*W*(2*b)) (by positivity)
  refine ⟨10+200*W+(2*b)*K,fun n s hs hn hsn => ?_⟩
  let t := s/(2*b)
  have h₁ : K ≤ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; omega)
  have h₂ : 2*b*t ≤ s := Nat.mul_div_le s _
  have h₃ : s+1 ≤ (2*b)*(t+1) := Nat.lt_mul_div_succ _ (by positivity)
  have h₄ : 5*n < 5*W*(2*b)*(t+1) := by
    rw [mul_assoc (5*W) (2*b),mul_assoc 5 W]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hsn (Nat.mul_le_mul_left _ h₃)) (by decide)
  have sm := (hK _ _ h₁ (by omega) h₄).1
  have ht : t ≤ s := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*b)).trans h₂
  refine ⟨by omega,hn,poly_exp (W := 100*W) (by omega) ?_,?_,?_,?_⟩
  · rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hsn (by decide)
  · intro F hf hd
    exact (sm.div _ hf (by omega)).trans (Nat.pow_le_pow_right (by decide) ht)
  · intro F hf hd
    have hb₀ : 5 ≤ b := by
      by_contra! hu
      have : 2^b ≤ 16 := Nat.pow_le_pow_right (by decide) (by omega : b ≤ 4)
      omega
    refine (Nat.pow_le_pow_left (sm.div _ hf (by omega)) 9).trans ?_
    rw [← pow_mul,mul_comm t]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ (by omega : 9 ≤ 2*b)).trans h₂)
  intro F hf hd
  refine (support_iter sm hf hd _ b).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_assoc 2] at h₂
  have hs' : s+1 ≤ 4*(s-b*t) := by omega
  have hp : 100*n < (s-b*t)*2^b := by
    calc
      _ < 100*(W*(s+1)) := Nat.mul_lt_mul_of_pos_left hsn (by decide)
      _ ≤ 100*(W*(4*(s-b*t))) := by gcongr
      _ = (s-b*t)*(400*W) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb.le
  have hp' := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hp
  omega

/- Residues and inverses -/

abbrev Res (m : R) := R ⧸ Ideal.span {m}
abbrev red (m : R) : R →+* Res m := Ideal.Quotient.mk _

theorem req {x y : R} : red P x = red P y ↔ P ∣ x-y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem rz {x : R} : red P x = 0 ↔ P ∣ x :=
  Ideal.Quotient.eq_zero_iff_dvd P x

theorem req_mod {x y : R} : red P x = red P y ↔ x % P = y % P := by
  rw [req,← EuclideanDomain.mod_eq_zero,Polynomial.sub_mod,sub_eq_zero]

@[simp] theorem rmod (P x : R) : red P (x % P) = red P x := by
  rw [req]
  exact dvd_neg.mp (by rw [neg_sub]; exact EEFT.dvd_sub_mod _ _)

theorem rdown {x y : R} (h : P ∣ Q) (e : red Q x = red Q y) :
    red P x = red P y := req.mpr (h.trans (req.mp e))

theorem rdown₀ {x : R} (h : P ∣ Q) (e : red Q x = 0) :
    red P x = 0 := rz.mpr (h.trans (rz.mp e))

theorem rSelf (P : R) : red P P = 0 := rz.mpr (dvd_refl _)

theorem rcrt {x y : R} (h : IsCoprime P Q) :
    red (P*Q) x = red (P*Q) y ↔ red P x = red P y ∧ red Q x = red Q y := by
  simp only [req]
  exact ⟨fun e => ⟨(dvd_mul_right _ _).trans e,(dvd_mul_left _ _).trans e⟩,
    fun e => h.mul_dvd e.1 e.2⟩

theorem cop_congr {x y : R} (he : red P x = red P y) :
    IsCoprime x P ↔ IsCoprime y P := by
  rw [← EEFT.isCoprime_mod_iff,req_mod.mp he,EEFT.isCoprime_mod_iff]

theorem mod_v (h : P.Monic) (e : f ∈ V P.natDegree) : f % P = f := by
  rw [mod_eq_self_iff h.ne_zero,degree_eq_natDegree h.ne_zero]
  exact vMem.mp e

theorem r_inj (h : P.Monic) (hx : A ∈ V P.natDegree) (hy : B ∈ V P.natDegree)
    (he : red P A = red P B) : A = B := by
  rw [req_mod,mod_v h hx,mod_v h hy] at he
  exact he

theorem vsmall (h : f ∈ V m) (h' : m ≤ P.natDegree) (_hP : P.Monic)
    (he : P ∣ f) : f = 0 := by
  by_contra hf
  exact (not_le.mpr ((vLt h hf).trans_le h')) (natDegree_le_of_dvd he hf)

def iv (m x : R) := if h : IsCoprime x m then h.choose else 0

theorem ri (h : IsCoprime A P) : red P (iv P A) * red P A = 1 := by
  obtain ⟨b,hb⟩ := h.choose_spec
  have e := congrArg (red P) hb
  simp only [map_add,map_mul,rSelf,mul_zero,add_zero,map_one] at e
  simpa only [iv,dite_eq_left h] using e

theorem ir (h : IsCoprime A P) : red P A * red P (iv P A) = 1 := by rw [mul_comm,ri h]

theorem iv_cop (h : IsCoprime A P) : IsCoprime (iv P A) P := by
  have he : red P (iv P A*A) = red P 1 := by rw [map_mul,ri h,map_one]
  exact ((cop_congr he).mpr isCoprime_one_left).of_isCoprime_of_dvd_left (dvd_mul_right _ _)

theorem riv (h : IsCoprime A P) (he : red P f * red P A = 1) :
    red P f = red P (iv P A) := by
  rw [← one_mul (red P f),← ri h,mul_assoc,mul_comm (red P A),he,mul_one]

theorem iv_rcongr (h : IsCoprime A P) (he : red P A = red P B) :
    red P (iv P A) = red P (iv P B) :=
  riv ((cop_congr he).mp h) (by rw [← he,ri h])

theorem iv_down (h : IsCoprime A Q) (hd : P ∣ Q) :
    red P (iv Q A) = red P (iv P A) := by
  apply riv (h.of_isCoprime_of_dvd_right hd)
  rw [← map_mul,← map_one (red P)]
  exact rdown hd (by rw [map_mul,ri h,map_one])

theorem iv_mul (ha : IsCoprime A P) (hb : IsCoprime B P) :
    red P (iv P (A*B)) = red P (iv P A)*red P (iv P B) := by
  rw [← map_mul]
  symm
  apply riv (ha.mul_left hb)
  rw [map_mul,map_mul,mul_mul_mul_comm,ri ha,ri hb,mul_one]

theorem iv_cancel {x : R} (h : IsCoprime A P)
    (e : red P (iv P A) = red P (iv P x)) (hx : IsCoprime x P) : red P A = red P x := by
  rw [← one_mul (red P A),← ir hx,mul_assoc,← e,ri h,mul_one]

theorem r_exists (P : R) (hf : P.Monic) (x : Res P) :
    ∃ y ∈ V P.natDegree, red P y = x := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_,vMod hf y,rmod _ _⟩

/- Additive characters at finite places -/

def ψ (m f : R) : ℂ :=
  ZMod.stdAddChar ((f % m).coeff (m.natDegree-1))

theorem ψ_r {a b : R} (he : red P a = red P b) : ψ P a = ψ P b := by
  unfold ψ
  rw [req_mod.mp he]

@[simp] theorem ψ_mod (P f : R) : ψ P (f % P) = ψ P f := ψ_r (rmod _ _)
@[simp] theorem ψ_zero (P : R) : ψ P 0 = 1 := by simp [ψ]
@[simp] theorem ψ_norm (P f : R) : ‖ψ P f‖ = 1 := AddChar.norm_apply _ _
theorem ψ_ne (P f : R) : ψ P f ≠ 0 := norm_ne_zero_iff.mp (by rw [ψ_norm]; norm_num)
theorem ψ_add (P a b : R) : ψ P (a+b) = ψ P a * ψ P b := by
  rw [ψ,Polynomial.add_mod,coeff_add,AddChar.map_add_eq_mul]; rfl
theorem ψ_neg (P a : R) : ψ P (-a) = conj (ψ P a) := by
  rw [ψ,Polynomial.neg_mod,coeff_neg,AddChar.map_neg_eq_conj]; rfl
theorem ψ_sub (P a b : R) : ψ P (a-b) = ψ P a * conj (ψ P b) := by
  rw [sub_eq_add_neg,ψ_add,ψ_neg]
theorem ψ_cancel (P a : R) : ψ P a * ψ P (-a) = 1 := by rw [← ψ_add,add_neg_cancel,ψ_zero]
theorem ψ_dvd (he : P ∣ f) : ψ P f = 1 := by
  rw [← ψ_zero P]
  exact ψ_r (by rw [map_zero,rz]; exact he)

theorem ψ_small (h : P.Monic) (hx : f ∈ V P.natDegree) :
    ψ P f = ZMod.stdAddChar (f.coeff (P.natDegree-1)) := by
  rw [ψ,mod_v h hx]

theorem ψ_low (h : P.Monic) (hx : f ∈ V (P.natDegree-1)) :
    ψ P f = 1 := by
  rw [ψ_small h (vMono hx (by omega)),vCoeff.mp hx _ le_rfl,AddChar.map_zero_eq_one]

theorem ψ_scale (hp : P.Monic) (hq : Q.Monic) (x : R) :
    ψ (P*Q) (x*Q) = ψ P x := by
  have hr : red (P*Q) (x*Q) = red (P*Q) (x % P * Q) := by
    rw [req,← sub_mul]
    exact mul_dvd_mul (EEFT.dvd_sub_mod _ _) (dvd_refl _)
  rw [ψ_r hr,← ψ_mod P x]
  have hv := vMod hp x
  by_cases hz : x % P = 0
  · simp [hz]
  have hd := vLt hv hz
  have he : x % P * Q ∈ V (P*Q).natDegree := by
    apply (vIff).mpr
    right
    rw [hp.natDegree_mul hq,natDegree_mul hz hq.ne_zero]
    omega
  rw [ψ_small (hp.mul hq) he,ψ_small hp hv,hp.natDegree_mul hq,
    show P.natDegree+Q.natDegree-1=P.natDegree-1+Q.natDegree by omega,
    coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl,hq.coeff_natDegree,mul_one]

theorem ψ_crt (hp : P.Monic) (hq : Q.Monic) (hc : IsCoprime P Q) (x : R) :
    ψ (P*Q) x = ψ P (x*iv P Q) * ψ Q (x*iv Q P) := by
  rw [← ψ_scale hp hq,← ψ_scale hq hp, mul_comm Q P, ← ψ_add]
  apply ψ_r
  rw [rcrt hc]
  constructor
  · simp only [map_add,map_mul,rSelf,mul_zero,add_zero,mul_assoc,ri hc.symm,mul_one]
  · simp only [map_add,map_mul,rSelf,mul_zero,zero_add,mul_assoc,ri hc,mul_one]

theorem ψ_recip (hp : P.Monic) (hq : Q.Monic) (hc : IsCoprime P Q) (x : R) :
    ψ P (x*iv P Q) = ψ Q (-(x*iv Q P)) * ψ (P*Q) x := by
  rw [ψ_crt hp hq hc]
  have := ψ_cancel Q (x*iv Q P)
  linear_combination -ψ P (x*iv P Q) * this

theorem ψ_recip_low (hp : P.Monic) (hq : Q.Monic) (hc : IsCoprime P Q)
    (hx : f ∈ V ((P*Q).natDegree-1)) :
    ψ P (f*iv P Q) = ψ Q (-(f*iv Q P)) := by
  rw [ψ_recip hp hq hc,ψ_low (hp.mul hq) hx,mul_one]

theorem ψ_top (hp : P.Monic) (hx : f ∈ V a) (hy : g ∈ M b)
    (ha : 0 < a) (hab : P.natDegree = a+b) :
    ψ P (f*g) = ZMod.stdAddChar (f.coeff (a-1)) := by
  obtain ⟨hg,hg'⟩ := mMem.mp hy
  by_cases hf : f = 0
  · simp [hf]
  have hd := vLt hx hf
  have ht : f*g ∈ V P.natDegree := by
    refine vIff.mpr (.inr ?_)
    rw [natDegree_mul hf hg.ne_zero]
    omega
  rw [ψ_small hp ht,show P.natDegree-1=a-1+g.natDegree by omega,
    coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl,hg.coeff_natDegree,mul_one]

theorem memX (a : ℕ) : (X^a:R) ∈ M a := mMem.mpr ⟨monic_X_pow _,natDegree_X_pow _⟩

theorem vNeg' (hx : f ∈ V a) : -f ∈ V a := by
  simpa only [zero_sub] using vSub (vZero _) hx

theorem vtrans (h : g ∈ V a) (F : R → ℂ) :
    ∑ t ∈ V a, F (t+g) = ∑ t ∈ V a, F t := by
  apply sum_bij' (fun t _ => t+g) (fun t _ => t-g)
  · exact fun _ ht => vAdd ht h
  · exact fun _ ht => vSub ht h
  · exact fun _ _ => add_sub_cancel_right _ _
  · exact fun _ _ => sub_add_cancel _ _
  · exact fun _ _ => rfl

theorem vvanish {F : R → ℂ} (ha : ∀ x y, F (x+y) = F x * F y)
    (hg : g ∈ V a) (hne : F g ≠ 1) : ∑ x ∈ V a, F x = 0 := by
  have hi := vtrans hg F
  simp_rw [ha,← sum_mul] at hi
  exact (mul_eq_zero.mp (show (∑ x ∈ V a, F x)*(F g-1)=0 by rw [mul_sub,hi,mul_one,sub_self])).resolve_right
    (sub_ne_zero.mpr hne)

theorem orth_trivial (hp : P.Monic) (hf : f % P ∈ V (P.natDegree-a)) (ha : a ≤ P.natDegree)
    (ht : g ∈ V a) : ψ P (f*g) = 1 := by
  have he : red P (f*g) = red P (f % P *g) := by rw [map_mul,map_mul,rmod]
  rw [ψ_r he]
  apply ψ_low hp
  by_cases h1 : f % P = 0
  · rw [h1,zero_mul]; exact vZero _
  by_cases h2 : g = 0
  · rw [h2,mul_zero]; exact vZero _
  refine vIff.mpr (.inr ?_)
  rw [natDegree_mul h1 h2]
  have := vLt hf h1
  have := vLt ht h2
  omega

theorem orth_witness (hp : P.Monic) (hf : f % P ∉ V (P.natDegree-a)) :
    ∃ t ∈ V a, ψ P (f*t) ≠ 1 := by
  have h0 : f % P ≠ 0 := fun h => hf (h.symm ▸ vZero _)
  have ht := vLt (vMod hp f) h0
  have hf' : P.natDegree-a ≤ (f % P).natDegree :=
    le_of_not_gt fun e => hf (vIff.mpr (.inr e))
  let i := P.natDegree-1-(f % P).natDegree
  have he : (f % P).natDegree + i = P.natDegree-1 := by unfold i; omega
  have hv : (X^i:R) ∈ V a :=
    vIff.mpr (.inr (by rw [natDegree_X_pow]; unfold i; omega))
  have hm : f % P * X^i ∈ V P.natDegree := by
    apply vIff.mpr
    right
    rw [natDegree_mul h0 (pow_ne_zero _ X_ne_zero),natDegree_X_pow,he]
    omega
  refine ⟨_,hv,?_⟩
  rw [ψ_r (show red P (f*X^i) = red P (f % P * X^i) by rw [map_mul,map_mul,rmod]),
    ψ_small hp hm,← he,coeff_mul_X_pow,← leadingCoeff]
  intro h
  have hn : (f % P).leadingCoeff = 0 :=
    ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
  exact h0 (leadingCoeff_eq_zero.mp hn)

theorem orth (hp : P.Monic) (f : R) (ha : a ≤ P.natDegree) :
    ∑ t ∈ V a, ψ P (f*t) = if f % P ∈ V (P.natDegree-a) then (3:ℂ)^a else 0 := by
  split_ifs with h
  · rw [sum_congr rfl (fun _ ht => orth_trivial hp h ha ht),sum_const,vCard,nsmul_eq_mul,mul_one]
    push_cast
    rfl
  obtain ⟨g,hg,hne⟩ := orth_witness hp h
  exact vvanish (fun x y => by rw [mul_add,ψ_add]) hg hne

theorem v0 {f : R} : f ∈ V 0 ↔ f = 0 := by rw [vIff]; simp

theorem orth_full (hp : P.Monic) (f : R) :
    ∑ t ∈ V P.natDegree, ψ P (f*t) = if P ∣ f then (3:ℂ)^P.natDegree else 0 := by
  simp only [orth hp f le_rfl,Nat.sub_self,v0,EuclideanDomain.mod_eq_zero]

theorem orth_s (hp : P.Monic) (f : R) :
    (if P ∣ f then (1:ℂ) else 0) =
      (3:ℂ)^(-(P.natDegree:ℤ)) * ∑ t ∈ V P.natDegree, ψ P (f*t) := by
  rw [orth_full hp,zpow_neg,zpow_natCast]
  split <;> simp


theorem orth_inf (hp : P.Monic) (h : k+a ≤ P.natDegree)
    (hf : f ∈ V (P.natDegree-k)) :
    ∑ t ∈ V a, ψ P (f*(X^k*t)) =
      if f ∈ V (P.natDegree-k-a) then (3:ℂ)^a else 0 := by
  have hv : f*X^k ∈ V P.natDegree := by
    by_cases h0 : f = 0
    · rw [h0,zero_mul]; exact vZero _
    refine vIff.mpr (.inr ?_)
    rw [natDegree_mul h0 (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    have := vLt hf h0
    omega
  have hiff : f*X^k ∈ V (P.natDegree-a) ↔ f ∈ V (P.natDegree-k-a) := by
    by_cases h0 : f = 0
    · simp [h0,vZero]
    have hn : f*X^k ≠ 0 := mul_ne_zero h0 (pow_ne_zero _ X_ne_zero)
    rw [vIff,vIff,natDegree_mul h0 (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    simp only [hn,h0,false_or]
    omega
  simp_rw [← mul_assoc]
  simp only [orth hp (f*X^k) (by omega : a ≤ P.natDegree),mod_v hp hv,hiff]

theorem v_split (hp : P.Monic) (h : P.natDegree ≤ a) (F : R → ℂ) :
    ∑ t ∈ V a, F t =
      ∑ r ∈ V P.natDegree, ∑ s ∈ V (a-P.natDegree), F (r+P*s) := by
  symm
  rw [← sum_product']
  apply sum_bij' (fun e _ => e.1+P*e.2) (fun t _ => (t % P,t/P))
  · intro e he
    obtain ⟨he1,he2⟩ := mem_product.mp he
    exact vAdd (vMono he1 h) (vMul le_rfl he2 (by omega))
  · intro t ht
    refine mem_product.mpr ⟨vMod hp _,?_⟩
    by_cases h0 : t/P = 0
    · rw [h0]; exact vZero _
    have hd : P*(t/P) ∈ V a := by
      rw [show P*(t/P) = t - t % P by linear_combination EuclideanDomain.mod_add_div t P]
      exact vSub ht (vMono (vMod hp t) h)
    have hh := vLt hd (mul_ne_zero hp.ne_zero h0)
    rw [natDegree_mul hp.ne_zero h0] at hh
    exact vIff.mpr (.inr (by dsimp; omega))
  · rintro ⟨r,s⟩ he
    have hr := (mem_product.mp he).1
    have h1 : (r+P*s) % P = r := by
      rw [Polynomial.add_mod,mod_v hp hr,EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _),add_zero]
    have h2 := EuclideanDomain.mod_add_div (r+P*s) P
    rw [h1,add_right_inj] at h2
    exact Prod.ext h1 (mul_left_cancel₀ hp.ne_zero h2)
  · exact fun _ _ => EuclideanDomain.mod_add_div _ _
  · exact fun _ _ => rfl

theorem mon_shift (a : ℕ) (F : R → ℂ) :
    ∑ t ∈ M a, F t = ∑ r ∈ V a, F (X^a+r) := by
  refine Finset.sum_bij' (s := M a) (t := V a) (fun t _ => t-X^a) (fun r _ => X^a+r) ?_ ?_ ?_ ?_ ?_
  · intro r hr; exact FlatThree.mSub hr (memX a)
  · intro r hr; exact FlatThree.mAdd (memX a) hr
  · intro r _; exact add_sub_cancel _ _
  · intro r _; exact add_sub_cancel_left _ _
  · intro r _; rw [add_sub_cancel]

theorem card_res_short (hp : P.Monic) (h : a ≤ P.natDegree) (x : R) :
    ∑ t ∈ V a, (if red P t = red P x then (1:ℂ) else 0) =
      if x % P ∈ V a then 1 else 0 := by
  have hf (t : R) (ht : t ∈ V a) : (red P t = red P x) ↔ t = x % P := by
    rw [req_mod,mod_v hp (vMono ht h)]
  simpa only [sum_ite_eq',ite_true] using
    (sum_congr (s₁ := V a) (s₂ := V a) rfl (fun t ht =>
      (if_congr (hf t ht) rfl rfl :
        (if red P t = red P x then (1:ℂ) else 0) =
          (if t = x % P then (1:ℂ) else 0))))

theorem card_res_long (hp : P.Monic) (h : P.natDegree ≤ a) (x : R) :
    ∑ t ∈ V a, (if red P t = red P x then (1:ℂ) else 0) = 3^(a-P.natDegree) := by
  rw [v_split hp h]
  simp only [map_add,map_mul,rSelf,zero_mul,add_zero,sum_const,nsmul_eq_mul,vCard,Nat.cast_pow,
    Nat.cast_ofNat,← mul_sum,card_res_short hp le_rfl,ite_eq_left (vMod hp x),mul_one]

theorem poisson (hp : P.Monic) (a : ℕ) (x : R) :
    ∑ t ∈ M a, (if red P t = red P x then (1:ℂ) else 0) =
      (3:ℂ)^((a:ℤ)-P.natDegree) * ∑ t ∈ V (P.natDegree-a), ψ P ((x-X^a)*t) := by
  rw [mon_shift]
  simp_rw [map_add,add_comm (red P (X^a)),← eq_sub_iff_add_eq,← map_sub]
  rcases le_total a P.natDegree with h|h
  · rw [card_res_short hp h,orth hp _ (Nat.sub_le _ _),Nat.sub_sub_self h]
    split
    · rw [← zpow_natCast,← zpow_add₀ (by norm_num : (3:ℂ) ≠ 0),
        show (a:ℤ)-P.natDegree+((P.natDegree-a:ℕ):ℤ)=0 by omega,zpow_zero]
    · exact (mul_zero _).symm
  · rw [card_res_long hp h,Nat.sub_eq_zero_of_le h,show V 0 = {0} by ext; simp [v0]]
    simp only [sum_singleton,mul_zero,ψ_zero,mul_one]
    rw [← zpow_natCast, Nat.cast_sub h]

theorem fibers (hp : P.Monic) (h : P.natDegree ≤ a) (F : R → ℂ)
    (hf : ∀ x y, red P x = red P y → F x = F y) :
    ∑ t ∈ M a, F t = 3^(a-P.natDegree) * ∑ x ∈ V P.natDegree, F x := by
  calc
    _ = ∑ t ∈ M a, ∑ x ∈ V P.natDegree, if red P t = red P x then F x else 0 := by
      apply sum_congr rfl
      intro t ht
      symm
      rw [sum_eq_single_of_mem (t % P) (vMod hp t),ite_eq_left (rmod _ _).symm,hf _ _ (rmod _ _)]
      intro x hx hne
      apply ite_eq_right
      intro he
      exact hne (r_inj hp hx (vMod hp t) (he.symm.trans (rmod _ _).symm))
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [mon_shift]
      simp_rw [map_add,add_comm (red P (X^a)),← eq_sub_iff_add_eq,← map_sub]
      rw [← card_res_long hp h (x-X^a),sum_mul]
      simp only [ite_mul,one_mul,zero_mul]

def U (P : R) := (V P.natDegree).filter (fun x => IsCoprime x P)

theorem uMem : f ∈ U P ↔ f ∈ V P.natDegree ∧ IsCoprime f P := mem_filter

theorem uκ (P : R) : ((U P).card:ℝ) ≤ q P.natDegree := cardV _ _

theorem u_mod (hp : P.Monic) (hx : IsCoprime f P) : f % P ∈ U P :=
  uMem.mpr ⟨vMod hp _,EEFT.isCoprime_mod_iff.mpr hx⟩

theorem mul_perm (hp : P.Monic) (hc : IsCoprime g P) (F : R → ℂ)
    (hf : ∀ x y, red P x = red P y → F x = F y) :
    ∑ r ∈ U P, F (r*g) = ∑ r ∈ U P, F r := by
  refine sum_bij' (fun r _ => r*g % P) (fun r _ => r*iv P g % P) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => u_mod hp ((uMem.mp h).2.mul_left hc)
  · exact fun _ h => u_mod hp ((uMem.mp h).2.mul_left (iv_cop hc))
  · intro r hr
    apply r_inj hp (vMod hp _) (uMem.mp hr).1
    rw [rmod,map_mul,rmod,map_mul,mul_assoc,ir hc,mul_one]
  · intro r hr
    apply r_inj hp (vMod hp _) (uMem.mp hr).1
    rw [rmod,map_mul,rmod,map_mul,mul_assoc,ri hc,mul_one]
  · exact fun _ _ => hf _ _ (rmod _ _).symm

theorem inv_perm (hp : P.Monic) (F : R → ℂ)
    (hf : ∀ x y, red P x = red P y → F x = F y) :
    ∑ r ∈ U P, F (iv P r) = ∑ r ∈ U P, F r := by
  have ht (x : R) (hx : x ∈ U P) : iv P x % P ∈ U P := u_mod hp (iv_cop (uMem.mp hx).2)
  have hi (x : R) (hx : x ∈ U P) : iv P (iv P x % P) % P = x := by
    apply r_inj hp (vMod hp _) (uMem.mp hx).1
    rw [rmod]
    symm
    apply riv (uMem.mp (ht _ hx)).2
    rw [rmod,ir (uMem.mp hx).2]
  exact sum_bij' (fun r _ => iv P r % P) (fun r _ => iv P r % P) ht ht hi hi
    (fun _ _ => hf _ _ (rmod _ _).symm)

theorem rep_surj (P : R) (t : Res P) : ∃ x, red P x = t := Ideal.Quotient.mk_surjective _
def rep (P : R) (t : Res P) := (rep_surj P t).choose
theorem rep_eq (P : R) (t : Res P) : red P (rep P t) = t := (rep_surj _ _).choose_spec

def ch (P : R) : AddChar (Res P) ℂ where
  toFun t := ψ P (rep P t)
  map_zero_eq_one' := (ψ_r (show red P (rep P 0) = red P 0 by rw [rep_eq,map_zero])).trans (ψ_zero _)
  map_add_eq_mul' t u := (ψ_r (show red P (rep P (t+u)) = red P (rep P t + rep P u)
    by rw [rep_eq,map_add,rep_eq,rep_eq])).trans (ψ_add _ _ _)

theorem ch_red (P x : R) : ch P (red P x) = ψ P x := ψ_r (rep_eq _ _)

theorem ch_nt (hp : P.Monic) (hi : Irreducible P) : ch P ≠ 1 := by
  have h : ¬ P ∣ 1 := fun h => hi.not_isUnit (isUnit_of_dvd_one h)
  have hf : 1 % P ∉ V (P.natDegree-P.natDegree) := by
    simpa only [tsub_self,v0,EuclideanDomain.mod_eq_zero] using h
  obtain ⟨t,_,hne⟩ := orth_witness hp hf
  intro e
  exact hne (by rw [← ch_red,e]; rfl)

theorem res_card (hp : P.Monic) : Nonempty (↥(V P.natDegree) ≃ Res P) := by
  apply Nonempty.intro
  exact Equiv.ofBijective (fun x : ↥(V P.natDegree) => red P x)
    ⟨fun x y h => Subtype.ext (r_inj hp x.property y.property h),
      fun x => let ⟨y,hy,h⟩ := r_exists _ hp x; ⟨⟨y,hy⟩,h⟩⟩

theorem prime_ucop (hi : Irreducible P) :
    IsCoprime f P ↔ red P f ≠ 0 := by
  rw [ne_eq,rz,← hi.coprime_iff_not_dvd,isCoprime_comm]

theorem u_erase (hp : P.Monic) (hi : Irreducible P) :
    U P = (V P.natDegree).erase 0 := by
  ext x
  rw [uMem,mem_erase,prime_ucop hi,ne_eq,rz]
  exact ⟨fun h => ⟨fun hh => h.2 (hh ▸ dvd_zero _),h.1⟩,
    fun h => ⟨h.2,fun hd => h.1 (vsmall h.2 le_rfl hp hd)⟩⟩

def K (P c t : R) := ∑ x ∈ U P, ψ P (c*iv P x + t*x)

theorem K_triv (P c t : R) : ‖K P c t‖ ≤ q P.natDegree := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [ψ_norm,sum_const,nsmul_eq_mul,mul_one] using
    (show ((U P).card:ℝ) ≤ q P.natDegree from uκ P)

theorem K_zero (hp : P.Monic) (hi : Irreducible P) (hc : IsCoprime f P) (ht : P ∣ g) :
    K P f g = -1 := by
  have hm : K P f g = ∑ x ∈ U P, ψ P (f*iv P x) := by
    unfold K
    exact sum_congr rfl (fun x _ => by rw [ψ_add,ψ_dvd (dvd_mul_of_dvd_left ht x),mul_one])
  rw [hm,inv_perm hp (fun x => ψ P (f*x)) (by
    intro x y e;exact ψ_r (by rw [map_mul,map_mul,e])),u_erase hp hi]
  have he := sum_erase_add (V P.natDegree) (fun x => ψ P (f*x)) (vZero _)
  rw [mul_zero,ψ_zero,orth_full hp,ite_eq_right ((hi.coprime_iff_not_dvd).mp hc.symm)] at he
  exact eq_neg_of_add_eq_zero_left he

theorem K_prime_nz (hp : P.Monic) (hi : Irreducible P) (hc : IsCoprime f P)
    (hg : IsCoprime g P) :
    ‖K P f g‖ ≤ 512 * Real.sqrt (q P.natDegree) := by
  let := PrincipalIdealRing.isMaximal_of_irreducible hi
  let := Ideal.Quotient.field (Ideal.span {P})
  obtain ⟨e⟩ := res_card hp
  let : Fintype (Res P) := Fintype.ofEquiv _ e
  have hcard : (Fintype.card (Res P):ℝ) = q P.natDegree := by
    rw [← Fintype.card_congr e,Fintype.card_coe,qv]
  have hf := (prime_ucop hi).mp hc
  have hg' := (prime_ucop hi).mp hg
  let : CharP (Res P) 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) (Res P)).injective 3
  have hl := Inverse.kloosterman (Res P) (ch P)
    (red P f * red P g) (ch_nt hp hi) (mul_ne_zero hf hg')
  rw [hcard] at hl
  suffices he : K P f g = ∑ u : (Res P)ˣ, ch P ((u:Res P) + red P f * red P g * (↑u⁻¹:Res P))
    by rw [he]; exact hl
  let w (x : R) (hx : x ∈ U P) : (Res P)ˣ :=
    Units.mk0 (red P g * red P x) (mul_ne_zero hg' ((prime_ucop hi).mp (uMem.mp hx).2))
  unfold K
  refine sum_bij w (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro x hx y hy hw
    have he := congrArg Units.val hw
    exact r_inj hp (uMem.mp hx).1 (uMem.mp hy).1 (mul_left_cancel₀ hg' he)
  · intro u _
    obtain ⟨x,hx,hx'⟩ := r_exists _ hp ((red P g)⁻¹ * (u:Res P))
    have hx0 : x ∈ U P := uMem.mpr ⟨hx,(prime_ucop hi).mpr (by
      rw [hx']; exact mul_ne_zero (inv_ne_zero hg') u.ne_zero)⟩
    refine ⟨x,hx0,Units.ext ?_⟩
    change red P g * red P x = ↑u
    rw [hx',mul_inv_cancel_left₀ hg']
  intro x hx
  rw [← ch_red,map_add,map_mul,map_mul,add_comm]
  congr 2
  have hw : (w x hx : Res P) = red P g * red P x := rfl
  have hx' := (uMem.mp hx).2
  apply mul_right_cancel₀ (w x hx).ne_zero
  rw [mul_assoc (red P f * _),Units.inv_mul, mul_one,hw]
  rw [mul_mul_mul_comm,ri hx',mul_one]

theorem K_prime (hp : P.Monic) (hi : Irreducible P) (hc : IsCoprime f P) (g : R) :
    ‖K P f g‖ ≤ 512 * Real.sqrt (q P.natDegree) := by
  by_cases hd : P ∣ g
  · rw [K_zero hp hi hc hd,norm_neg,norm_one]
    have : 1 ≤ Real.sqrt (q P.natDegree) := by
      simpa using Real.sqrt_le_sqrt (qlarge (show 0 ≤ (P.natDegree:ℤ) by omega))
    linarith
  exact K_prime_nz hp hi hc ((hi.coprime_iff_not_dvd.mpr hd).symm)

theorem K_congr {c b t d : R} (h₁ : red P c = red P b) (h₂ : red P t = red P d) :
    K P c t = K P b d := by
  unfold K
  apply sum_congr rfl
  intro x _
  exact ψ_r (by simp only [map_add,map_mul,h₁,h₂])

def crt (P Q a b : R) := (a*iv P Q*Q + b*iv Q P*P) % (P*Q)

theorem crt₁ (hc : IsCoprime P Q) (a b : R) : red P (crt P Q a b) = red P a := by
  unfold crt
  rw [rdown (dvd_mul_right _ _) (rmod _ _)]
  simp only [map_add,map_mul,rSelf,mul_zero,add_zero,mul_assoc,ri hc.symm,mul_one]

theorem crt₂ (hc : IsCoprime P Q) (a b : R) : red Q (crt P Q a b) = red Q b := by
  unfold crt
  rw [rdown (dvd_mul_left _ _) (rmod (P*Q) _)]
  simp only [map_add,map_mul,rSelf,mul_zero,zero_add,mul_assoc,ri hc,mul_one]

theorem crt_bij (hp : P.Monic) (hq : Q.Monic) (hc : IsCoprime P Q) (x : R)
    (hx : x ∈ V (P*Q).natDegree) :
    crt P Q (x % P) (x % Q) = x :=
  r_inj (hp.mul hq) (vMod (hp.mul hq) _) hx ((rcrt hc).mpr
    ⟨(crt₁ hc _ _).trans (rmod _ _),(crt₂ hc _ _).trans (rmod _ _)⟩)

theorem K_crt_factor (h : P ∣ Q) (hx : IsCoprime f Q) (c d t : R) :
    ψ P ((c * iv Q f + t * f) * d) =
      ψ P (c*d*iv P (f % P) + t*d*(f % P)) := by
  apply ψ_r
  have hi := hx.of_isCoprime_of_dvd_right h
  simp only [map_add,map_mul,iv_down hx h,rmod,iv_rcongr hi (rmod P f).symm]
  ring

theorem K_crt (hp : P.Monic) (hq : Q.Monic) (hc : IsCoprime P Q) (c t : R) :
    K (P*Q) c t = K P (c*iv P Q) (t*iv P Q) * K Q (c*iv Q P) (t*iv Q P) := by
  unfold K
  rw [sum_mul_sum,← sum_product']
  refine sum_bij' (s := U (P*Q)) (t := U P ×ˢ U Q) (fun x _ => (x % P,x % Q))
    (fun z _ => crt P Q z.1 z.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h := (uMem.mp hx).2
    exact mem_product.mpr ⟨u_mod hp h.of_mul_right_left,u_mod hq h.of_mul_right_right⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact uMem.mpr ⟨vMod (hp.mul hq) _,((cop_congr (crt₁ hc _ _)).mpr (uMem.mp hx).2).mul_right
      ((cop_congr (crt₂ hc _ _)).mpr (uMem.mp hy).2)⟩
  · exact fun _ hx => crt_bij hp hq hc _ (uMem.mp hx).1
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    apply Prod.ext
    · exact (req_mod.mp (crt₁ hc x y)).trans (mod_v hp (uMem.mp hx).1)
    · exact (req_mod.mp (crt₂ hc x y)).trans (mod_v hq (uMem.mp hy).1)
  · intro x hx
    rw [ψ_crt hp hq hc,K_crt_factor (dvd_mul_right _ _) (uMem.mp hx).2,
      K_crt_factor (dvd_mul_left _ _) (uMem.mp hx).2]

def rt (x : ℤ) := Real.sqrt (q x)
theorem rtp (x : ℤ) : 0 < rt x := Real.sqrt_pos.mpr (qp _)
theorem rtn (x : ℤ) : 0 ≤ rt x := (rtp x).le
theorem rtsq (x : ℤ) : rt x ^ 2 = q x := Real.sq_sqrt (qn _)
theorem rtm (x y : ℤ) : rt x * rt y = rt (x+y) := by
  unfold rt; rw [← Real.sqrt_mul (qn _),qm]
theorem rt2 (x : ℤ) : rt (2*x) = q x := by rw [two_mul,← rtm,← pow_two,rtsq]
theorem rtle (h : x ≤ y) : rt x ≤ rt y := Real.sqrt_le_sqrt (qle h)
theorem rtq (h : x ≤ 2*y) : rt x ≤ q y := (rtle h).trans (rt2 _).le
@[simp] theorem rtz : rt 0 = 1 := by simp [rt]

open FqtBezoutUnitsAndProgressionAvgAux (exists_monic_irreducible_dvd irreducible_natDegree_pos)

theorem K_sf {P f : R} (hp : P.Monic) (hs : Squarefree P) (hc : IsCoprime f P) (g : R) :
    ‖K P f g‖ ≤ ((divs P).card:ℝ)^9 * rt P.natDegree := by
  by_cases hP : P = 1
  · subst P
    have hd : 1 ≤ (divs 1).card := card_pos.mpr ⟨1,(div_mem one_ne_zero).mpr ⟨monic_one,dvd_refl _⟩⟩
    refine (K_triv _ _ _).trans ?_
    rw [natDegree_one,Nat.cast_zero,qzero,rtz,mul_one]
    exact_mod_cast (one_le_pow₀ hd (n := 9))
  obtain ⟨p,hm,hi,T,rfl⟩ := exists_monic_irreducible_dvd hp (hp.natDegree_pos.mpr hP)
  have hT := hm.of_mul_monic_left hp
  obtain ⟨hco,_,ht⟩ := squarefree_mul_iff.mp hs
  have hd := hco.isCoprime
  obtain ⟨he,he'⟩ := divs_peel hm hi hT hs
  have hl := K_prime hm hi (hc.of_mul_right_left.mul_left (iv_cop hd.symm)) (g*iv p T)
  have hr := K_sf hT ht (hc.of_mul_right_right.mul_left (iv_cop hd)) (g*iv T p)
  rw [K_crt hm hT hd,norm_mul,he,card_union_of_disjoint he',
    card_image_of_injective _ (fun _ _ => mul_left_cancel₀ hm.ne_zero),
    hm.natDegree_mul hT,Nat.cast_add,Nat.cast_add,← rtm]
  refine (mul_le_mul hl hr (norm_nonneg _) (by positivity)).trans ?_
  change 512 * rt _ * (_ * rt _) ≤ _
  exact le_of_eq (by ring)
termination_by P.natDegree
decreasing_by
  subst P; rw [hm.natDegree_mul hT]; have := irreducible_natDegree_pos hi; omega

/- The least degree we need to remove to leave a squarefree coprime factor. -/

def Remainder (P f : R) (b : ℕ) : Prop :=
  ∃ J T : R, J.Monic ∧ T.Monic ∧ P = T*J ∧ Squarefree T ∧
    IsCoprime T J ∧ IsCoprime f T ∧ J.natDegree = b

theorem remainder_ex (hp : P.Monic) (f : R) : ∃ b, Remainder P f b :=
  ⟨_,P,1,hp,monic_one,(one_mul _).symm,squarefree_one,isCoprime_one_left,isCoprime_one_right,rfl⟩

def bad (P f : R) : ℕ := if hp : P.Monic then Nat.find (remainder_ex hp f) else 0

theorem bad_spec (hp : P.Monic) (f : R) : Remainder P f (bad P f) := by
  unfold bad
  rw [dite_eq_left hp]
  exact Nat.find_spec _

theorem bad_le (hp : P.Monic) {i : ℕ} (hb : Remainder P f i) : bad P f ≤ i := by
  unfold bad
  rw [dite_eq_left hp]
  exact Nat.find_min' _ hb

def loss (P c : R) := rt (bad P c)

theorem loss_pos (P c : R) : 0 < loss P c := rtp _
theorem loss_one (c : R) : loss 1 c = 1 := by
  have h : bad 1 c ≤ 0 := bad_le monic_one ⟨1,1,monic_one,monic_one,(one_mul _).symm,
    squarefree_one,isCoprime_one_left,isCoprime_one_right,natDegree_one⟩
  rw [loss,Nat.eq_zero_of_le_zero h,Nat.cast_zero,rtz]

theorem loss_weak (hp : P.Monic) (he : ∀ T J : R, P = T*J → Squarefree T → IsCoprime T J → IsCoprime f T → IsCoprime g T) :
    loss P g ≤ loss P f := by
  apply rtle
  apply Int.ofNat_le.mpr
  obtain ⟨J,T,hJ,hT,hp',hs,hc,hf,hb⟩ := bad_spec hp f
  exact bad_le hp ⟨_,_,hJ,hT,hp',hs,hc,he _ _ hp' hs hc hf,hb⟩

theorem K_general (h : Budget n s) (hp : P.Monic) (hd : P.natDegree ≤ 100*n)
    (f g : R) : ‖K P f g‖ ≤ q s * rt P.natDegree * loss P f := by
  obtain ⟨J,T,hJ,hT,rfl,hs,hc,hf,hb⟩ := bad_spec hp f
  have hδ : ((divs T).card:ℝ)^9 ≤ q s := by
    rw [qnat]
    exact_mod_cast h.div9 _ hT.ne_zero ((natDegree_le_of_dvd (dvd_mul_right _ _) hp.ne_zero).trans hd)
  have hl := (K_sf hT hs (hf.mul_left (iv_cop hc.symm)) (g*iv T J)).trans
    (mul_le_mul_of_nonneg_right hδ (rtn _))
  rw [K_crt hT hJ hc,norm_mul,loss,← hb,hT.natDegree_mul hJ,Nat.cast_add,← rtm]
  refine (mul_le_mul hl (K_triv _ _ _) (norm_nonneg _) (mul_nonneg (qn _) (rtn _))).trans ?_
  rw [← rtsq J.natDegree]
  exact le_of_eq (by ring)

theorem sf_part (hp : P.Monic) (hs : Squarefree P) (hq : Q.Monic) :
    ∃ A B : R, A.Monic ∧ B.Monic ∧ P = A*B ∧ A ∣ Q ∧ IsCoprime B Q := by
  obtain ⟨A,B,hA,hB,⟨j,hj⟩,hc,rfl⟩ := supported_part hq hp
  exact ⟨A,B,hA,hB,rfl,(squarefree_mul_iff.mp hs).2.1.isRadical j Q hj,hc.symm⟩

theorem loss_mul (hp : P.Monic) (hq : Q.Monic) (f : R) :
    loss (P*Q) f ≤ loss P f * q Q.natDegree := by
  obtain ⟨J,T,hJ,hT,hp',hs,hc,hf,hb⟩ := bad_spec hp f
  obtain ⟨A,B,hA,hB,rfl,ha,hbq⟩ := sf_part hT hs hq
  obtain ⟨hco,_,hb'⟩ := squarefree_mul_iff.mp hs
  have hle : bad (P*Q) f ≤ (A*(J*Q)).natDegree := by
    refine bad_le (hp.mul hq) ⟨_,_,hA.mul (hJ.mul hq),hB,by rw [hp'];ring,hb',
      hco.isCoprime.symm.mul_right (hc.of_mul_left_right.mul_right hbq),hf.of_mul_right_right,rfl⟩
  unfold loss
  rw [← rt2,rtm]
  apply rtle
  rw [hA.natDegree_mul (hJ.mul hq),hJ.natDegree_mul hq] at hle
  have := natDegree_le_of_dvd ha hq.ne_zero
  omega

theorem loss_sep (hp : P.Monic) (hq : Q.Monic) (hc : IsCoprime P Q) (f : R) :
    loss (P*Q) f ≤ loss P f * rt Q.natDegree := by
  obtain ⟨J,T,hJ,hT,hp',hs,ht,hf,hb⟩ := bad_spec hp f
  rw [hp'] at hc
  have hle : bad (P*Q) f ≤ (J*Q).natDegree :=
    bad_le (hp.mul hq) ⟨_,_,hJ.mul hq,hT,by rw [hp',mul_assoc],hs,
       ht.mul_right hc.of_mul_left_left,hf,rfl⟩
  unfold loss
  rw [rtm,← Nat.cast_add,← hb,← hJ.natDegree_mul hq]
  exact rtle (Int.ofNat_le.mpr hle)

theorem loss_sf (hp : P.Monic) (hq : Q.Monic) (hs : Squarefree Q) (hc : IsCoprime P Q)
    (hf : IsCoprime f Q) : loss (P*Q) f ≤ loss P f := by
  obtain ⟨J,T,hJ,hT,hp',hst,ht,hft,hb⟩ := bad_spec hp f
  rw [hp'] at hc
  exact rtle (Int.ofNat_le.mpr (bad_le (hp.mul hq) ⟨_,_,hJ,hT.mul hq,by rw [hp'];ring,
    squarefree_mul_iff.mpr ⟨hc.of_mul_left_left.isRelPrime,hst,hs⟩,
    ht.mul_left hc.of_mul_left_right.symm,hft.mul_right hf,hb⟩))


theorem cover {w : ι → ℝ} {p : ι → υ → Prop} {b : υ → ℝ}
    (hn : ∀ i ∈ T, 0 ≤ w i)
    (he : ∀ i ∈ T, ∃ j ∈ U₁, p i j)
    (hb : ∀ j ∈ U₁, ∀ T' : Finset ι, T' ⊆ T → (∀ i ∈ T', p i j) → ∑ i ∈ T', w i ≤ b j) :
    ∑ i ∈ T, w i ≤ ∑ j ∈ U₁, b j := by
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ U₁, if p i j then w i else 0 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨j,hj,hp⟩ := he i hi
      refine le_trans (b := if p i j then w i else 0) (by rw [ite_eq_left hp]) ?_
      refine single_le_sum (f := fun j => if p i j then w i else 0) ?_ hj
      exact fun _ _ => by split <;> simp [hn i hi]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter]
      exact hb _ hj _ (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)

theorem cover_const {w : ι → ℝ} {p : ι → υ → Prop} {B C : ℝ}
    (hn : ∀ i ∈ T, 0 ≤ w i) (he : ∀ i ∈ T, ∃ j ∈ U₁, p i j)
    (hU : (U₁.card:ℝ) ≤ C) (hB : 0 ≤ B)
    (hb : ∀ j ∈ U₁, ∀ T' : Finset ι, T' ⊆ T → (∀ i ∈ T', p i j) → ∑ i ∈ T', w i ≤ B) :
    ∑ i ∈ T, w i ≤ C * B := by
  refine (cover (b := fun _ => B) hn he hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hU hB

theorem cover_q {w : ι → ℝ} {p : ι → υ → Prop}
    (hn : ∀ i ∈ T, 0 ≤ w i) (he : ∀ i ∈ T, ∃ j ∈ U₁, p i j)
    (hU : (U₁.card:ℝ) ≤ q x)
    (hb : ∀ j ∈ U₁, ∀ T' : Finset ι, T' ⊆ T → (∀ i ∈ T', p i j) → ∑ i ∈ T', w i ≤ q y) :
    ∑ i ∈ T, w i ≤ q (x+y) := by
  rw [← qm]
  exact cover_const hn he hU (qn _) hb

theorem empty_or {S : Finset ι} {w : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : S.Nonempty → ∑ i ∈ S, w i ≤ B) : ∑ i ∈ S, w i ≤ B := by
  rcases eq_empty_or_nonempty S with he|he
  · rwa [he,sum_empty]
  exact h he

theorem loss_decomp {c : R} (hp : P.Monic) (hc : c ≠ 0) (hF : F ∈ M m) :
    ∃ U₀ ∈ smoothSet (normalize (P*c)) m, ∃ i ∈ range (m+1), ∃ r ∈ M i, ∃ d ∈ divs r,
      U₀*(r^2*d) ∣ F ∧ loss (P*F) c ≤ loss P c * q (U₀.natDegree+i+d.natDegree) := by
  obtain ⟨hm,hdeg⟩ := mMem.mp hF
  have h0 := mul_ne_zero hp.ne_zero hc
  obtain ⟨u,V₀,hu,hV,hs,hcop,rfl⟩ := supported_part (monic_normalize h0) hm
  have hvu : IsCoprime V₀ u := by
    obtain ⟨k,hk⟩ := hs
    exact hcop.symm.pow_right.of_isCoprime_of_dvd_right hk
  have hvp : IsCoprime (P*c) V₀ :=
    hcop.of_isCoprime_of_dvd_left (dvd_normalize_iff.mpr (dvd_refl _))
  obtain ⟨r,v,hr,hv,rfl⟩ := square_part hV.ne_zero
  have hv' := (hr.pow 2).of_mul_monic_left hV
  obtain ⟨d,Z,hd,hZ,rfl,hdr,hzr⟩ := sf_part hv' hv hr
  have hprod := (hr.pow 2).mul hd
  have he : r^2*(d*Z) = r^2*d*Z := (mul_assoc _ _ _).symm
  rw [he] at hvu hvp
  have hz := (squarefree_mul_iff.mp hv)
  have hcZ : IsCoprime ((P*u)*(r^2*d)) Z :=
    (hvp.of_mul_left_left.of_mul_right_right.mul_left hvu.of_mul_left_right.symm).mul_left
      (hzr.symm.pow_left.mul_left hz.1.isCoprime)
  have hpu : IsCoprime (P*u) (r^2*d) :=
    hvp.of_mul_left_left.of_mul_right_left.mul_left hvu.of_mul_left_left.symm
  rw [hu.natDegree_mul hV,(hr.pow 2).natDegree_mul hv',natDegree_pow] at hdeg
  refine ⟨u,smooth_mem.mpr ⟨hu,by omega,hs⟩,r.natDegree,mem_range.mpr (by omega),
    r,mMem.mpr ⟨hr,rfl⟩,d,(div_mem hr.ne_zero).mpr ⟨hd,hdr⟩,?_,?_⟩
  · exact ⟨Z,by ring⟩
  rw [he,← mul_assoc,← mul_assoc]
  refine (loss_sf ((hp.mul hu).mul hprod) hZ hz.2.2 hcZ
    hvp.of_mul_left_right.of_mul_right_right).trans ?_
  refine (loss_sep (hp.mul hu) hprod hpu c).trans ?_
  refine (mul_le_mul_of_nonneg_right (loss_mul hp hu c) (rtn _)).trans ?_
  rw [mul_assoc,← rt2 (u.natDegree:ℤ),rtm,← rt2 (u.natDegree+r.natDegree+d.natDegree),
    (hr.pow 2).natDegree_mul hd,natDegree_pow]
  exact mul_le_mul_of_nonneg_left (rtle (by omega)) (loss_pos _ _).le

theorem mult_card {S : Finset R} (hp : P.Monic) (h : ∀ x ∈ S, x ∈ M m ∧ P ∣ x) :
    (S.card:ℝ) ≤ q ((m:ℤ)-P.natDegree) := by
  rcases eq_empty_or_nonempty S with e|⟨x,hx⟩
  · rw [e,card_empty,Nat.cast_zero]
    exact qn _
  have hd := mMem.mp (h _ hx).1
  have hv := natDegree_le_of_dvd (h _ hx).2 hd.1.ne_zero
  have hh : S ⊆ (M m).filter (fun a => P ∣ a) := fun _ ha => mem_filter.mpr (h _ ha)
  refine le_trans (b := (((M m).filter (fun a => P ∣ a)).card:ℝ))
    (by exact_mod_cast card_le_card hh) ?_
  have he : P.natDegree ≤ m := hv.trans hd.2.le
  rw [full_count hp he,← Nat.cast_sub he,qnat]
  exact_mod_cast (le_refl (3^(m-P.natDegree):ℕ))

theorem loss_sum (hs : Budget n s) {c : R} (hp : P.Monic) (hc : c ≠ 0)
    (hd : P.natDegree+c.natDegree ≤ 100*n) (hm : m ≤ 100*n) :
    ∑ F ∈ M m, loss (P*F) c ≤ q (m+3*(s:ℤ)) * loss P c := by
  have hn : (normalize (P*c)).Monic := monic_normalize (mul_ne_zero hp.ne_zero hc)
  have he : (normalize (P*c)).natDegree ≤ 100*n := by
    rw [natDegree_normalize,natDegree_mul hp.ne_zero hc]
    exact hd
  have hl := (loss_pos P c).le
  have ht (T : Finset R) (x : R) (_h : x ∈ T) : 0 ≤ loss (P*x) c := (loss_pos _ _).le
  rw [show (m:ℤ)+3*s = s+(s+(s+(m:ℤ))) by omega,← qm,mul_assoc]
  refine cover_const (ht _) (fun x h => loss_decomp hp hc h) (hs.sm hn he hm)
    (mul_nonneg (qn _) hl) ?_
  intro u hu S hS hU
  rw [← qm (s:ℤ),mul_assoc]
  refine cover_const (ht _) hU (hs.rg (Nat.succ_le_succ hm)) (mul_nonneg (qn _) hl) ?_
  intro i hi S' hS' hI
  have hi' := (mem_range.mp hi)
  rw [show (s:ℤ)+m = i+(s+(m:ℤ)-i) by omega,← qm,mul_assoc]
  refine cover_const (ht _) hI (qM i).le (mul_nonneg (qn _) hl) ?_
  intro r hr S'' hS'' hR
  obtain ⟨hrm,hrd⟩ := mMem.mp hr
  rw [show (s:ℤ)+m-i = s+((m:ℤ)-i) by omega,← qm,mul_assoc]
  refine cover_const (ht _) hR (hs.dv hrm.ne_zero (by omega)) (mul_nonneg (qn _) hl) ?_
  intro d hd S''' hS''' hD
  have hd' := (div_mem hrm.ne_zero).mp hd
  have hμ := (smooth_mem.mp hu).1
  have hN := mult_card (hμ.mul ((hrm.pow 2).mul hd'.1))
    (fun x hx => ⟨hS (hS' (hS'' (hS''' hx))),(hD x hx).1⟩)
  refine (sum_le_sum (fun x hx => (hD x hx).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hN (mul_nonneg hl (qn _))).trans ?_
  rw [mul_comm (loss P c),← mul_assoc,qm,hμ.natDegree_mul ((hrm.pow 2).mul hd'.1),
    (hrm.pow 2).natDegree_mul hd'.1,natDegree_pow]
  exact mul_le_mul_of_nonneg_right (qle (by omega)) hl

theorem loss_single (hs : Budget n s) {c : R} (hc : c ≠ 0)
    (hd : c.natDegree ≤ 100*n) (hm : m ≤ 100*n) :
    ∑ F ∈ M m, loss F c ≤ q (m+3*(s:ℤ)) := by
  simpa only [one_mul,loss_one,mul_one] using
    (loss_sum hs monic_one hc (by simpa using hd) hm)

theorem complete (hp : P.Monic) (m : ℕ) (c : R) {B : ℝ}
    (hb : ∀ t : R, ‖K P c t‖ ≤ B) :
    ‖∑ x ∈ M m, (if IsCoprime x P then ψ P (c*iv P x) else 0)‖ ≤
      q (max ((m:ℤ)-P.natDegree) 0) * B := by
  let F (x : R) := if IsCoprime x P then ψ P (c*iv P x) else 0
  have hF (x y : R) (he : red P x = red P y) : F x = F y := by
    unfold F
    by_cases hc : IsCoprime x P
    · rw [ite_eq_left hc,ite_eq_left ((cop_congr he).mp hc)]
      exact ψ_r (by rw [map_mul,map_mul,iv_rcongr hc he])
    simp only [← cop_congr he,ite_eq_right hc]
  change ‖∑ x ∈ M m, F x‖ ≤ _
  have hres (r : R) (_hr : r ∈ V P.natDegree) :
      ∑ x ∈ M m, (if red P x = red P r then F x else 0) =
        ((3:ℂ)^((m:ℤ)-P.natDegree)*∑ t ∈ V (P.natDegree-m), ψ P ((r-X^m)*t)) *
          ψ P (c*iv P r) * (if IsCoprime r P then 1 else 0) := by
    rw [← poisson hp,mul_assoc,sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases e : red P x = red P r
    · rw [ite_eq_left e,ite_eq_left e,hF _ _ e,one_mul]
      simp only [F]; split <;> simp
    simp [e]
  have he : ∑ x ∈ M m, F x =
      ((3:ℂ)^((m:ℤ)-P.natDegree)) *
        ∑ t ∈ V (P.natDegree-m), ψ P (-(X^m*t)) * K P c t := by
    calc
      _ = ∑ r ∈ V P.natDegree, ∑ x ∈ M m, if red P x = red P r then F x else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        symm
        rw [sum_eq_single_of_mem (x % P) (vMod hp x),ite_eq_left (rmod _ _).symm]
        exact fun r hr hne => ite_eq_right (fun h =>
          hne (r_inj hp hr (vMod hp x) (h.symm.trans (rmod _ _).symm)))
      _ = _ := by
        simp only [K,U,sum_filter,mul_sum]
        rw [sum_comm (s := V (P.natDegree-m))]
        refine sum_congr rfl fun r hr => ?_
        rw [hres r hr]
        simp only [sum_mul,mul_sum]
        apply sum_congr rfl
        intro t _
        by_cases h : IsCoprime r P
        · simp only [ite_eq_left h,mul_one,sub_eq_add_neg,add_mul,neg_mul,ψ_add,mul_comm t r]
          ring
        · simp [h]
  rw [he,norm_mul,norm_zpow,Complex.norm_ofNat]
  change q ((m:ℤ)-P.natDegree) * _ ≤ _
  have hu : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have hi := norm_sum_le_of_le (V (P.natDegree-m))
    (fun t _ => show ‖ψ P (-(X^m*t)) * K P c t‖ ≤ B by rw [norm_mul,ψ_norm,one_mul]; exact hb t)
  refine (mul_le_mul_of_nonneg_left hi (qn _)).trans ?_
  rw [sum_const,nsmul_eq_mul,qv,← mul_assoc,qm]
  exact mul_le_mul_of_nonneg_right (qle (by omega)) hu

/- Elementary mean estimates used in the dispersion steps -/
theorem qsq {u : ℝ} (h : u^2 ≤ q x) (he : x ≤ 2*y) : u ≤ q y :=
  le_of_sq_le_sq (h.trans (by rw [qpow];exact qle (by omega))) (qn _)

theorem cs_q {w : ι → ℝ} (hc : (T.card:ℝ) ≤ q x)
    (hf : ∑ i ∈ T, w i ^ 2 ≤ q y) (hl : x+y ≤ 2*z) :
    ∑ i ∈ T, w i ≤ q z := by
  apply qsq _ hl
  exact sq_sum_le_card_mul_sum_sq.trans (qmul hc hf (by positivity))

theorem cs4 {w : ι → ℝ} (hc : (T.card:ℝ) ≤ q x)
    (hf : ∑ i ∈ T, w i ^ 4 ≤ q y) (hl : 3*x+y ≤ 4*z) :
    ∑ i ∈ T, w i ≤ q z := by
  apply cs_q hc (y := 2*z-x) _ (by omega)
  apply cs_q hc (w := fun i => w i^2) (y := y) _ (by omega)
  simpa only [← pow_mul] using hf

theorem weighted_cs {w y : ι → ℝ} (hw : ∀ i ∈ T, 0 ≤ w i) :
    (∑ i ∈ T, w i * y i)^2 ≤ (∑ i ∈ T, w i) * (∑ i ∈ T, w i * y i^2) := by
  have h := sum_mul_sq_le_sq_mul_sq T (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*y i)
  simp only [← mul_assoc,← pow_two,mul_pow] at h
  have he (i : ι) (hi : i ∈ T) : Real.sqrt (w i)^2 = w i := Real.sq_sqrt (hw i hi)
  convert h using 2
  · exact sum_congr rfl (fun i hi => by rw [he _ hi])
  · exact sum_congr rfl (fun i hi => (he _ hi).symm)
  · exact sum_congr rfl (fun i hi => by rw [he _ hi])

theorem norm_square (f : ι → ℂ) (T : Finset ι) :
    ((‖∑ i ∈ T, f i‖^2:ℝ):ℂ) =
      ∑ i ∈ T, ∑ j ∈ T, f i * conj (f j) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul_sum]

theorem norm_square_sum (T : Finset ι) (S : Finset υ) (f : ι → υ → ℂ) :
    ∑ i ∈ T, ‖∑ j ∈ S, f i j‖ ^ 2 ≤
      ∑ j ∈ S, ∑ k ∈ S, ‖∑ i ∈ T, f i j * conj (f i k)‖ := by
  have hn : 0 ≤ ∑ i ∈ T, ‖∑ j ∈ S, f i j‖ ^ 2 := by positivity
  rw [← Real.norm_of_nonneg hn,← Complex.norm_real, Complex.ofReal_sum]
  simp_rw [norm_square]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [sum_comm]
  exact norm_sum_le _ _

theorem sum_sub {S : Finset ι} {w : ι → ℝ} (h : S ⊆ T)
    (hp : ∀ i ∈ T, 0 ≤ w i) : ∑ i ∈ S, w i ≤ ∑ i ∈ T, w i :=
  sum_le_sum_of_subset_of_nonneg h (fun i hi _ => hp i hi)

theorem split_sum {p : ι → Prop} [DecidablePred p] {w : ι → ℝ} {x y : ℝ}
    (ha : ∑ i ∈ T, (if p i then w i else 0) ≤ x)
    (hb : ∑ i ∈ T, (if p i then 0 else w i) ≤ y) : ∑ i ∈ T, w i ≤ x+y := by
  refine (le_of_eq ?_).trans (add_le_add ha hb)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem slide (T : Finset ι) (S : Finset υ) (f : ι → υ → ℂ) :
    ∑ i ∈ T, ‖∑ j ∈ S, f i j‖ ≤ ∑ j ∈ S, ∑ i ∈ T, ‖f i j‖ := by
  rw [sum_comm (s := S)]
  exact sum_le_sum fun _ _ => norm_sum_le _ _

theorem mult_norm {a b : ℂ} (ha : ‖a‖ ≤ q x) (hb : ‖b‖ ≤ q y) :
    ‖a*b‖ ≤ q (x+y) := by rw [norm_mul]; exact qmul ha hb (norm_nonneg _)

theorem cast_sum_ineq {p : ι → Prop} [DecidablePred p] (T : Finset ι) :
    (↑(T.filter p).card:ℂ) = ∑ i ∈ T, if p i then (1:ℂ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_one]

theorem units_nonzero (_hp : P.Monic) (hi : Irreducible P) (ha : A ∈ M a)
    (hd : a < P.natDegree) : IsCoprime A P := by
  obtain ⟨hm,h⟩ := mMem.mp ha
  exact (hi.coprime_iff_not_dvd.mpr fun e => (not_le.mpr hd) ((natDegree_le_of_dvd e hm.ne_zero).trans h.le)).symm

theorem cop_iff {P Q x : R} : IsCoprime x (P*Q) ↔ IsCoprime x P ∧ IsCoprime x Q :=
  ⟨fun h => ⟨h.of_mul_right_left,h.of_mul_right_right⟩,fun h => h.1.mul_right h.2⟩

theorem copL_iff {P Q x : R} : IsCoprime (P*Q) x ↔ IsCoprime P x ∧ IsCoprime Q x :=
  ⟨fun h => ⟨h.of_mul_left_left,h.of_mul_left_right⟩,fun h => h.1.mul_left h.2⟩

theorem qlb2 (h : 1 ≤ x) : 2 ≤ q x := (by norm_num : (2:ℝ) ≤ 3).trans
  (qone ▸ qle h)

def Nz (H : ℕ) := (V H).erase 0
theorem nzMem {x' : R} : x' ∈ Nz n ↔ x' ≠ 0 ∧ x' ∈ V n := mem_erase
theorem nzCard (H : ℕ) : ((Nz H).card:ℝ) ≤ q H := by
  rw [← qv]; exact_mod_cast card_le_card (erase_subset _ _)

def slots (a H : ℕ) := M a ×ˢ Nz H
theorem slotsCard (a H : ℕ) : ((slots a H).card:ℝ) ≤ q ((a:ℤ)+H) :=
  card_prod (qM _).le (nzCard _)
theorem sl {z : R × R} : z ∈ slots a b ↔ z.1 ∈ M a ∧ z.2 ≠ 0 ∧ z.2 ∈ V b := by
  rw [slots,mem_product,nzMem]

def Δ (u v : R × R) := u.2*v.1-v.2*u.1

theorem Δdeg {u v : R × R} (hu : u ∈ slots a b) (hv : v ∈ slots a b) :
    (Δ u v).natDegree ≤ a+b := by
  have hd {p r : R × R} (h : p ∈ slots a b) (hr : r ∈ slots a b) :
      (p.2*r.1).natDegree ≤ a+b := by
    have h₁ := vLe (sl.mp h).2.2
    have h₂ := (mMem.mp (sl.mp hr).1).2
    exact natDegree_mul_le.trans (by omega)
  exact (natDegree_sub_le _ _).trans (max_le (hd hu hv) (hd hv hu))

theorem diag_slots (hs : Budget n s) (ha : a+b ≤ 100*n) :
    (((slots a b ×ˢ slots a b).filter (fun z => Δ z.1 z.2 = 0)).card:ℝ) ≤ q (a+(b:ℤ)+s) := by
  let S := (slots a b ×ˢ slots a b).filter (fun z => Δ z.1 z.2 = 0)
  let p (z : (R × R) × R × R) := (z.1.1,z.2.2)
  have hp : ∀ z ∈ S, p z ∈ slots a b := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hz).1
    exact sl.mpr ⟨(sl.mp h1).1,(sl.mp h2).2⟩
  apply card_by hp (slotsCard a b)
  intro z hz
  obtain ⟨hm,hd⟩ := mMem.mp (sl.mp hz).1
  have he := vLe (sl.mp hz).2.2
  have hh : (z.1*z.2).natDegree ≤ 100*n := natDegree_mul_le.trans (by omega)
  have h0 := mul_ne_zero hm.ne_zero (sl.mp hz).2.1
  refine le_trans ?_ (hs.dv h0 hh)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun w => w.2.1)
  · intro w hw
    obtain ⟨hw',rfl⟩ := mem_filter.mp hw
    obtain ⟨hw'',hh'⟩ := mem_filter.mp hw'
    obtain ⟨_,h2⟩ := mem_product.mp hw''
    refine (div_mem h0).mpr ⟨(mMem.mp (sl.mp h2).1).1, w.1.2,?_⟩
    have ht := sub_eq_zero.mp hh'
    change w.1.1*w.2.2 = w.2.1*w.1.2
    exact (mul_comm _ _).trans (ht.symm.trans (mul_comm _ _))
  intro w hw v hv h
  obtain ⟨hw',hwp⟩ := mem_filter.mp hw
  obtain ⟨hv',hvp⟩ := mem_filter.mp hv
  have heq := hwp.trans hvp.symm
  have h1 : w.1.1 = v.1.1 := (Prod.mk.inj heq).1
  have h2 : w.2.2 = v.2.2 := (Prod.mk.inj heq).2
  obtain ⟨hw'',hdw⟩ := mem_filter.mp hw'
  have hvd := (mem_filter.mp hv').2
  have hn := (mMem.mp (sl.mp (mem_product.mp hw'').2).1).1.ne_zero
  refine Prod.ext (Prod.ext h1 (mul_right_cancel₀ hn ?_)) (Prod.ext h h2)
  change w.2.1 = v.2.1 at h
  rw [sub_eq_zero.mp hdw,h,h1,h2,sub_eq_zero.mp hvd]

theorem diag_ind (hs : Budget n s) (ha : a+b ≤ 100*n) :
    ∑ u ∈ slots a b, ∑ v ∈ slots a b, (if Δ u v = 0 then (1:ℝ) else 0) ≤ q (a+(b:ℤ)+s) := by
  rw [← sum_product',← sum_filter,sum_const,nsmul_one]
  exact diag_slots hs ha

theorem loss_delta {u v : R × R} (hu : u ∈ slots a b) (hv : v ∈ slots a b) (c : R) :
    loss (u.1*v.1) (c*Δ u v) ≤ loss (u.1*v.1) (c*u.2*v.2) := by
  have hm := ((mMem.mp (sl.mp hu).1).1.mul (mMem.mp (sl.mp hv).1).1)
  apply loss_weak hm
  intro T J ht hs htj hh
  have hd : T ∣ u.1*v.1 := ⟨J,ht⟩
  refine (hh.of_mul_left_left.of_mul_left_left).mul_left ?_
  apply isCoprime_of_prime_dvd (fun h => (hm.ne_zero (zero_dvd_iff.mp (h.2 ▸ hd))))
  intro p hp hpΔ hpt
  have hc := hh.of_isCoprime_of_dvd_right hpt
  have hne : ¬p ∣ u.2 := hp.irreducible.coprime_iff_not_dvd.mp hc.of_mul_left_left.of_mul_left_right.symm
  have hne' : ¬p ∣ v.2 := hp.irreducible.coprime_iff_not_dvd.mp hc.of_mul_left_right.symm
  have he (hl : p ∣ u.1) (hr : p ∣ v.1) : False := by
    have h₀ : IsCoprime p J := htj.of_isCoprime_of_dvd_left hpt
    have hp2 : p*p ∣ T*J := ht ▸ mul_dvd_mul hl hr
    exact hp.not_isUnit (hs p ((h₀.mul_left h₀).dvd_of_dvd_mul_right hp2))
  rcases hp.dvd_or_dvd (hpt.trans hd) with hl|hr
  · have h₁ := dvd_mul_of_dvd_right hl v.2
    have h₂ := hp.dvd_or_dvd ((dvd_sub_left h₁).mp hpΔ)
    exact he hl (h₂.resolve_left hne)
  · have h₁ := dvd_mul_of_dvd_right hr u.2
    have h₂ := hp.dvd_or_dvd ((dvd_sub_right h₁).mp hpΔ)
    exact he (h₂.resolve_left hne') hr

/- Reciprocity and the second moment over the outside modulus. -/
variable {H v : ℕ} {D E c : R} {u u' : R × R}

def ik (P x f : R) := if IsCoprime x P then ψ P (f*iv P x) else 0

theorem ik_norm (P x f : R) : ‖ik P x f‖ ≤ 1 := by unfold ik; split <;> simp

theorem ik_bound (hs : Budget n s) (hp : P.Monic) (hd : P.natDegree ≤ 100*n)
    (hc : IsCoprime D P) (f : R)
    (h₁ : 4*H + 10000*s ≤ P.natDegree)
    (h₂ : P.natDegree + 4*H + 10000*s ≤ 2*v) :
    ‖∑ x ∈ M v, ik P x (f*iv P D)‖ ≤
      q ((v:ℤ)-2*H-4000*s) * loss P f := by
  have hl := loss_weak (f := f) (g := f*iv P D) hp (fun T _ h _ _ hft =>
    hft.mul_left ((iv_cop hc).of_isCoprime_of_dvd_right ⟨_,h⟩))
  have hh := complete hp v _ (K_general hs hp hd (f*iv P D))
  refine hh.trans ?_
  rw [← mul_assoc,← mul_assoc,qm,← rt2 (max _ _ + _),rtm]
  exact mul_le_mul (rtq (by omega)) hl (loss_pos _ _).le (qn _)

def recip (D E c B P : R) (u : R × R) : ℂ :=
  if IsCoprime P (u.1*B*E) then ψ (u.1*B*E) (c*u.2*iv (u.1*B*E) (P*D)) else 0

theorem recip_norm (D E c B P : R) (u : R × R) : ‖recip D E c B P u‖ ≤ 1 := by
  unfold recip; split <;> simp

theorem ψ_raise {L Q G A : R} (hl : L.Monic) (hq : Q.Monic) (h : G = L*Q)
    (hc : IsCoprime A G) (f : R) :
    ψ L (f*iv L A) = ψ G (f*Q*iv G A) := by
  have he : L ∣ G := ⟨_,h⟩
  rw [ψ_r (show red L (f*iv L A) = red L (f*iv G A) by rw [map_mul,map_mul,iv_down hc he]),
    ← ψ_scale hl hq,← h,mul_right_comm f]

theorem ik_product (hu : u.1.Monic) (hv : u'.1.Monic) (hb : B.Monic) (he : E.Monic)
    (hd : IsCoprime D (u.1*u'.1*B*E)) (P c : R) :
    recip D E c B P u * conj (recip D E c B P u') =
      ik (u.1*u'.1*B*E) P (c*Δ u u' * iv (u.1*u'.1*B*E) D) := by
  have heq : IsCoprime P (u.1*u'.1*B*E) ↔
      IsCoprime P (u.1*B*E) ∧ IsCoprime P (u'.1*B*E) := by
    simp only [cop_iff]; tauto
  unfold recip ik
  by_cases hg : IsCoprime P (u.1*u'.1*B*E)
  · obtain ⟨h₁,h₂⟩ := heq.mp hg
    rw [ite_eq_left hg,ite_eq_left h₁,ite_eq_left h₂,
      ψ_raise ((hu.mul hb).mul he) hv (by ring) (hg.mul_left hd),
      ψ_raise ((hv.mul hb).mul he) hu (by ring) (hg.mul_left hd),← ψ_sub]
    apply ψ_r
    rw [map_sub, map_mul, map_mul (red _) (_*u.1),iv_mul hg hd]
    simp only [Δ,map_mul,map_sub]
    ring
  rw [ite_eq_right hg]
  by_cases h : IsCoprime P (u.1*B*E)
  · rw [ite_eq_right (show ¬ IsCoprime P (u'.1*B*E) from fun hv' => hg (heq.mpr ⟨h,hv'⟩)),
      map_zero,mul_zero]
  rw [ite_eq_right h,zero_mul]

structure BaseRange (n s a b H v e : ℕ) : Prop where
  margin : H+10000*s ≤ a
  low : 4*H+10000*s ≤ 2*a+b+e
  high : (2*a+b+e)+4*H+10000*s ≤ 2*v
  small : e ≤ s
  len : a+b ≤ n
  out : v ≤ n

theorem lossAB (hs : Budget n s) (hc : c ≠ 0) (hd : c.natDegree ≤ n)
    (ha : a ≤ n) (hH : H ≤ n) :
    ∑ u ∈ slots a H, ∑ v ∈ slots a H, loss (u.1*v.1) (c*u.2*v.2) ≤
      q (2*(a:ℤ)+2*H+6*s) := by
  simp only [slots,sum_product]
  calc
    _ = ∑ t ∈ Nz H, ∑ t' ∈ Nz H, ∑ A ∈ M a, ∑ A' ∈ M a, loss (A*A') (c*t*t') := by
      simp_rw [sum_comm (s := M a) (t := Nz H)]
    _ ≤ _ := by
      refine sum_q' (nzCard _) (y := (H:ℤ)+(2*a+6*s)) ?_ (by omega)
      intro t ht
      refine sum_q' (nzCard _) (y := 2*(a:ℤ)+6*s) ?_ (by omega)
      intro t' ht'
      have he := mul_ne_zero (mul_ne_zero hc (nzMem.mp ht).1) (nzMem.mp ht').1
      have hh : (c*t*t').natDegree ≤ 3*n :=
        natDegree_mul_le.trans (by
          have := natDegree_mul_le (p := c) (q := t)
          have := vLe (nzMem.mp ht).2
          have := vLe (nzMem.mp ht').2
          omega)
      refine (sum_le_sum (fun A hA => loss_sum hs (mMem.mp hA).1 he
        (by have := (mMem.mp hA).2;omega) (by omega : a ≤ 100*n))).trans ?_
      rw [← mul_sum]
      exact (qmul (le_refl _) (loss_single hs he (by omega) (by omega : a ≤ 100*n))
        (qn _)).trans (qle (by omega))

theorem lossB (hs : Budget n s) (hc : c ≠ 0) (hd : c.natDegree ≤ n)
    (hu : u ∈ slots a H) (hv : u' ∈ slots a H) (hΔ : Δ u u' ≠ 0)
    (he : E.Monic) (ha : a ≤ n) (hb : b ≤ n) (hH : H ≤ n) :
    ∑ B ∈ M b, loss (u.1*u'.1*B*E) (c*Δ u u') ≤
      q (b+3*(s:ℤ)+E.natDegree) * loss (u.1*u'.1) (c*u.2*u'.2) := by
  have h₁ := mMem.mp (sl.mp hu).1
  have h₂ := mMem.mp (sl.mp hv).1
  have hq := h₁.1.mul h₂.1
  have h₃ : (u.1*u'.1).natDegree+(c*Δ u u').natDegree ≤ 100*n := by
    rw [h₁.1.natDegree_mul h₂.1,h₁.2,h₂.2]
    have := Δdeg hu hv
    have hh : (c*Δ u u').natDegree ≤ _ := natDegree_mul_le
    omega
  refine (sum_le_sum (fun B hB => loss_mul (hq.mul (mMem.mp hB).1) he (c*Δ u u'))).trans ?_
  rw [← sum_mul,← qm,mul_right_comm _ (q E.natDegree)]
  apply mul_le_mul_of_nonneg_right _ (qn _)
  exact (loss_sum hs hq (mul_ne_zero hc hΔ) h₃ (by omega : b ≤ 100*n)).trans
    (mul_le_mul_of_nonneg_left (loss_delta hu hv c) (qn _))

def entry (D E c B P : R) (W : R → R × R → ℂ) (u : R × R) :=
  W B u * recip D E c B P u

def WeightOK (s a b H : ℕ) (D E : R) (W : R → R × R → ℂ) :=
  ∀ B ∈ M b, ∀ u ∈ slots a H, ‖W B u‖ ≤ q (20*(s:ℤ)) ∧
    (W B u ≠ 0 → IsCoprime D (u.1*B*E))

theorem corr_bound {W : R → R × R → ℂ} (hs : Budget n s)
    (hr : BaseRange n s a b H v E.natDegree) (he : E.Monic) (c : R)
    (hw : WeightOK s a b H D E W)
    (hu : u ∈ slots a H) (hu' : u' ∈ slots a H) (hb : B ∈ M b)
    (_hn : Δ u u' ≠ 0) :
    ‖∑ P ∈ M v, entry D E c B P W u * conj (entry D E c B P W u')‖ ≤
      q ((v:ℤ)-2*H-3960*s) * loss (u.1*u'.1*B*E) (c*Δ u u') := by
  have h₁ := mMem.mp (sl.mp hu).1
  have h₂ := mMem.mp (sl.mp hu').1
  have h₃ := mMem.mp hb
  have hP := ((h₁.1.mul h₂.1).mul h₃.1).mul he
  have hd : (u.1*u'.1*B*E).natDegree = 2*a+b+E.natDegree := by
    rw [((h₁.1.mul h₂.1).mul h₃.1).natDegree_mul he,(h₁.1.mul h₂.1).natDegree_mul h₃.1,
      h₁.1.natDegree_mul h₂.1,h₁.2,h₂.2,h₃.2,two_mul]
  by_cases hz : W B u = 0 ∨ W B u' = 0
  · refine le_trans ?_ (mul_nonneg (qn _) (loss_pos _ _).le)
    rcases hz with hz|hz <;> simp [entry,hz]
  push Not at hz
  obtain ⟨he1,he2⟩ := hw B hb u hu
  obtain ⟨he3,he4⟩ := hw B hb u' hu'
  have hc : IsCoprime D (u.1*u'.1*B*E) :=
    (((he2 hz.1).of_mul_right_left.of_mul_right_left.mul_right
      (he4 hz.2).of_mul_right_left.of_mul_right_left).mul_right
        (he2 hz.1).of_mul_right_left.of_mul_right_right).mul_right (he2 hz.1).of_mul_right_right
  have hk := ik_bound hs hP (by have := hr.high; have := hr.out; omega)
    hc (c*Δ u u') (by rw [hd]; exact hr.low) (by rw [hd]; exact hr.high)
  have h' : ∀ P, entry D E c B P W u * conj (entry D E c B P W u') =
      W B u * conj (W B u') * ik (u.1*u'.1*B*E) P (c*Δ u u' * iv (u.1*u'.1*B*E) D) := by
    intro P
    rw [entry,entry,map_mul,mul_mul_mul_comm,ik_product h₁.1 h₂.1 h₃.1 he hc]
  simp_rw [h',← mul_sum]
  rw [norm_mul,norm_mul,Complex.norm_conj]
  refine (mul_le_mul (qmul he1 he3 (norm_nonneg _)) hk (norm_nonneg _) (qn _)).trans ?_
  rw [← mul_assoc,qm]
  exact mul_le_mul_of_nonneg_right (qle (by omega)) (loss_pos _ _).le

theorem corr_sum {W : R → R × R → ℂ} (hs : Budget n s)
    (hr : BaseRange n s a b H v E.natDegree) (he : E.Monic) (hc : c ≠ 0)
    (hd : c.natDegree ≤ n) (hw : WeightOK s a b H D E W)
    (hu : u ∈ slots a H) (hu' : u' ∈ slots a H) :
    ∑ B ∈ M b, ‖∑ P ∈ M v, entry D E c B P W u * conj (entry D E c B P W u')‖ ≤
      (if Δ u u' = 0 then (1:ℝ) else 0) * q (b+(v:ℤ)+40*s) +
      q ((v:ℤ)+b-2*H-3900*s) * loss (u.1*u'.1) (c*u.2*u'.2) := by
  by_cases h : Δ u u' = 0
  · rw [ite_eq_left h,one_mul]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (qn _) (loss_pos _ _).le))
    refine sum_q' (qM b).le (y := (v:ℤ)+40*s) ?_ (by omega)
    intro B hb
    refine norm_q' (qM v).le (y := 20*(s:ℤ)+20*s) ?_ (by omega)
    intro P _
    have hh (w : R × R) (h : w ∈ slots a H) : ‖entry D E c B P W w‖ ≤ q (20*(s:ℤ)) := by
      rw [entry,norm_mul]
      exact (mul_le_mul_of_nonneg_left (recip_norm _ _ _ _ _ _) (norm_nonneg _)).trans
        (by rw [mul_one]; exact (hw B hb w h).1)
    rw [norm_mul,Complex.norm_conj]
    exact qmul (hh u hu) (hh u' hu') (norm_nonneg _)
  rw [ite_eq_right h,zero_mul,zero_add]
  refine (sum_le_sum (fun B hb => corr_bound hs hr he c hw hu hu' hb h)).trans ?_
  rw [← mul_sum]
  have hh := hr.len
  have hm := hr.margin
  refine (mul_le_mul_of_nonneg_left (lossB hs hc hd hu hu' h he (by omega)
    (by omega : b ≤ n) (by omega)) (qn _)).trans ?_
  rw [← mul_assoc,qm]
  exact mul_le_mul_of_nonneg_right (qle (by have := hr.small; omega)) (loss_pos _ _).le

theorem recip_sq {W : R → R × R → ℂ} (hs : Budget n s)
    (hr : BaseRange n s a b H v E.natDegree) (he : E.Monic) (hc : c ≠ 0)
    (hd : c.natDegree ≤ n) (hw : WeightOK s a b H D E W) :
    ∑ B ∈ M b, ∑ P ∈ M v, ‖∑ u ∈ slots a H, entry D E c B P W u‖ ^ 2 ≤
      q ((v:ℤ)+2*a+b-3800*s) := by
  have h₁ := hr.margin
  have h₂ := hr.len
  have h₃ := hs.big
  refine (sum_le_sum (fun B _ => norm_square_sum (M v) (slots a H)
    (fun P => entry D E c B P W))).trans ?_
  rw [sum_comm]
  refine le_trans (b := ∑ u ∈ slots a H, ∑ w ∈ slots a H,
    ((if Δ u w = 0 then (1:ℝ) else 0) * q (b+(v:ℤ)+40*s) +
      q ((v:ℤ)+b-2*H-3900*s) * loss (u.1*w.1) (c*u.2*w.2))) ?_ ?_
  · refine sum_le_sum fun u hu => ?_
    rw [sum_comm (s := M b)]
    exact sum_le_sum (fun w hw' => corr_sum hs hr he hc hd hw hu hw')
  simp only [sum_add_distrib,← sum_mul,← mul_sum]
  have hda := diag_ind hs (by omega : a+H ≤ 100*n)
  have hdb := lossAB hs hc hd (by omega : a ≤ n) (by omega : H ≤ n)
  apply qsum _ _ (x := ((a:ℤ)+H+s)+(b+v+40*s))
    (y := ((v:ℤ)+b-2*H-3900*s)+(2*a+2*H+6*s)) (by omega) (by omega)
  · rw [← qm ((a:ℤ)+H+s) _]
    exact mul_le_mul_of_nonneg_right hda (qn _)
  · rw [← qm ((v:ℤ)+b-2*H-3900*s) _]
    exact mul_le_mul_of_nonneg_left hdb (qn _)

theorem base_est {W : R → R × R → ℂ} (hs : Budget n s)
    (hr : BaseRange n s a b H v E.natDegree) (he : E.Monic) (hc : c ≠ 0)
    (hd : c.natDegree ≤ n) (hw : WeightOK s a b H D E W)
    {S : Finset R} (hp : S ⊆ M v) :
    ∑ P ∈ S, ‖∑ B ∈ M b, ∑ u ∈ slots a H, entry D E c B P W u‖ ≤
      q ((v:ℤ)+a+b-1900*s) := by
  refine (slide S (M b) (fun P B => ∑ u ∈ slots a H, entry D E c B P W u)).trans ?_
  refine le_trans (b := ∑ B ∈ M b, ∑ P ∈ M v, ‖∑ u ∈ slots a H, entry D E c B P W u‖)
    (sum_le_sum (fun _ _ => sum_sub hp (fun _ _ => norm_nonneg _))) ?_
  have ht := recip_sq hs hr he hc hd hw
  rw [← sum_product'] at ht ⊢
  exact cs_q (card_prod (qM b).le (qM v).le) ht (by omega)

/- Fourier rows. The data are fixed for one choice of the small divisor of h. -/
structure Row (n s : ℕ) where
  u : ℕ
  v : ℕ
  H : ℕ
  h : R
  D : R
  E : R
  Ps : Finset R
  hs : Budget n s
  hu : u ≤ n
  hv : v ≤ n
  hVs : s < v
  hH : 0 < H
  hHv : H < v
  hhh : h ≠ 0
  hd : h.natDegree ≤ n
  hmax : h.natDegree+H ≤ v+D.natDegree+u+E.natDegree
  hD : D.Monic
  hE : E.Monic
  hDE : IsCoprime D E
  hsize : D.natDegree+E.natDegree ≤ s
  hPs : ∀ P ∈ Ps, P ∈ M v ∧ Irreducible P ∧ ¬ P ∣ h

def ω (H : ℕ) (t : R) : ℂ := ZMod.stdAddChar (-(t.coeff (H-1)))

theorem ω_norm (H : ℕ) (t : R) : ‖ω H t‖ = 1 := AddChar.norm_apply _ _

namespace Row
variable (r : Row n s)

theorem mP (hp : P ∈ r.Ps) : P ∈ M r.v := (r.hPs P hp).1
theorem monP (hp : P ∈ r.Ps) : P.Monic := (mMem.mp (r.mP hp)).1
theorem degP (hp : P ∈ r.Ps) : P.natDegree = r.v := (mMem.mp (r.mP hp)).2
theorem irrP (hp : P ∈ r.Ps) : Irreducible P := (r.hPs P hp).2.1
theorem subP : r.Ps ⊆ M r.v := fun _ => r.mP
theorem cardP : (r.Ps.card:ℝ) ≤ q r.v :=
  le_trans (by exact_mod_cast card_le_card r.subP) (qM _).le
theorem copP (hp : P ∈ r.Ps) (hd : f.natDegree < r.v) (hf : f ≠ 0) : IsCoprime f P := by
  exact ((r.irrP hp).coprime_iff_not_dvd.mpr fun he =>
    (not_le.mpr hd) ((r.degP hp) ▸ natDegree_le_of_dvd he hf)).symm

theorem copD (hp : P ∈ r.Ps) : IsCoprime r.D P :=
  r.copP hp (by have := r.hsize; have := r.hVs; omega) r.hD.ne_zero
theorem copE (hp : P ∈ r.Ps) : IsCoprime r.E P :=
  r.copP hp (by have := r.hsize; have := r.hVs; omega) r.hE.ne_zero
theorem copH (hp : P ∈ r.Ps) : IsCoprime r.h P :=
  ((r.irrP hp).coprime_iff_not_dvd.mpr (r.hPs _ hp).2.2).symm
theorem copT (hp : P ∈ r.Ps) (ht : f ∈ Nz r.H) : IsCoprime f P :=
  r.copP hp ((vLt (nzMem.mp ht).2 (nzMem.mp ht).1).trans r.hHv) (nzMem.mp ht).1

def phase (P x t : R) :=
  ψ (P*r.D) (r.h*t*iv (P*r.D) (x*r.E)) * ω r.H t

def block (P x : R) :=
  if IsCoprime x (P*r.D) then ∑ t ∈ Nz r.H, r.phase P x t else 0

theorem block_norm (P x : R) : ‖r.block P x‖ ≤ q r.H := by
  unfold block
  split
  · refine norm_q' (nzCard _) (y := 0) ?_ (by omega)
    intro t _
    rw [phase,norm_mul,ψ_norm,ω_norm,qzero,one_mul]
  · rw [norm_zero]; exact qn _

def bil (a b : ℕ) (α β : R → ℂ) (P : R) :=
  ∑ A ∈ M a, ∑ B ∈ M b, α A * β B * r.block P (A*B)

theorem bil_swap (a b : ℕ) (α β : R → ℂ) (P : R) :
    r.bil a b α β P = r.bil b a β α P := by
  unfold bil
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_congr rfl fun A _ => by rw [mul_comm A,mul_comm (α A)]

def far (t : R) := ZMod.stdAddChar ((r.h*t).coeff (r.v+r.D.natDegree+r.u+r.E.natDegree-1))

theorem far_eq (hp : P ∈ r.Ps) (hx : f ∈ M r.u) (ht : g ∈ Nz r.H) :
    ψ (P*r.D*(f*r.E)) (r.h*g) = r.far g := by
  obtain ⟨hf,he⟩ := mMem.mp hx
  have hm := ((r.monP hp).mul r.hD).mul (hf.mul r.hE)
  have hh : (P*r.D*(f*r.E)).natDegree = r.v+r.D.natDegree+r.u+r.E.natDegree := by
    rw [((r.monP hp).mul r.hD).natDegree_mul (hf.mul r.hE),(r.monP hp).natDegree_mul r.hD,
      hf.natDegree_mul r.hE,r.degP hp,he];omega
  have hv := vMul le_rfl (nzMem.mp ht).2 (r.hmax.trans hh.ge)
  rw [ψ_small hm hv,hh]
  rfl

def rwgt (α β : R → ℂ) (B : R) (u : R × R) :=
  if IsCoprime (u.1*B) r.D then
    α u.1 * β B * (r.far u.2 * ω r.H u.2) else 0

theorem w_ok {α β : R → ℂ} (hα : ∀ A ∈ M a, ‖α A‖ ≤ q (10*(s:ℤ)))
    (hβ : ∀ B ∈ M b, ‖β B‖ ≤ q (10*(s:ℤ))) :
    WeightOK s a b r.H r.D r.E (r.rwgt α β) := by
  intro B hb u hu
  unfold rwgt
  split
  · rename_i h
    refine ⟨?_, fun _ => h.symm.mul_right r.hDE⟩
    rw [norm_mul,norm_mul,norm_mul,ω_norm,far,AddChar.norm_apply,one_mul,mul_one]
    exact (qmul (hα _ (sl.mp hu).1) (hβ _ hb) (norm_nonneg _)).trans (qle (by omega))
  · exact ⟨by rw [norm_zero]; exact qn _, fun h => (h rfl).elim⟩

theorem rec_row (hp : P ∈ r.Ps) (hx : A*B ∈ M r.u) (α β : R → ℂ) :
    α A*β B*r.block P (A*B) =
      ∑ t ∈ Nz r.H, entry r.D r.E (-r.h) B P (r.rwgt α β) (A,t) := by
  have hc : IsCoprime P (A*B*r.E) ↔ IsCoprime (A*B) P := by
    rw [cop_iff,and_iff_left (r.copE hp).symm,isCoprime_comm]
  unfold block
  by_cases h : IsCoprime (A*B) (P*r.D)
  · have h₁ := h.of_mul_right_left
    have h₂ := h.of_mul_right_right
    rw [ite_eq_left h,mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have he := (hc.mpr h₁).mul_left (h₂.symm.mul_right r.hDE)
    have hm := (mMem.mp hx).1.mul r.hE
    simp only [phase,entry,rwgt,recip,ite_eq_left (hc.mpr h₁),ite_eq_left h₂]
    rw [ψ_recip ((r.monP hp).mul r.hD) hm he,r.far_eq hp hx ht,neg_mul,neg_mul]
    ring
  rw [ite_eq_right h,mul_zero]
  symm
  apply sum_eq_zero
  intro t _
  by_cases e : IsCoprime (A*B) P
  · have h' : ¬IsCoprime (A*B) r.D := fun h' => h (e.mul_right h')
    simp only [entry,rwgt,ite_eq_right h',zero_mul]
  simp only [entry,recip,ite_eq_right (mt hc.mp e),mul_zero]

theorem rec_bil (hp : P ∈ r.Ps) (hu : a+b = r.u) (α β : R → ℂ) :
    r.bil a b α β P = ∑ B ∈ M b, ∑ u ∈ slots a r.H, entry r.D r.E (-r.h) B P (r.rwgt α β) u := by
  rw [bil,sum_comm]
  apply sum_congr rfl
  intro B hb
  rw [slots,sum_product]
  exact sum_congr rfl fun A ha => r.rec_row hp (hu ▸ mMul ha hb) α β

theorem base_bil (hr : BaseRange n s a b r.H r.v r.E.natDegree)
    (hu : a+b = r.u) {α β : R → ℂ} (hα : ∀ A ∈ M a, ‖α A‖ ≤ q (10*(s:ℤ)))
    (hβ : ∀ B ∈ M b, ‖β B‖ ≤ q (10*(s:ℤ))) :
    ∑ P ∈ r.Ps, ‖r.bil a b α β P‖ ≤ q ((r.v:ℤ)+r.u-1900*s) := by
  rw [← hu]
  push_cast
  rw [← add_assoc]
  refine le_trans (le_of_eq (sum_congr rfl (fun P hp => congrArg norm (r.rec_bil hp hu α β)))) ?_
  exact base_est r.hs hr r.hE (neg_ne_zero.mpr r.hhh)
    (by rw [natDegree_neg]; exact r.hd) (r.w_ok hα hβ) r.subP

theorem I_loss (hp : P ∈ r.Ps) (hf : IsCoprime f P) : loss (P*r.D) f ≤ q s := by
  have h0 : bad P f ≤ 0 := bad_le (r.monP hp)
    ⟨1,P,monic_one,r.monP hp,(mul_one _).symm,(r.irrP hp).squarefree,isCoprime_one_right,
      hf,natDegree_one⟩
  refine (loss_mul (r.monP hp) r.hD f).trans ?_
  rw [loss,Nat.eq_zero_of_le_zero h0,Nat.cast_zero,rtz,one_mul]
  exact qle (by have := r.hsize; omega)

theorem I_term (hp : P ∈ r.Ps) (ht : f ∈ Nz r.H)
    (hA : IsCoprime A (P*r.D)) :
    IsCoprime (r.h*f*iv (P*r.D) (A*r.E)) P := by
  have he := hA.mul_left ((r.copE hp).mul_right r.hDE.symm)
  exact ((r.copH hp).mul_left (r.copT hp ht)).mul_left
    (iv_cop he).of_mul_right_left

theorem I_eval (hp : P ∈ r.Ps) (hA : IsCoprime A (P*r.D)) (B : R) :
    r.block P (A*B) =
      ∑ t ∈ Nz r.H, ik (P*r.D) B (r.h*t*iv (P*r.D) (A*r.E)) * ω r.H t := by
  by_cases hb : IsCoprime B (P*r.D)
  · rw [block,ite_eq_left (hA.mul_left hb)]
    refine sum_congr rfl fun t _ => ?_
    rw [ik,ite_eq_left hb,phase]
    refine congrArg (fun z => z * ω r.H t) ?_
    apply ψ_r
    rw [mul_right_comm A B r.E, map_mul,iv_mul (hA.mul_left ((r.copE hp).mul_right r.hDE.symm)) hb]
    simp only [map_mul,mul_assoc]
  have hh : ¬IsCoprime (A*B) (P*r.D) := fun h => hb h.of_mul_left_right
  simp [block,hh,ik,hb]

theorem I_smooth (hp : P ∈ r.Ps) (A : R)
    (h₁ : 2*r.H+10000*s+r.v ≤ 2*b) (h₂ : 2*r.H+10000*s ≤ r.v) :
    ‖∑ B ∈ M b, r.block P (A*B)‖ ≤ q ((b:ℤ)-4000*s) := by
  by_cases hA : IsCoprime A (P*r.D)
  case neg =>
    have he (B : R) : ¬IsCoprime (A*B) (P*r.D) := fun h => hA h.of_mul_left_left
    simp only [block,ite_eq_right (he _),sum_const_zero,norm_zero]
    exact qn _
  simp_rw [r.I_eval hp hA]
  rw [sum_comm]
  refine norm_q' (nzCard r.H) (y := (b:ℤ)-4000*s-r.H) ?_ (by omega)
  intro t ht
  rw [← sum_mul,norm_mul,ω_norm,mul_one]
  have hh := r.I_term hp ht hA
  have hd := r.hsize
  have hm := r.hVs
  have he := r.hv
  have hf : (P*r.D).natDegree = r.v+r.D.natDegree := by
    rw [(r.monP hp).natDegree_mul r.hD,r.degP hp]
  have hg : (P*r.D).natDegree ≤ 100*n := by omega
  refine (complete ((r.monP hp).mul r.hD) b _ (K_general r.hs ((r.monP hp).mul r.hD) hg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (r.I_loss hp hh) (mul_nonneg (qn _) (rtn _))) (qn _)).trans ?_
  rw [mul_right_comm _ (rt _),qm,← mul_assoc,qm,← rt2 (max _ _ + _),rtm]
  exact rtq (by omega)

theorem typeI (hu : a+b = r.u) (h₁ : 2*r.H+10000*s+r.v ≤ 2*b)
    (h₂ : 2*r.H+10000*s ≤ r.v)
    {α : R → ℂ} (hα : ∀ A ∈ M a, ‖α A‖ ≤ q (10*(s:ℤ))) :
    ∑ P ∈ r.Ps, ‖r.bil a b α (fun _ => 1) P‖ ≤ q ((r.v:ℤ)+r.u-3900*s) := by
  refine sum_q' r.cardP (y := (a:ℤ)+b-3990*s) ?_ (by omega)
  intro P hp
  refine norm_q' (qM a).le (y := (b:ℤ)-3990*s) ?_ (by omega)
  intro A ha
  simp only [mul_one,← mul_sum]
  exact (mult_norm (hα A ha) (r.I_smooth hp A h₁ h₂)).trans (qle (by omega))

end Row

/- The centered estimate is used only in the following degree window. -/
structure CenterRange (n s a b H v : ℕ) : Prop where
  big : 5*H+100000*s ≤ a+b
  diag : 2*H+v+100000*s ≤ a+(a+b)
  out : a+b+4*H+100000*s ≤ 2*v
  ab : a ≤ b
  short : b < v
  len : a+b ≤ n
  ext : v ≤ n
  marg : H+100000*s ≤ a

structure Bands (s u v H : ℕ) : Prop where
  left : u ≤ v+H+10*s
  right : v ≤ u+H+10*s
  region : (8*H + 10000000*s ≤ max u v ∨
    (4*H+max u v+10000000*s ≤ 2*min u v ∧
      (19*H+10000000*s ≤ 3*max u v ∨
       8*H+3*min u v+10000000*s ≤ 4*max u v)))

theorem Bands.outer {u : ℕ} (h : Bands s u v H) :
    u+4*H+1000000*s ≤ 2*v ∧ v+4*H+1000000*s ≤ 2*u ∧ 2*H+10000*s ≤ v := by
  rcases h with ⟨h₁,h₂,h₃⟩
  omega

theorem Bands.sep {u : ℕ} (hs : 0 < s) (h : Bands s u v H) (h₁ : u ≤ v) :
    6*H+500000*s ≤ v ∨ 8*H+3*u+500000*s ≤ 4*v := by
  have := h.region
  omega

theorem Bands.inner {u : ℕ} (h : Bands s u v H) (h₁ : v < u) :
    5*H+100000*s ≤ u ∧ 6*H+3*v+1000000*s ≤ 4*u := by
  have := h.region
  have := h.outer
  omega

structure Cut (n s u v H e k : ℕ) : Prop where
  lo : H+10000*s ≤ k
  hi : 3*k < u
  smooth : 2*H+v+2*k+10000*s ≤ 2*u
  V : 2*H+10000*s ≤ v
  route : ∀ a b : ℕ, a+b = u → a ≤ b → k < a →
    BaseRange n s a b H v e ∨ CenterRange n s a b H v

theorem cut_exists {u e : ℕ} (hs : Budget n s) (hb : Bands s u v H)
    (hu : u ≤ n) (hv : v ≤ n) (he : e ≤ s) : ∃ k, Cut n s u v H e k := by
  have hp := hs.big
  have hl := hb.left
  obtain ⟨ho₁,ho₂,ho₃⟩ := hb.outer
  rcases le_or_gt u v with h|h
  · have hi := hb.sep (by omega) h
    refine ⟨H+100000*s,⟨by omega,by omega,by omega,ho₃,?_⟩⟩
    intro a b hab ha hk
    by_cases hh : 2*a+b+e+4*H+10000*s ≤ 2*v
    · exact .inl ⟨by omega,by omega,hh,he,by omega,hv⟩
    exact .inr ⟨by omega,by omega,by omega,ha,by omega,by omega,hv,by omega⟩
  obtain ⟨h₁,h₂⟩ := hb.inner h
  refine ⟨max (H+100000*s) (2*H+v+100000*s-u),⟨by omega,by omega,by omega,ho₃,?_⟩⟩
  intro a b hab ha hk
  exact .inr ⟨by omega,by omega,by omega,ha,by omega,by omega,hv,by omega⟩


def amp (H : ℕ) (D : R) (y : R → R) (α : R → ℂ) (u : R × R) :=
  α u.1 * (ω H u.2 * ψ D (y u.1 * u.2))

def wave (a H : ℕ) (D : R) (y : R → R) (α : R → ℂ) (P z : R) :=
  ∑ u ∈ slots a H, if IsCoprime u.1 P then
    amp H D y α u * ψ P (z*u.2*iv P u.1) else 0

def Centered (n s : ℕ) : Prop :=
  ∀ (a b H v : ℕ) (D : R) (y : R → R) (α : R → ℂ),
    CenterRange n s a b H v → 0 < H → D.Monic → D.natDegree ≤ s →
    (∀ A ∈ M a, ‖α A‖ ≤ q (10*(s:ℤ))) →
    ∑ P ∈ M v, ∑ z ∈ U P, ‖wave a H D y α P z‖ ^ 4 ≤
      q ((v:ℤ)+4*a+b-12000*s)

theorem sum_inj {T' : Finset υ} {p : ι → υ} {w : υ → ℝ}
    (hm : ∀ i ∈ T, p i ∈ T') (hi : Set.InjOn p ↑T) (hw : ∀ y ∈ T', 0 ≤ w y) :
    ∑ i ∈ T, w (p i) ≤ ∑ y ∈ T', w y := by
  rw [← sum_image hi]
  exact sum_sub (image_subset_iff.mpr hm) hw

namespace Row
variable (r : Row n s)

def numerator (P B : R) := (r.h*iv P (B*r.E)*iv P r.D) % P
def aux (P B : R) := (r.h*iv r.D (B*r.E)*iv r.D P) % r.D
def cov (D y A : R) := y * iv D A
def select (D : R) (α : R → ℂ) (A : R) := if IsCoprime A D then α A else 0

theorem numerator_mem (hp : P ∈ r.Ps) (hb : B ∈ M b) (hh : b < r.v) :
    r.numerator P B ∈ U P :=
  u_mod (r.monP hp) (((r.copH hp).mul_left
    (iv_cop ((r.copP hp ((mMem.mp hb).2.trans_lt hh) (mMem.mp hb).1.ne_zero).mul_left
      (r.copE hp)))).mul_left (iv_cop (r.copD hp)))

theorem numerator_inj (hp : P ∈ r.Ps) (hh : b < r.v) :
    Set.InjOn (r.numerator P) ↑(M b) := by
  intro B hB A hA he
  have hne : red P r.h ≠ 0 := (prime_ucop (r.irrP hp)).mp (r.copH hp)
  have hD := (prime_ucop (r.irrP hp)).mp (iv_cop (r.copD hp))
  have hE := (prime_ucop (r.irrP hp)).mp (r.copE hp)
  let := PrincipalIdealRing.isMaximal_of_irreducible (r.irrP hp)
  have hv (x : R) (hx : x ∈ M b) : IsCoprime (x*r.E) P :=
    (r.copP hp ((mMem.mp hx).2.trans_lt hh) (mMem.mp hx).1.ne_zero).mul_left (r.copE hp)
  rw [numerator,numerator,← req_mod,map_mul,map_mul,map_mul,map_mul] at he
  have he' := iv_cancel (hv B hB) (mul_left_cancel₀ hne (mul_right_cancel₀ hD he)) (hv A hA)
  rw [map_mul,map_mul] at he'
  have ht (x : R) (hx : x ∈ M b) : x ∈ V P.natDegree :=
    vIff.mpr (.inr (by rw [(mMem.mp hx).2,r.degP hp];exact hh))
  exact r_inj (r.monP hp) (ht _ hB) (ht _ hA) (mul_right_cancel₀ hE he')

theorem crt_phase (hp : P ∈ r.Ps) (ha : IsCoprime A (P*r.D))
    (hb : IsCoprime B (P*r.D)) (t : R) :
    r.phase P (A*B) t =
      (ω r.H t * ψ r.D (cov r.D (r.aux P B) A * t)) *
      ψ P (r.numerator P B*t*iv P A) := by
  have he := (r.copE hp).mul_right r.hDE.symm
  have hco := ha.mul_left (hb.mul_left he)
  have h₁ : ψ P (r.h*t*iv (P*r.D) (A*B*r.E)*iv P r.D) =
      ψ P (r.numerator P B*t*iv P A) := by
    apply ψ_r
    rw [numerator,mul_assoc A B r.E]
    simp only [map_mul,iv_down hco (dvd_mul_right _ _),rmod,iv_mul ha.of_mul_right_left
      (hb.of_mul_right_left.mul_left (r.copE hp))]
    ring
  have h₂ : ψ r.D (r.h*t*iv (P*r.D) (A*B*r.E)*iv r.D P) =
      ψ r.D (cov r.D (r.aux P B) A * t) := by
    apply ψ_r
    rw [cov,aux,mul_assoc A B r.E]
    simp only [map_mul,iv_down hco (dvd_mul_left _ _),rmod,iv_mul ha.of_mul_right_right
      (hb.of_mul_right_right.mul_left r.hDE.symm)]
    ring
  rw [phase,ψ_crt (r.monP hp) r.hD (r.copD hp).symm,h₁,h₂]
  ring

def testWave (a : ℕ) (α : R → ℂ) (P y z : R) :=
  wave a r.H r.D (cov r.D y) (select r.D α) P z

theorem wave_row (hp : P ∈ r.Ps) (α : R → ℂ) (hb : IsCoprime B P) (a : ℕ) :
    ∑ A ∈ M a, α A * r.block P (A*B) =
      if IsCoprime B r.D then r.testWave a α P (r.aux P B) (r.numerator P B) else 0 := by
  by_cases hc : IsCoprime B r.D
  case neg =>
    have h (A : R) : ¬IsCoprime (A*B) (P*r.D) := fun h => hc h.of_mul_right_right.of_mul_left_right
    simp [block,h,hc]
  rw [ite_eq_left hc,testWave,wave,slots,sum_product]
  refine sum_congr rfl fun A _ => ?_
  by_cases hA : IsCoprime A (P*r.D)
  · rw [block,ite_eq_left (hA.mul_left (hb.mul_right hc)),mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [amp,select,ite_eq_left hA.of_mul_right_left,ite_eq_left hA.of_mul_right_right]
    rw [r.crt_phase hp hA (hb.mul_right hc)]; ring
  rw [block,ite_eq_right (show ¬IsCoprime (A*B) (P*r.D) from fun h => hA h.of_mul_left_left),mul_zero]
  symm
  apply sum_eq_zero
  intro t _
  by_cases h : IsCoprime A P
  · have h' : ¬IsCoprime A r.D := fun e => hA (h.mul_right e)
    simp [h,h',amp,select]
  simp [h]

theorem center_wave (hr : CenterRange n s a b r.H r.v) (h : Centered n s)
    {α : R → ℂ} (hα : ∀ A ∈ M a, ‖α A‖ ≤ q (10*(s:ℤ))) :
    ∑ P ∈ r.Ps, ∑ B ∈ M b, ‖r.testWave a α P (r.aux P B) (r.numerator P B)‖^4 ≤
      q ((r.v:ℤ)+4*a+b-11999*s) := by
  have hl (P B : R) : ‖r.testWave a α P (r.aux P B) (r.numerator P B)‖^4 ≤
      ∑ y ∈ V r.D.natDegree, ‖r.testWave a α P y (r.numerator P B)‖^4 :=
    single_le_sum (f := fun y => ‖r.testWave a α P y (r.numerator P B)‖^4) (fun _ _ => by positivity)
      (show r.aux P B ∈ V r.D.natDegree from vMod r.hD _)
  refine (sum_le_sum (fun P _ => sum_le_sum (fun B _ => hl P B))).trans ?_
  simp_rw [sum_comm (t := V r.D.natDegree)]
  have hD : r.D.natDegree ≤ s := by have := r.hsize; omega
  refine sum_q' (qv _).le (y := (r.v:ℤ)+4*a+b-12000*s) ?_ (by omega)
  intro y _
  have hsel (A : R) (ha : A ∈ M a) : ‖select r.D α A‖ ≤ q (10*(s:ℤ)) := by
    unfold select
    split
    · exact hα _ ha
    · rw [norm_zero];exact qn _
  refine le_trans ?_ (h _ _ _ _ _ (cov r.D y) _ hr r.hH r.hD hD hsel)
  refine le_trans ?_ (sum_sub r.subP (fun _ _ => by positivity))
  refine sum_le_sum fun P hp => ?_
  exact sum_inj (fun _ hb => r.numerator_mem hp hb hr.short) (r.numerator_inj hp hr.short)
    (w := fun z => ‖r.testWave a α P y z‖^4) (fun _ _ => by positivity)

theorem center_bil (hr : CenterRange n s a b r.H r.v) (h : Centered n s)
    (hu : a+b = r.u) {α β : R → ℂ} (hα : ∀ A ∈ M a, ‖α A‖ ≤ q (10*(s:ℤ)))
    (hβ : ∀ B ∈ M b, ‖β B‖ ≤ q (10*(s:ℤ))) :
    ∑ P ∈ r.Ps, ‖r.bil a b α β P‖ ≤ q ((r.v:ℤ)+r.u-1900*s) := by
  have h4 := r.center_wave hr h hα
  rw [← sum_product'] at h4
  have hw := cs4 (z := (r.v:ℤ)+r.u-2000*s) (card_prod r.cardP (qM b).le)
    h4 (by omega)
  rw [sum_product] at hw
  refine le_trans ?_ ((qmul (le_refl (q (10*(s:ℤ)))) hw (qn _)).trans (qle (by omega)))
  rw [mul_sum]
  refine sum_le_sum fun P hp => ?_
  rw [bil,sum_comm,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun B hB => ?_)
  have he : ∑ A ∈ M a, α A * β B * r.block P (A*B) =
      β B * ∑ A ∈ M a, α A * r.block P (A*B) := by
    rw [mul_sum]
    exact sum_congr rfl fun A _ => by ring
  have hb := r.copP hp ((mMem.mp hB).2.trans_lt hr.short) (mMem.mp hB).1.ne_zero
  rw [he,norm_mul,r.wave_row hp α hb]
  split
  · exact mul_le_mul_of_nonneg_right (hβ B hB) (norm_nonneg _)
  rw [norm_zero,mul_zero]
  exact mul_nonneg (qn _) (norm_nonneg _)

theorem typeII (h : Centered n s) (cut : Cut n s r.u r.v r.H r.E.natDegree k)
    (hu : a+b = r.u) (ha : k < a) (hb : k < b)
    {α β : R → ℂ} (hα : ∀ A ∈ M a, ‖α A‖ ≤ q (10*(s:ℤ)))
    (hβ : ∀ B ∈ M b, ‖β B‖ ≤ q (10*(s:ℤ))) :
    ∑ P ∈ r.Ps, ‖r.bil a b α β P‖ ≤ q ((r.v:ℤ)+r.u-1900*s) := by
  rcases le_total a b with e|e
  · rcases cut.route a b hu e ha with hr|hr
    · exact r.base_bil hr hu hα hβ
    · exact r.center_bil hr h hu hα hβ
  have hu' := (add_comm b a).trans hu
  simp_rw [r.bil_swap a b]
  rcases cut.route b a hu' e hb with hr|hr
  · exact r.base_bil hr hu' hβ hα
  · exact r.center_bil hr h hu' hβ hα

end Row

def shift (a H v : ℕ) : ℤ := 3*(a:ℤ)+H-v
def need (s b H : ℕ) : ℤ := 4*(H:ℤ)-b+20000*s

theorem CenterRange.gaps (h : CenterRange n s a b H v) :
    need s b H + 20000*s ≤ a-(H:ℤ) ∧
    need s b H + 20000*s + max 0 (2*(a:ℤ)-v) ≤ 2*H ∧
    2*need s b H + 20000*s ≤ shift a H v ∧
    v+2*(a:ℤ)+2*H+100000*s ≤ 4*(a:ℤ)+b ∧
    shift a H v + 2*a+2*H+50000*s ≤ 4*(a:ℤ)+b := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  unfold need shift
  omega

end Cofactor
