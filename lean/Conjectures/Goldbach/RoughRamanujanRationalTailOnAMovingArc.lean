import Mathlib
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowTotientRatio
noncomputable section
namespace Moving
open Finset

-- A signed integer discrepancy and the quotient of the denominator
-- identify the original pair. The published estimate of StepWindowTotientRatio
-- is used only in the final step.
def z (θ : ℝ) := Complex.exp (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)

lemma chord (θ : ℝ) : 4*|θ-round θ| ≤ ‖z θ - 1‖ := by
  let x := 2*Real.pi*(θ-round θ)
  have he : z θ = Complex.exp (Complex.I * (x:ℂ)) := by
    have hi := Complex.exp_int_mul_two_pi_mul_I (round θ)
    unfold z
    rw [show Complex.I * (x:ℂ) = ↑(2*Real.pi*θ) * Complex.I -
      (round θ:ℂ)*(2*Real.pi*Complex.I) by unfold x; push_cast; ring,
      Complex.exp_sub,hi,div_one]
  have hx : |x / 2| = Real.pi * |θ-round θ| := by
    rw [show x/2 = Real.pi*(θ-round θ) by unfold x; ring,abs_mul,
      abs_of_pos Real.pi_pos]
  have hh : |x/2| ≤ Real.pi/2 := by
    rw [hx]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round θ) Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hh
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [hx,← mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  linarith

lemma abel (w : ℂ) (hw : ‖w‖ = 1) (b : ℕ → ℂ) {l u : ℕ} (h : l ≤ u)
    (hb : ∀ n ∈ Icc l u, ‖b n‖ ≤ 1)
    (hv : (∑ n ∈ Ico l u, ‖b (n+1)-b n‖) ≤ 1) :
    ‖∑ n ∈ Icc l u, b n * w^n‖ * ‖w-1‖ ≤ 3 := by
  let f n := b n * w^n
  let g n := (b (n+1)-b n)*w^(n+1)
  have eq : (∑ n ∈ Icc l u, f n) * (w-1) =
      b u * w^(u+1) - f l - ∑ n ∈ Ico l u, g n := by
    have telesc : (∑ n ∈ Ico l u, (f (n+1) - f n)) = f u - f l := by
      rw [sum_Ico_eq_sub _ h,sum_range_sub,sum_range_sub]; abel
    have term (n) : f n * (w-1) = f (n+1) - f n - g n := by
      unfold f g
      rw [pow_succ]; ring
    rw [← sum_Ico_add_eq_sum_Icc h,add_mul,sum_mul]
    simp_rw [term]
    rw [sum_sub_distrib,telesc]
    unfold f g
    simp only [pow_succ]
    ring
  rw [← norm_mul,eq]
  have hl : ‖f l‖ ≤ 1 := by
    simpa [f,norm_mul,hw] using hb l (mem_Icc.mpr ⟨le_rfl,h⟩)
  have hu : ‖b u * w^(u+1)‖ ≤ 1 := by
    simpa [norm_mul,hw] using hb u (mem_Icc.mpr ⟨h,le_rfl⟩)
  have hg : ‖∑ n ∈ Ico l u, g n‖ ≤ 1 := by
    apply le_trans (norm_sum_le ..)
    simpa [g,norm_mul,hw] using hv
  apply le_trans (norm_sub_le ..)
  linarith [norm_sub_le (b u * w^(u+1)) (f l)]

def angle (q a : ℕ) (β : ℝ) (r v : ℕ) := (a:ℝ)/q + β - (v:ℝ)/r
def gap (q a : ℕ) (β : ℝ) (r v : ℕ) : ℤ :=
  (a:ℤ)*r - (q:ℤ)*(v + (r:ℤ)*round (angle q a β r v))

lemma gap_ne {a q r v : ℕ} (ha : a < q) (hv : v < r) (he : v*q ≠ a*r) (β : ℝ) :
    gap q a β r v ≠ 0 := by
  let t := round (angle q a β r v)
  have h1 : (a:ℤ)*r < (q:ℤ)*r := by exact_mod_cast Nat.mul_lt_mul_of_pos_right ha (by omega : 0 < r)
  have h2 : (q:ℤ)*v < (q:ℤ)*r := by exact_mod_cast Nat.mul_lt_mul_of_pos_left hv (by omega : 0 < q)
  intro h
  change (a:ℤ)*r - (q:ℤ)*(v+(r:ℤ)*t) = 0 at h
  rcases lt_trichotomy t 0 with h'|h'|h'
  · have ht : t ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (q:ℤ)*r by positivity),
      show 0 ≤ (a:ℤ)*r by positivity]
  · apply he
    rw [h',mul_zero,add_zero] at h
    rw [mul_comm v q]
    exact_mod_cast (sub_eq_zero.mp h).symm
  · have ht : 1 ≤ t := by omega
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (q:ℤ)*r by positivity),
      show 0 ≤ (q:ℤ)*v by positivity]

lemma gap_bound {Q q a r v : ℕ} {β : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hβ : 4*(q:ℝ)*Q*|β| ≤ 1) (hn : gap q a β r v ≠ 0) :
    (gap q a β r v).natAbs ≤ q*Q ∧
    3*(gap q a β r v).natAbs ≤ (q:ℝ)*r*‖z (angle q a β r v) - 1‖ := by
  let θ := angle q a β r v
  let d := gap q a β r v
  have one : (1:ℝ) ≤ d.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have h1 : (1:ℝ) ≤ (q:ℝ)*r := by exact_mod_cast Nat.mul_pos hq hr
  have hrQ' : (r:ℝ) ≤ Q := by exact_mod_cast hrQ
  have e : (d:ℝ) = q*(r:ℝ)*(θ - round θ - β) := by
    unfold d gap θ angle
    push_cast
    field_simp
    ring
  have h : (d.natAbs:ℝ) ≤ q*(r:ℝ)*(|θ-round θ| + |β|) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,e,abs_mul,
      abs_of_pos (show 0 < (q:ℝ)*r by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity)
  have small : (q:ℝ)*r*|β| ≤ 1/4 := by
    linarith only [hβ,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrQ' hq'.le) (abs_nonneg β)]
  constructor
  · have h' : (d.natAbs:ℝ) ≤ q*(Q:ℝ) := by
      linarith only [h,h1,small,mul_le_mul_of_nonneg_left hrQ' hq'.le,
        mul_le_mul_of_nonneg_left (abs_sub_round θ) (show 0 ≤ (q:ℝ)*r by positivity)]
    exact_mod_cast h'
  · change 3*(d.natAbs:ℝ) ≤ (q:ℝ)*r*‖z θ - 1‖
    linarith only [h,one,small,
      mul_le_mul_of_nonneg_left (chord θ) (show 0 ≤ (q:ℝ)*r by positivity)]

lemma same {a q r v s w : ℕ} {β : ℝ} (hq : 1 ≤ q) (ha : a.Coprime q)
    (hv : v < r) (hw : w < s)
    (hd : r/q = s/q) (he : gap q a β r v = gap q a β s w) : r = s ∧ v = w := by
  unfold gap at he
  have hm : a*r ≡ a*s [MOD q] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨(w + (s:ℤ)*round (angle q a β s w)) - (v+(r:ℤ)*round (angle q a β r v)),?_⟩
    push_cast
    linarith only [he]
  have hm' : r % q = s % q := Nat.ModEq.cancel_left_of_coprime ha.symm hm
  have er : r = s := by
    calc
      r = _ := (Nat.div_add_mod r q).symm
      _ = s := by rw [hm',hd,Nat.div_add_mod]
  subst s
  have he' := mul_left_cancel₀ (by exact_mod_cast (show q ≠ 0 by omega) : (q:ℤ) ≠ 0)
    (sub_right_injective he)
  have hvw : v ≡ w [MOD r] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨round (angle q a β r v) - round (angle q a β r w),?_⟩
    linarith only [he']
  exact ⟨rfl,hvw.eq_of_lt_of_lt hv hw⟩

def good (q a r : ℕ) := (range r).filter (fun v => v.Coprime r ∧ v*q ≠ a*r)

def code (q a : ℕ) (β : ℝ) (u : Σ _ : ℕ, ℕ) :=
  let d := gap q a β u.1 u.2
  (u.1/q, decide (d < 0), d.natAbs)

lemma total {Q q a : ℕ} {β : ℝ} (hQ : 1 ≤ Q) (hq : 1 ≤ q) (ha : a < q)
    (hc : a.Coprime q) (hβ : 4*(q:ℝ)*Q*|β| ≤ 1) :
    (∑ r ∈ Icc 1 Q, ∑ v ∈ good q a r, ((gap q a β r v).natAbs:ℝ)⁻¹) ≤
      ((↑(Q/q):ℝ)+1)*2 * (1+Real.log (q*Q:ℝ)) := by
  let V := (Icc 1 Q).sigma (good q a)
  let W := (range (Q/q+1)) ×ˢ ((univ : Finset Bool) ×ˢ Icc 1 (q*Q))
  let f := fun x : ℕ × Bool × ℕ => (x.2.2:ℝ)⁻¹
  have inj : Set.InjOn (code q a β) V := by
    rintro ⟨r,v⟩ hr ⟨s,w⟩ hs h
    simp only [code,Prod.mk.injEq,decide_eq_decide] at h
    obtain ⟨hd,h1,h2⟩ := h
    change gap q a β r v < 0 ↔ gap q a β s w < 0 at h1
    change (gap q a β r v).natAbs = (gap q a β s w).natAbs at h2
    have hv := mem_range.mp (mem_filter.mp (mem_sigma.mp hr).2).1
    have hw := mem_range.mp (mem_filter.mp (mem_sigma.mp hs).2).1
    obtain ⟨rfl,rfl⟩ := same (β:=β) (r:=r) (s:=s) (v:=v) (w:=w) hq hc hv hw hd (by omega)
    rfl
  have sub : V.image (code q a β) ⊆ W := by
    intro x hx
    obtain ⟨⟨r,v⟩,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,hv⟩ := mem_sigma.mp hr
    obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
    obtain ⟨hv,_,h⟩ := mem_filter.mp hv
    have hn := gap_ne ha (mem_range.mp hv) h β
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hr')),
      mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn,
        (gap_bound hq hr hr' hβ hn).1⟩⟩⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=f) sub fun x _ _ => by unfold f; positivity
  rw [sum_image inj] at h
  rw [sum_sigma' (σ:=fun _ => ℕ)]
  apply le_trans h
  · simp only [W,sum_product,f,sum_const,card_range,card_univ,Fintype.card_bool,nsmul_eq_mul]
    have hb := harmonic_le_one_add_log (q*Q)
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul] at hb
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma estimate {Q q a l u : ℕ} {β : ℝ} {b : ℕ → ℂ}
    (hQ : 1 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ 16*Q) (ha : a < q) (hc : a.Coprime q)
    (hβ : 4*(q:ℝ)*Q*|β| ≤ 1) (hl : l ≤ u)
    (hb : ∀ n ∈ Icc l u, ‖b n‖ ≤ 1)
    (hv : (∑ n ∈ Ico l u, ‖b (n+1)-b n‖) ≤ 1)
    (ratio : ∀ n : ℕ, 0 < n → (n:ℝ)/n.totient ≤ 1+Real.log n/Real.log 2) :
    (∑ r ∈ Icc 1 Q, (∑ v ∈ good q a r,
        ‖∑ n ∈ Icc l u, b n * Complex.exp
          (((2*Real.pi*n*angle q a β r v:ℝ):ℂ)*Complex.I)‖) / (r.totient:ℝ)) ≤
       1088 * Q * (1+Real.log Q)^2 := by
  let H := 1 + Real.log Q
  have hlQ := Real.log_nonneg (show 1 ≤ (Q:ℝ) by exact_mod_cast hQ)
  have hH : 0 < H := by unfold H; positivity
  have h' : (∑ r ∈ Icc 1 Q, (∑ v ∈ good q a r,
        ‖∑ n ∈ Icc l u, b n * Complex.exp
          (((2*Real.pi*n*angle q a β r v:ℝ):ℂ)*Complex.I)‖) / (r.totient:ℝ)) ≤
      q * (2*H) * (∑ r ∈ Icc 1 Q, ∑ v ∈ good q a r, ((gap q a β r v).natAbs:ℝ)⁻¹) := by
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    obtain ⟨hr,hrQ⟩ := mem_Icc.mp hr
    have hφ : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
    have hratio : (r:ℝ)/r.totient ≤ 2*H := by
      apply (ratio r hr).trans
      have hn := Real.log_le_log (show 0 < (r:ℝ) by exact_mod_cast hr)
        (show (r:ℝ) ≤ Q by exact_mod_cast hrQ)
      have ht : Real.log r / Real.log 2 ≤ 2*Real.log Q := by
        apply (div_le_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)).mpr
        nlinarith [Real.log_two_gt_d9]
      unfold H; linarith
    rw [sum_div,mul_sum]
    apply sum_le_sum
    intro v hmem
    obtain ⟨hv',_,hne⟩ := mem_filter.mp hmem
    have hd := gap_ne ha (mem_range.mp hv') hne β
    let θ := angle q a β r v
    let d := (gap q a β r v).natAbs
    have hd' : 0 < (d:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hd
    have hw : ‖z θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have h := abel _ hw b hl hb hv
    let L := ‖∑ n ∈ Icc l u, b n * z θ ^ n‖
    have he (n : ℕ) : Complex.exp (((2*Real.pi*n*angle q a β r v:ℝ):ℂ)*Complex.I) = z θ ^ n := by
      unfold z θ
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [he]
    have hs : 3*(d:ℝ) ≤ (q:ℝ)*r*‖z θ-1‖ := (gap_bound hq hr hrQ hβ hd).2
    have hb' : L * (d:ℝ) ≤ (q:ℝ)*r := by
      have ha : 0 ≤ L := norm_nonneg _
      have h0 : L * ‖z θ-1‖ ≤ 3 := h
      linarith only [mul_le_mul_of_nonneg_left hs ha,
        mul_le_mul_of_nonneg_left h0 (show 0 ≤ (q:ℝ)*r by positivity)]
    change L / r.totient ≤ (q:ℝ) * (2*H) * (d:ℝ)⁻¹
    rw [← div_eq_mul_inv,div_le_div_iff₀ hφ hd',mul_assoc]
    exact hb'.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hφ).mp hratio) (by positivity))
  have hsum := total hQ hq ha hc hβ
  have hq' : (q:ℝ) ≤ 16*Q := by exact_mod_cast hqQ
  have h1 : (q:ℝ)*((↑(Q/q):ℝ)+1) ≤ 17*Q := by
    have ht : (↑(Q/q):ℝ)*q ≤ Q := by exact_mod_cast Nat.div_mul_le_self Q q
    linarith
  have h2 : 1 + Real.log (q*Q:ℝ) ≤ 16*H := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<q*Q)
      (mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg Q))
    rw [Real.log_mul (by positivity : (16:ℝ)*Q ≠ 0) (by positivity),
      Real.log_mul (by norm_num : (16:ℝ) ≠ 0) (by positivity)] at h
    unfold H
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  apply h'.trans
  apply le_trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hu := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ (q:ℝ)*(2*H)*((↑(Q/q):ℝ)+1)*2 by positivity)
  have hx := mul_le_mul_of_nonneg_right h1 (show 0 ≤ H^2 by positivity)
  linarith only [hu,hx]

end Moving
end

theorem Conjectures.Goldbach.RoughRamanujanRationalTailOnAMovingArc : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q q a l u : ℕ) (β : ℝ) (b : ℕ → ℂ),
    1 ≤ Q → 1 ≤ q → q ≤ 16*Q → a < q → a.Coprime q →
    4 * (q:ℝ) * Q * |β| ≤ 1 → l ≤ u →
    (∀ n ∈ Finset.Icc l u, ‖b n‖ ≤ 1) →
    (∑ n ∈ Finset.Ico l u, ‖b (n+1) - b n‖) ≤ 1 →
    let E := fun (r v n : ℕ) => Complex.exp
      (((2 * Real.pi * n * ((a:ℝ)/q + β - (v:ℝ)/r) : ℝ) : ℂ) * Complex.I)
    (∑ r ∈ Finset.Icc 1 Q,
      (∑ v ∈ (Finset.range r).filter (fun v => v.Coprime r ∧ v*q ≠ a*r),
         ‖∑ n ∈ Finset.Icc l u, b n * E r v n‖) / (r.totient:ℝ))
      ≤ C * Q * (1 + Real.log Q)^2) := by
  refine ⟨1088, by norm_num, ?_⟩
  intro Q q a l u β b hQ hq hqQ ha hc hβ hl hb hv E
  exact Moving.estimate hQ hq hqQ ha hc hβ hl hb hv StepWindowTotientRatio.n_div_totient_le
