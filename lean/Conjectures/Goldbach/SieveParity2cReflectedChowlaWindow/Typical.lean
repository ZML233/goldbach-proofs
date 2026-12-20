import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Bounds
import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Progressions

/- Insert a stable restriction into either convolution and truncate the
coefficients before applying the uniform Type I and Type II estimates. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ReflectedWindow

open Filter
variable {H k n X : ℕ} {P : ℕ → Prop} {z R A E : ℝ}

def clip (P : ℕ → Prop) (k : ℕ) (R : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if P n ∧ (tauK k n : ℝ) ≤ R then f n else 0

lemma clip_abs (P : ℕ → Prop) (k : ℕ) (R : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    |clip P k R f n| ≤ |f n| := by
  unfold clip
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

lemma clip_bound (hR : 0 ≤ R) (P : ℕ → Prop) {f : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ (tauK k n : ℝ)) (n : ℕ) : |clip P k R f n| ≤ R := by
  unfold clip
  split
  · rename_i h
    exact (hf _).trans h.2
  · simpa using hR

lemma clip_of_zero (P : ℕ → Prop) (k : ℕ) (R : ℝ) {f : ℕ → ℝ} (hf : f n = 0) :
    clip P k R f n = 0 := by simp [clip,hf]

def mask (P : ℕ → Prop) (f : ℕ → ℝ) (n : ℕ) := if P n then f n else 0

lemma mask_abs (P : ℕ → Prop) (f : ℕ → ℝ) (n : ℕ) : |mask P f n| ≤ |f n| := by
  unfold mask
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

lemma conv_clip (hk : 1 ≤ k) (hp : Stable z P) (hn : 0 < n)
    (ht : (tauK k n : ℝ) ≤ R) {f : ℕ → ℝ} (g : ℕ → ℝ)
    (hs : ∀ m, 0 < m → f m ≠ 0 → Rough z m) :
    conv f (clip P k R g) n = mask P (conv f g) n := by
  unfold conv mask
  by_cases h : P n
  · rw [ite_eq_left h]
    refine sum_congr rfl fun d hd => ?_
    by_cases hf : f d = 0
    · simp [hf]
    have hdv := Nat.dvd_of_mem_divisors hd
    have hq := hp d (n/d) (Nat.pos_of_mem_divisors hd) (hs d (Nat.pos_of_mem_divisors hd) hf)
    rw [Nat.mul_div_cancel' hdv] at hq
    have hh := (Nat.cast_le (α := ℝ) |>.mpr
      (tauK_le_of_dvd hk (Nat.div_dvd_of_dvd hdv) hn)).trans ht
    rw [clip,ite_eq_left (And.intro (hq.mp h) hh)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun d hd => ?_
    by_cases hf : f d = 0
    · simp [hf]
    have hq := hp d (n/d) (Nat.pos_of_mem_divisors hd) (hs d (Nat.pos_of_mem_divisors hd) hf)
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at hq
    rw [clip,ite_eq_right (fun ha => h (hq.mpr ha.1)),mul_zero]

abbrev smallV (H : ℕ) (E : ℝ) (P : ℕ → Prop) (b : Bool) :=
  clip P 2 (logN H ^ E) (smallCoeff (thick H) (baseW H ^ 2) b)

abbrev bigV (H : ℕ) (E : ℝ) (P : ℕ → Prop) (b : Bool) :=
  clip P 2 (logN H ^ E) (bigCoeff (thick H) (baseW H ^ 2) b)

abbrev farMu (H : ℕ) := far (baseW H ^ 2) (roughMu (thick H))

def typeOne (H : ℕ) (E : ℝ) (P : ℕ → Prop) (b : Bool) :=
  conv (smallV H E P b) (roughOne (thick H))

def typeTwo (H : ℕ) (E : ℝ) (P : ℕ → Prop) (b : Bool) :=
  conv (farMu H) (bigV H E P b)

lemma smallV_bound (hH : 4 ≤ H) (E : ℝ) (P : ℕ → Prop) (b : Bool) (d : ℕ) :
    |smallV H E P b d| ≤ logN H ^ E :=
  clip_bound (Real.rpow_pos_of_pos (logN_pos hH) E).le P
    (fun u => by rw [tauK_two]; exact smallCoeff_abs _ _ _ _) d

lemma bigV_bound (hH : 4 ≤ H) (E : ℝ) (P : ℕ → Prop) (b : Bool) (d : ℕ) :
    |bigV H E P b d| ≤ logN H ^ E :=
  clip_bound (Real.rpow_pos_of_pos (logN_pos hH) E).le P
    (fun u => by rw [tauK_two]; exact bigCoeff_abs _ _ _ _) d

lemma typeOne_tau (H : ℕ) (E : ℝ) (P : ℕ → Prop) (b : Bool) (n : ℕ) :
    |typeOne H E P b n| ≤ (tauK 3 n : ℝ) := by
  refine conv_tau (i := 2) (j := 1) ?_ ?_ n
  · intro v _
    rw [tauK_two]
    exact (clip_abs _ _ _ _ _).trans (smallCoeff_abs _ _ _ _)
  · exact fun _ hv => (roughOne_abs _ _).trans (one_le_tau le_rfl hv)

lemma typeTwo_tau (H : ℕ) (E : ℝ) (P : ℕ → Prop) (b : Bool) (n : ℕ) :
    |typeTwo H E P b n| ≤ (tauK 3 n : ℝ) := by
  refine conv_tau (i := 1) (j := 2) ?_ ?_ n
  · intro v hv
    refine le_trans ?_ (one_le_tau le_rfl hv)
    unfold farMu far
    split
    · exact roughMu_abs _ _
    · simp
  · intro v _
    rw [tauK_two]
    exact (clip_abs _ _ _ _ _).trans (bigCoeff_abs _ _ _ _)

lemma vaughan_good (b : Bool) (hp : Stable (thick H) P) (hn : 0 < n) (hg : Good H E n) :
    mask P (parity b) n = typeTwo H E P b n - typeOne H E P b n := by
  obtain ⟨hw,hs,hq,ht⟩ := hg
  have h1 : baseW H ^ 2 * baseW H < n := by rwa [← pow_succ]
  have h2 : baseW H ^ 2 < n := by
    by_cases he : baseW H = 0
    · simpa [he] using hn
    · exact (pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.mpr he) (by decide : 2 ≤ 3)).trans_lt hw
  have hv := vaughan (thick H) (baseW H^2) b hn
  rw [cut,ite_eq_right (not_le.mpr h2),small_term_zero b hn h1 hs hq,sub_zero,sub_zero] at hv
  rw [typeTwo,typeOne,conv_comm (smallV _ _ _ _)]
  unfold bigV smallV
  rw [conv_clip (by decide) hp hn ht _ (f := farMu H) ?_,
      conv_clip (by decide) hp hn ht _ (f := roughOne (thick H)) ?_]
  · unfold mask farMu
    rw [hv,conv_comm (roughOne (thick H)) (smallCoeff _ _ _)]
    split <;> ring
  · intro m _ h
    by_contra hr
    exact h (ite_eq_right hr)
  · intro m _ h
    by_contra hr
    exact h (by simp [farMu,far,roughMu,hr])

def residual (H : ℕ) (E : ℝ) (P : ℕ → Prop) (b : Bool) (n : ℕ) :=
  mask P (parity b) n - (typeTwo H E P b n - typeOne H E P b n)

lemma residual_tau (H : ℕ) (E : ℝ) (P : ℕ → Prop) (b : Bool) (hn : 0 < n) :
    |residual H E P b n| ≤ 3 * (tauK 3 n : ℝ) := by
  have ht := ((mask_abs P (parity b) n).trans (parity_abs _ _)).trans
    (one_le_tau (by decide : 1 ≤ 3) hn)
  refine (abs_sub _ _).trans ((add_le_add ht ((abs_sub _ _).trans
    (add_le_add (typeTwo_tau H E P b n) (typeOne_tau H E P b n)))).trans_eq ?_)
  ring

def vExp (k : ℕ) (A : ℝ) : ℝ := sparseExp (81+k^4) A + 4

lemma vExp_pos (k : ℕ) (hA : 0 < A) : 0 < vExp k A := by
  unfold vExp sparseExp
  positivity

lemma residual_bound (hk : 1 ≤ k) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ P : ℕ → Prop, Stable (thick H) P →
      ∀ (b : Bool) (g : ℕ → ℝ), (∀ n, |g n| ≤ (tauK k n : ℝ)) →
      ∀ S ⊆ Ioo 0 H, |∑ n ∈ S, residual H (vExp k A) P b n * g (H-n)| ≤
        6 * saved H A := by
  filter_upwards [eventually_ge_atTop 4, logN_large 2, good_complement (sparseExp (81+k^4) A)
    (by unfold sparseExp; positivity)] with H hH hL h
  intro P hp b g hg S hs
  let E := vExp k A
  let T := (Ioo 0 H).filter (fun n => ¬ Good H E n)
  have hcard := sparse_reflected (A := A) (S := T) hH hk hL (filter_subset _ _) h
  have he : ∑ n ∈ S, residual H E P b n * g (H-n) =
      ∑ n ∈ S ∩ T, residual H E P b n * g (H-n) := by
    symm
    refine sum_subset inter_subset_left fun n hn hn' => ?_
    have hgood : Good H E n := by
      by_contra hbad
      exact hn' (mem_inter.mpr ⟨hn,mem_filter.mpr ⟨hs hn,hbad⟩⟩)
    rw [residual,vaughan_good b hp (mem_Ioo.mp (hs hn)).1 hgood,sub_self,zero_mul]
  change |∑ n ∈ S, residual H E P b n * g (H-n)| ≤ _
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S ∩ T, 3 * ((tauK 3 n : ℝ) * (tauK k (H-n) : ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul,← mul_assoc]
      have hn0 := (mem_Ioo.mp (hs (mem_inter.mp hn).1)).1
      exact mul_le_mul (residual_tau _ _ _ _ hn0) (hg _) (abs_nonneg _) (by positivity)
    _ ≤ 3 * (2 * saved H A) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)).trans hcard)
        (by norm_num)
    _ = _ := by ring

end ReflectedWindow

/- The parity progression estimate follows by summing the Möbius bound
over square divisors. The positive exponent surplus makes this sum convergent. -/
namespace ReflectedWindow

variable {H X d n : ℕ}

def squareIndices (b : Bool) (H : ℕ) :=
  (Icc 1 H).filter fun d => d^2 ≤ H ∧ (b = true ∨ d = 1)

lemma parity_expand (b : Bool) (hn : 1 ≤ n) (hH : n ≤ H) :
    parity b n = ∑ d ∈ (squareIndices b H).filter (fun d => d^2 ∣ n),
      (ArithmeticFunction.moebius (n/d^2) : ℝ) := by
  cases b
  · have h : (squareIndices false H).filter (fun d => d^2 ∣ n) = {1} := by
      ext d
      rw [mem_filter,squareIndices,mem_filter,mem_singleton]
      constructor
      · rintro ⟨⟨_,_,hd⟩,_⟩
        simpa using hd
      · rintro rfl
        simp [hn.trans hH]
    simp [parity,h]
  · have h : (squareIndices true H).filter (fun d => d^2 ∣ n) =
        n.divisors.filter (fun d => d^2 ∣ n) := by
      ext d
      rw [mem_filter,mem_filter]
      refine and_congr_left fun hd => ?_
      have hdv := (dvd_pow_self d two_ne_zero).trans hd
      have hm := Nat.mem_divisors.mpr ⟨hdv,by omega⟩
      exact iff_of_true (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,
        (Nat.le_of_dvd hn hdv).trans hH⟩,(Nat.le_of_dvd hn hd).trans hH,Or.inl rfl⟩) hm
    simp only [parity,ite_true,h,ChowlaLiouvilleTypeI.liouville_eq_moebius_sq_sum,Int.cast_sum]

lemma parity_progression (b : Bool) (M a : ℕ) (hX : X ≤ H) :
    ∑ n ∈ (Icc 1 X).filter (fun n => n % M = a % M), parity b n =
    ∑ d ∈ squareIndices b H,
      ∑ v ∈ (Icc 1 (X/d^2)).filter (fun v => (d^2*v) % M = a % M),
        (ArithmeticFunction.moebius v : ℝ) := by
  let T := (Icc 1 X).filter (fun n => n % M = a % M)
  calc
    _ = ∑ n ∈ T, ∑ d ∈ (squareIndices b H).filter (fun d => d^2 ∣ n),
        (ArithmeticFunction.moebius (n/d^2) : ℝ) := by
      refine sum_congr rfl fun n hn => ?_
      have h := mem_Icc.mp (mem_filter.mp hn).1
      exact parity_expand b h.1 (h.2.trans hX)
    _ = _ := by
      simp_rw [sum_filter (s := squareIndices b H)]
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      have hdp := pow_pos hd0 2
      rw [← sum_filter]
      symm
      refine sum_bij (fun v _ => d^2*v) ?_ ?_ ?_ ?_
      · intro v hv
        obtain ⟨hv,he⟩ := mem_filter.mp hv
        obtain ⟨hv0,hv1⟩ := mem_Icc.mp hv
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hdp hv0,?_⟩,he⟩,
          dvd_mul_right _ _⟩
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hdp).mp hv1
      · intro v _ w _ he
        exact Nat.eq_of_mul_eq_mul_left hdp he
      · intro n hn
        obtain ⟨hn,hdv⟩ := mem_filter.mp hn
        obtain ⟨hn,he⟩ := mem_filter.mp hn
        obtain ⟨h0,h1⟩ := mem_Icc.mp hn
        exact ⟨n/d^2,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h0 hdv) hdp,
          Nat.div_le_div_right h1⟩,by rwa [Nat.mul_div_cancel' hdv]⟩,Nat.mul_div_cancel' hdv⟩
      · intro v _
        rw [Nat.mul_div_cancel_left _ hdp]

abbrev apPower : ℝ := 77 / 100
abbrev modPower : ℝ := 2 / 1000

lemma ap_mu_linear (hGRH : GoldbachQuasiRh.q7f (1 / 2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H X M a D : ℕ), 1 ≤ H → X ≤ H → 1 ≤ M →
      |∑ v ∈ (Icc 1 X).filter (fun v => (D*v) % M = a % M), (ArithmeticFunction.moebius v : ℝ)| ≤
        C * (M : ℝ) ^ modPower * ((H : ℝ)+1) ^ apPower := by
  obtain ⟨C,hC,hap⟩ := ap_initial_bound hGRH 1 le_rfl
  refine ⟨C,hC,?_⟩
  intro H X M a D hH hX hm
  let T := (Icc 1 X).filter fun v => (D*v) % M = a % M
  by_cases ht : T.Nonempty
  · obtain ⟨v,hv⟩ := ht
    let N := M / M.gcd D
    have hd : N ∣ M := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hN := Nat.pos_of_dvd_of_pos hd hm
    have he : T = (Icc 1 X).filter (fun u => u % N = v % N) := by
      refine filter_congr fun u _ => ?_
      rw [← (mem_filter.mp hv).2,cancel_mod_mul _ _ _ _ hm]
    let B : Fin 1 → Finset ℕ := fun _ => Icc 1 H
    have hs : segment (Icc 1 H) := fun _ ha _ hb _ h₁ h₂ =>
      mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans h₁,h₂.trans (mem_Icc.mp hb).2⟩
    have hb := hap H X N v hH hX hN B (fun _ _ hn => (mem_Icc.mp hn).1)
      (fun _ => hs) (fun _ _ hn => (mem_Icc.mp hn).2)
    rw [← he] at hb
    have hw : ∀ n ∈ T, coeff B n = (ArithmeticFunction.moebius n : ℝ) := by
      intro n hn
      obtain ⟨h0,h1⟩ := mem_Icc.mp (mem_filter.mp hn).1
      rw [coeff_single,atom,ite_eq_left (show n ∈ B 0 from mem_Icc.mpr ⟨h0,h1.trans hX⟩)]
    rw [sum_congr rfl hw] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (zero_le_one.trans hC)) (by positivity))
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_of_dvd hm hd))
      (by norm_num)
  · change |∑ v ∈ T, (ArithmeticFunction.moebius v : ℝ)| ≤ _
    rw [not_nonempty_iff_eq_empty.mp ht,sum_empty,abs_zero]
    have := zero_lt_one.trans_le hC
    positivity

lemma ap_square_cost (hd : 0 < d) (hdH : d^2 ≤ H) :
    (((H/d^2 : ℕ) : ℝ)+1) ^ apPower ≤
      (2 : ℝ) ^ apPower * ((H : ℝ)+1) ^ apPower * (1 / (d : ℝ) ^ (2*apPower)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : ((H/d^2 : ℕ) : ℝ) ≤ (H : ℝ) / (d : ℝ)^2 := by
    rw [← Nat.cast_pow]; exact Nat.cast_div_le
  have hD : (d : ℝ)^2 ≤ (H : ℝ) := by exact_mod_cast hdH
  have h1 : ((H/d^2 : ℕ) : ℝ)+1 ≤ 2 * ((H : ℝ)+1) / (d : ℝ)^2 := by
    refine (add_le_add_left hle _).trans ?_
    rw [div_add_one (by positivity : (d : ℝ)^2 ≠ 0)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine (Real.rpow_le_rpow (by positivity) h1 (by unfold apPower; norm_num)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
    Real.rpow_mul hd0.le 2 apPower, Real.rpow_two, mul_one_div]

lemma parity_initial (hGRH : GoldbachQuasiRh.q7f (1 / 2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H X M a : ℕ), 1 ≤ H → X ≤ H → 1 ≤ M → ∀ b,
      |∑ n ∈ (Icc 1 X).filter (fun n => n % M = a % M), parity b n| ≤
        C * (M : ℝ) ^ modPower * ((H : ℝ)+1) ^ apPower := by
  obtain ⟨C,hC,hm⟩ := ap_mu_linear hGRH
  let f := fun d : ℕ => 1 / (d : ℝ) ^ (2*apPower)
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr (by unfold apPower; norm_num)
  let T := ∑' d, f d
  have ht : 0 ≤ T := tsum_nonneg fun d => by unfold f; positivity
  have hCp := zero_lt_one.trans_le hC
  refine ⟨C * 2 ^ apPower * T + 1,le_add_of_nonneg_left (by positivity),?_⟩
  intro H X M a hH hX hM b
  let g := C * (M : ℝ) ^ modPower * (2 ^ apPower * ((H : ℝ)+1) ^ apPower)
  have hg : 0 ≤ g := by unfold g; positivity
  rw [parity_progression _ _ _ hX]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ squareIndices b H, g * f d := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hD,_⟩ := mem_filter.mp hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hd' := Nat.div_pos hD (pow_pos hd0 2)
      have h := hm (H/d^2) (X/d^2) M a (d^2) hd' (Nat.div_le_div_right hX) hM
      exact (h.trans (mul_le_mul_of_nonneg_left (ap_square_cost hd0 hD) (by positivity))).trans_eq
        (by unfold g f; ring)
    _ ≤ g * T := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun d _ => by unfold f; positivity)) hg
    _ ≤ _ := by
      unfold g
      have hn : 0 ≤ (M : ℝ)^modPower * ((H : ℝ)+1)^apPower := by positivity
      linarith only [hn]

lemma ap_parity (hGRH : GoldbachQuasiRh.q7f (1 / 2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H : ℕ, 1 ≤ H → ∀ b : Bool,
      ∀ X ≤ H, APBound C H X (parity b) := by
  obtain ⟨C,hC,hap⟩ := parity_initial hGRH
  refine ⟨2*C,by linarith,?_⟩
  intro H hH b X hX M a hm
  let T := fun N => (Icc 1 N).filter fun n => n % M = a % M
  have hb (N) (hN : N ≤ H) := hap H N M a hH hN hm b
  rcases eq_or_ne X 0 with rfl|h0
  · simp; positivity
  have ht : T (H-X) ⊆ T (H-1) := filter_subset_filter _ (Icc_subset_Icc_right (by omega))
  have hset : (Ioo (H-X) H).filter (fun n => n % M = a % M) = T (H-1) \ T (H-X) := by
    ext n
    simp only [T,mem_sdiff,mem_filter,mem_Ioo,mem_Icc]
    omega
  rw [hset,eq_sub_of_add_eq (sum_sdiff ht (f := parity b))]
  exact (abs_sub _ _).trans ((add_le_add (hb (H-1) (by omega)) (hb (H-X) (by omega))).trans_eq
    (by unfold apPower modPower; ring))

end ReflectedWindow

/- Uniform initial interval estimates when the reflected weight hits enough blocks.
We choose the desired saving before the number of blocks is fixed. -/
namespace ReflectedWindow

open Filter
variable {H k K X : ℕ} {E ρ A B C : ℝ} {J : Finset ℕ} {g : ℕ → ℝ}

abbrev partSum (H X : ℕ) (ρ : ℝ) (J : Finset ℕ) (f g : ℕ → ℝ) :=
  ∑ n ∈ (Ioo 0 X).filter (fun n => patBlock ρ H J (H-n)), f n * g (H-n)

abbrev typSum (H X : ℕ) (ρ : ℝ) (K : ℕ) (f g : ℕ → ℝ) :=
  ∑ n ∈ (Ioo 0 X).filter (fun n => typBlock ρ K H (H-n)), f n * g (H-n)

lemma W_four (hH : 4 ≤ H) : baseW H ^ 4 < H := by
  have h1 : (1 : ℝ) < H := by exact_mod_cast (by omega : 1 < H)
  have hh : ((baseW H ^ 4 : ℕ) : ℝ) < (H : ℝ) := by
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _).trans_lt ?_
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (H : ℝ))]
    exact (Real.rpow_lt_rpow_of_exponent_lt h1
      (show 1/100 * ((4 : ℕ) : ℝ) < 1 by norm_num)).trans_eq (Real.rpow_one _)
  exact_mod_cast hh

lemma typeOne_sum (hH : 4 ≤ H) (hx : X ≤ H) (P : ℕ → Prop) (b : Bool) :
    partSum H X ρ J (typeOne H E P b) g =
      ∑ q ∈ Icc 1 (baseW H ^ 4), smallV H E P b q *
        ∑ h ∈ (Ioo 0 H).filter (fun h => q*h < X ∧ Rough (thick H) h ∧
          patBlock ρ H J (H-q*h)), g (H-q*h) := by
  unfold partSum typeOne
  rw [sum_conv_filter hx _ _ (fun n => g (H-n))]
  have hsub : Icc 1 (baseW H ^ 4) ⊆ Ioo 0 H := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
    exact mem_Ioo.mpr ⟨h₁,h₂.trans_lt (W_four hH)⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun q _ => ?_
    rw [mul_sum,sum_filter,sum_filter]
    refine sum_congr rfl fun h _ => ?_
    by_cases hr : Rough (thick H) h
    · simp [roughOne,hr]
    · simp [roughOne,hr]
  · intro q hq hq'
    have hlt : (baseW H ^ 2) ^ 2 < q := by
      rw [← pow_mul]
      exact lt_of_not_ge fun h => hq' (mem_Icc.mpr ⟨(mem_Ioo.mp hq).1,h⟩)
    have he : smallV H E P b q = 0 := clip_of_zero _ _ _ (smallCoeff_zero _ _ hlt)
    simp [he]

lemma typeTwo_sum (hH : 4 ≤ H) (hx : X ≤ H) (hj : J ∈ patterns ρ H K)
    (hb : SecondBound K H ρ E A C g) (P : ℕ → Prop) (b : Bool) :
    |partSum H X ρ J (typeTwo H E P b) g| ≤ C * saved H A := by
  have ht := hb X hx J hj (bigV H E P b) (bigV_bound hH E P b)
  unfold partSum typeTwo
  rw [sum_conv_filter hx _ _ (fun n => g (H-n)),← mul_div_assoc]
  refine le_trans (le_of_eq ?_) ht
  apply congrArg abs
  let U := baseW H ^ 2
  have hsub : (Ioo U H).filter (Rough (thick H)) ⊆ Ioo 0 H := by
    intro m hm
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp (mem_filter.mp hm).1
    exact mem_Ioo.mpr ⟨(Nat.zero_le _).trans_lt h₁,h₂⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm,hr⟩ := mem_filter.mp hm
    have hm' := (mem_Ioo.mp hm).1
    have hμ : farMu H m = (ArithmeticFunction.moebius m : ℝ) := by
      rw [farMu,far,ite_eq_left hm',roughMu,ite_eq_left hr]
    simp only [hμ]
    symm
    apply sum_subset
    · exact filter_subset_filter _ (Ioo_subset_Ioo (Nat.zero_le _) le_rfl)
    · intro r hr hr'
      obtain ⟨hr,hh⟩ := mem_filter.mp hr
      have hle : r ≤ U := le_of_not_gt fun h => hr' (mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨h,(mem_Ioo.mp hr).2⟩,hh⟩)
      have he : bigV H E P b r = 0 := clip_of_zero _ _ _ (bigCoeff_zero _ _ hle)
      rw [he,mul_zero,zero_mul]
  · intro m hm h'
    have he : farMu H m = 0 := by
      unfold farMu far roughMu
      split_ifs with h₁ h₂
      · exact (h' (mem_filter.mpr ⟨mem_Ioo.mpr ⟨h₁,(mem_Ioo.mp hm).2⟩,h₂⟩)).elim
      all_goals rfl
    simp [he]

lemma typeOne_bound (hC : 1 ≤ C) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hA : 0 < A) (hE : 0 < E) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℕ in atTop, ∀ X ≤ H, ∀ g : ℕ → ℝ,
      (∀ n, |g n| ≤ (tauK k n : ℝ)) → APBound C H X g →
      ∀ J ∈ patterns ρ H K, ∀ P : ℕ → Prop, ∀ b,
        |partSum H X ρ J (typeOne H E P b) g| ≤ D * saved H A := by
  obtain ⟨D,hD,H₀,h₀,h⟩ := reflected_typeI_bound C hC k K hk hK ρ (A+E)
    hρ hρ1 (by linarith)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop H₀] with H hH
  intro X hx g hg hap J hj P b
  have h4 := h₀.trans hH
  have hl := logN_pos h4
  have hpos := Real.rpow_pos_of_pos hl E
  let a := fun q => smallV H E P b q / (logN H ^ E)
  have ha (q) (_hq : q ∈ Icc 1 (baseW H ^ 4)) : |a q| ≤ logN H := by
    unfold a
    rw [abs_div,abs_of_pos hpos]
    exact ((div_le_one hpos).mpr (smallV_bound h4 E P b q)).trans (one_lt_log_of_four_le h4).le
  have hb := h H X hH hx g hg hap J hj a ha
  rw [typeOne_sum h4 hx]
  have hm := mul_le_mul_of_nonneg_left hb hpos.le
  rw [← abs_of_pos hpos,← abs_mul] at hm
  refine le_trans (le_of_eq ?_) (hm.trans_eq ?_)
  · apply congrArg abs
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_assoc,show logN H ^ E * a q = smallV H E P b q from
      mul_div_cancel₀ _ hpos.ne']
  · rw [abs_of_pos hpos, mul_div_assoc D, mul_left_comm]
    exact congrArg (D * ·) (scale_save h4 A E)

def patConst (K : ℕ) := (((3*K).factorial : ℝ) + 1)

lemma patConst_pos (K : ℕ) : 0 < patConst K := by unfold patConst; positivity

lemma typical_of_parts {f : ℕ → ℝ} (hH : 4 ≤ H) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hb : ∀ J ∈ patterns ρ H K, |partSum H X ρ J f g| ≤ C * saved H (A+1)) :
    |typSum H X ρ K f g| ≤ (patConst K * C) * saved H A := by
  unfold typSum
  rw [sum_patterns]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_powersetCard_B_le hH hρ hρ1 (3*K))
    (mul_nonneg hC (saved_nonneg hH _))).trans_eq ?_
  have hs := scale_save hH A 1
  rw [Real.rpow_one] at hs
  change patConst K * logN H * _ = _
  rw [← hs]
  ring

lemma typical_bound (hC : 1 ≤ C) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hA : 0 < A) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℕ in atTop, ∀ X ≤ H, ∀ g : ℕ → ℝ,
      (∀ n, |g n| ≤ (tauK k n : ℝ)) → APBound C H X g →
      SecondBound K H ρ (vExp k A) (A+1) B g →
      ∀ P : ℕ → Prop, Stable (thick H) P → ∀ b,
        |typSum H X ρ K (mask P (parity b)) g| ≤ D * saved H A := by
  obtain ⟨D,hD,h⟩ := typeOne_bound hC hk hK hρ hρ1
    (show 0 < A+1 by linarith) (vExp_pos k hA)
  refine ⟨6 + (patConst K * B + patConst K * D),by have := patConst_pos K; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4,h,residual_bound hk A hA] with H hH h₁ hres
  intro X hx g hg hap h₂ P hp b
  let S := (Ioo 0 X).filter (fun n => typBlock ρ K H (H-n))
  let E := vExp k A
  have he : typSum H X ρ K (mask P (parity b)) g =
      (∑ n ∈ S, residual H E P b n * g (H-n)) +
      (typSum H X ρ K (typeTwo H E P b) g - typSum H X ρ K (typeOne H E P b) g) := by
    unfold typSum
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold residual
    ring
  have hs : S ⊆ Ioo 0 H := (filter_subset _ _).trans (Ioo_subset_Ioo le_rfl hx)
  have hmain := typical_of_parts (A := A) (K := K) (X := X) hH hρ hρ1 hB.le
    (fun _ hj => typeTwo_sum hH hx hj h₂ P b)
  have herr := typical_of_parts (A := A) (K := K) (X := X) hH hρ hρ1 hD.le
    (fun _ hj => h₁ X hx g hg hap _ hj P b)
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (hres P hp b g hg S hs)
    ((abs_sub _ _).trans (add_le_add hmain herr))).trans_eq (by ring))

end ReflectedWindow
