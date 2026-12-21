import Mathlib

import Conjectures.Goldbach.VinogradovPolylogMinorSaving

namespace RoughExceptions
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
open Real
open scoped ComplexConjugate

open OAI.Problem337.VaughanBilinear

def Cfac (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def c := ∏' p, Cfac p
def S := fun N : ℕ => 2*c*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
def Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
def e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
def Q := fun X : ℕ => ⌊(Real.log (X:ℝ))^500⌋₊
def rank := fun n : ℕ => n.primeFactorsList.length
def W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
def J := fun m : ℕ =>
      let x := Real.log (m.minFac:ℝ) / Real.log (m:ℝ)
      (0.2*min (x/0.249) 1 + 1.6*x)^2
def big := fun n : ℕ => n ≤ (n.primeFactors.sup id)^2
def f := fun i n : ℕ =>
      if i = 3 then (if rank n = 2 then J n else 0)
      else if ((i = 0 ∧ rank n = 2) ∨
        (rank n = 3 ∧ ((i = 1 ∧ big n) ∨ (i = 2 ∧ ¬big n)))) then W n else 0
def A (X : ℕ) := (Finset.Icc 2 (2*X)).filter (fun n : ℕ =>
        Squarefree n ∧ (n:ℝ)^(0.000001:ℝ) ≤ (n.minFac:ℝ))
def F := fun (i X : ℕ) (t : ℝ) => ∑ n ∈ A X, (f i n:ℂ) * e (n*t)
def major := fun (X : ℕ) (t : ℝ) =>
      ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ (Q X:ℝ)/X
def minor (X : ℕ) := {t : ℝ | t ∈ Set.Icc 0 1 ∧ ¬major X t}
def I := fun i X N : ℕ =>
      ∫ t in minor X,
        (F i X t * F 3 X t * e (-(N:ℝ)*t)).re

def v (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)^2

lemma v_nonneg (p : ℕ) : 0 ≤ v p := by unfold v; positivity

lemma v_sum : Summable v := by
  rw [← summable_nat_add_iff 1]
  simp [v]

lemma Cfac_pos (p : ℕ) : 0 < Cfac p := by
  unfold Cfac
  split
  · rename_i h
    have hp : 2 < (p:ℝ) := by exact_mod_cast h.2
    exact sub_pos.mpr ((div_lt_one (pow_pos (by linarith : 0 < (p:ℝ)-1) _)).mpr
      (by nlinarith))
  · norm_num

lemma Cfac_prod : HasProd Cfac c ∧ 0 < c := by
  let f := fun p => Cfac p - 1
  have hs : Summable (fun p => ‖f p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ v_sum
    intro p
    change ‖(if p.Prime ∧ 2 < p then 1-v p else 1) - 1‖ ≤ v p
    split <;> simp [abs_of_nonneg (v_nonneg p),v_nonneg p]
  have he : Cfac = fun p => 1 + f p := by ext p; simp [f]
  have hm : Multipliable Cfac := he.symm ▸ multipliable_one_add_of_summable hs
  refine ⟨hm.hasProd,lt_of_le_of_ne (tprod_nonneg (fun p => (Cfac_pos p).le)) ?_⟩
  symm
  rw [c,he]
  exact tprod_one_add_ne_zero_of_summable (fun p => by simpa [f] using (Cfac_pos p).ne') hs



lemma Spos (N : ℕ) : 0 < S N := by
  unfold S
  refine mul_pos (mul_pos (by norm_num) Cfac_prod.2) (prod_pos fun p hp => ?_)
  have he : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

lemma Ynn (N : ℕ) : 0 ≤ Y N := div_nonneg
  (mul_nonneg (Spos N).le (Nat.cast_nonneg _)) (sq_nonneg _)


variable {m n p q X N P H k i j : ℕ} {θ : ℝ}

def μ (d : ℕ) := (ArithmeticFunction.moebius d:ℝ)

lemma divisor_size (hs : Squarefree m) : m.divisors.card = 2^(rank m) := by
  have h : m.primeFactors.card = rank m := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)]
    rfl
  rw [Nat.card_divisors hs.ne_zero, ← h, ← prod_const]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hp,hp',-⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hs hp hp']

lemma μabs (d : ℕ) : |μ d| ≤ 1 := by
  unfold μ
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

lemma divsum (m : ℕ) {f : ℕ → ℝ} {t : ℝ} (h : ∀ d ∈ m.divisors, |f d| ≤ t) :
    |∑ d ∈ m.divisors, μ d * f d| ≤ (m.divisors.card:ℝ)*t := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun d hd => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (μabs d)).trans (h d hd)

lemma W_le (hs : Squarefree m) (hk : rank m = 2 ∨ rank m = 3) : W m ≤ 8 := by
  have h (d : ℕ) (_ : d ∈ m.divisors) :
      |(max (1-2*log d/log m) 0)^2| ≤ 1 := by
    have e := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (log_natCast_nonneg d))
      (log_natCast_nonneg m)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (le_max_right _ _) (max_le (sub_le_self _ e) zero_le_one)
  unfold W
  refine max_le ((le_abs_self _).trans ((divsum m h).trans ?_)) (by norm_num)
  rw [divisor_size hs]
  rcases hk with h | h <;> rw [h] <;> norm_num

lemma W_nn (m : ℕ) : 0 ≤ W m := le_max_right _ _

set_option maxHeartbeats 1650000 in
lemma factors (hs : Squarefree m) (hk : rank m = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = p*q ∧ m.minFac = p := by
  obtain ⟨p,q,h⟩ := List.length_eq_two.mp (show m.primeFactorsList.length = 2 from hk)
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
  have hu := (Nat.primeFactorsList_sorted m).pairwise
  have hv := (Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs
  simp [h] at hu hv
  have hm : m = p*q := by simpa [h] using (Nat.prod_primeFactorsList hs.ne_zero).symm
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hqm : q < m := hm.symm ▸ (by nlinarith : q < p*q)
  refine ⟨p,q,hp,hq,by omega,hm,?_⟩
  · have hi := (Nat.mem_primeFactorsList hs.ne_zero).mpr
      ⟨Nat.minFac_prime (show m ≠ 1 by omega),Nat.minFac_dvd m⟩
    have hj := Nat.minFac_le_of_dvd hp.two_le (show p ∣ m by rw [hm]; exact dvd_mul_right _ _)
    simp [h] at hi
    omega


/- Abel summation permits genuinely moving cutoffs, without rounding the roughness
   or the logarithmic weights to a grid. The geometric sums and Schur inequality
   used below are from OAI.Problem337 in VinogradovPolylogMinorSaving. -/
set_option maxHeartbeats 1650000 in
lemma norm_sum_antitone (w : ℕ → ℝ) (f : ℕ → ℂ) (hw : Antitone w) (hn : ∀ j, 0 ≤ w j)
    {C : ℝ} (hf : ∀ k ≤ N, ‖∑ j ∈ range k, f j‖ ≤ C) :
    ‖∑ j ∈ range N, (w j : ℂ) * f j‖ ≤ w 0 * C := by
  simp_rw [← Complex.real_smul]
  rw [sum_range_by_parts]
  refine (norm_sub_le ..).trans ?_
  have h₁ : ‖w (N-1) • ∑ j ∈ range N, f j‖ ≤ w (N-1) * C := by
    rw [norm_smul,Real.norm_of_nonneg (hn _)]
    exact mul_le_mul_of_nonneg_left (hf _ le_rfl) (hn _)
  refine (add_le_add h₁ (norm_sum_le _ _)).trans ?_
  calc
    _ ≤ w (N-1) * C + ∑ j ∈ range (N-1), (w j - w (j+1)) * C := by
      gcongr with j hj
      have hj' := mem_range.mp hj
      rw [norm_smul,Real.norm_of_nonpos (sub_nonpos.mpr (hw (Nat.le_succ j))),neg_sub]
      exact mul_le_mul_of_nonneg_left (hf _ (by omega)) (sub_nonneg.mpr (hw (Nat.le_succ j)))
    _ = _ := by rw [← sum_mul,sum_range_sub']; ring

set_option maxHeartbeats 1650000 in
lemma norm_sum_tail (w : ℕ → ℝ) (hw : Antitone w) (hn : ∀ j, 0 ≤ w j)
    {D : ℝ} (hb : w 0 ≤ D) (H L : ℕ) (t : ℝ) :
    ‖∑ j ∈ range H, if L < j then (w j : ℂ) * phase (t*j) else 0‖ ≤
      2 * D * geometricBound H t := by
  let f := fun j : ℕ => (w j : ℂ) * phase (t*j)
  have hi (k : ℕ) (hk : k ≤ H) : ‖∑ j ∈ range k, f j‖ ≤ D * geometricBound H t := by
    have hgeo (l : ℕ) (hl : l ≤ k) :=
      (phase_sum_le_geometricBound t l).trans
        (OAI.Problem337.HyperbolaCorrelation.geometricBound_mono (hl.trans hk) t)
    have hpos := (norm_nonneg _).trans (hgeo 0 (by omega))
    exact (norm_sum_antitone w _ hw hn hgeo).trans (mul_le_mul_of_nonneg_right hb hpos)
  have eq : (∑ j ∈ range H, if L < j then f j else 0) =
      (∑ j ∈ range H, f j) - ∑ j ∈ range (min H (L+1)), f j := by
    have hr : (range H).filter (fun j => ¬L < j) = range (min H (L+1)) := by
      ext j; simp
    rw [← sum_filter,← hr,eq_sub_iff_add_eq,sum_filter_add_sum_filter_not]
  change ‖∑ j ∈ range H, if L < j then f j else 0‖ ≤ _
  rw [eq]
  exact (norm_sub_le ..).trans ((add_le_add (hi _ le_rfl)
    (hi _ (min_le_left _ _))).trans_eq (by ring))

def column (θ : ℝ) (w : ℕ → ℕ → ℝ) (lo : ℕ → ℕ) (m p : ℕ) : ℂ :=
  if lo p < m then (w p m:ℂ) * phase (θ*p*m) else 0

set_option maxHeartbeats 1650000 in
/-- A Type II inequality with arbitrary lower cutoffs and a different decreasing
weight on every column. Upper cutoffs can be absorbed in the weight. -/
theorem antitone_typeII (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ)) (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2)
    (H P : ℕ) (T : Finset ℕ) (ht : T ⊆ range P)
    (u b : ℕ → ℂ) (w : ℕ → ℕ → ℝ) (lo : ℕ → ℕ) (D : ℝ)
    (hw : ∀ p ∈ T, Antitone (w p)) (hn : ∀ p ∈ T, ∀ j, 0 ≤ w p j)
    (hb : ∀ p ∈ T, w p 0 ≤ D) :
    ‖∑ m ∈ range H, u m * ∑ p ∈ T, b p * column θ w lo m p‖ ^ 2 ≤
    (∑ m ∈ range H, ‖u m‖^2) *
      (2 * D^2 * ((2*(P:ℝ)/q + 1)*(2*(H:ℝ) + 4*(q:ℝ)*(1 + log (2*(q:ℝ)))))) *
      (∑ p ∈ T, ‖b p‖^2) := by
  refine norm_bilinear_sq_le_energy _ _ _ _ _ _ ?_
  intro p hp
  have hsum := sum_geometricBound_difference_le θ a q hq hcop happrox H T
    (fun k => (k:ℤ)) 0 P (by
      intro k hk
      have h := mem_range.mp (ht hk)
      simp [h]) (by intro k _ j _ h; change (k:ℤ) = j at h; exact_mod_cast h) p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*D^2))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hm : Antitone (fun j => w p j * w r j) := fun i j h =>
    mul_le_mul (hw p hp h) (hw r hr h) (hn _ hr _) (hn _ hp _)
  have hd : w p 0 * w r 0 ≤ D^2 := by
    rw [sq]
    exact mul_le_mul (hb p hp) (hb r hr) (hn _ hr _) ((hn _ hp _).trans (hb p hp))
  refine le_trans (le_of_eq ?_) (norm_sum_tail _ hm
    (fun j => mul_nonneg (hn _ hp j) (hn _ hr j)) hd H (max (lo p) (lo r))
    (θ * (((p:ℤ)-r:ℤ):ℝ)))
  congr 1
  refine sum_congr rfl fun m _ => ?_
  unfold column
  simp only [max_lt_iff]
  by_cases h : lo p < m <;> by_cases h' : lo r < m <;> simp only [h,h', and_self,
    ↓reduceIte, false_and, and_false,map_zero,zero_mul,mul_zero]
  rw [map_mul,Complex.conj_ofReal, mul_mul_mul_comm,phase_mul_conj,Complex.ofReal_mul]
  push_cast
  ring_nf

def ratio (p q : ℕ) := log p / (log p + log q)
def val (x : ℝ) := (0.2 * min (x / 0.249) 1 + 1.6*x)^2
def window (X p q : ℕ) : Prop := p*q ≤ 2*X ∧ ((p*q:ℕ):ℝ)^(0.000001:ℝ) ≤ p
def w (X p q : ℕ) := if window X p q then val (ratio p q) else 0

lemma ratio_prop (hp : 2 ≤ p) : Antitone (ratio p) ∧ ∀ q, ratio p q ∈ Set.Icc (0:ℝ) 1 := by
  have h := log_pos (by exact_mod_cast hp : (1:ℝ) < p)
  constructor
  · intro i j hij
    have h' := log_natCast_nonneg i
    refine div_le_div_of_nonneg_left h.le (by positivity) (add_le_add_right ?_ _)
    rcases i.eq_zero_or_pos with h0|h0
    · simpa [h0] using log_natCast_nonneg j
    exact log_le_log (by positivity) (by exact_mod_cast hij)
  · intro q
    have h' := log_natCast_nonneg q
    unfold ratio
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

lemma val_le {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : val x ≤ 4 := by
  have h := hx.1
  refine (pow_le_pow_left₀ (by positivity) (show 0.2 * min (x / 0.249) 1 + 1.6*x ≤ 2 by
    linarith [hx.2,min_le_right (x/0.249) 1]) 2).trans_eq (by norm_num)

lemma w_nonneg (X p q : ℕ) : 0 ≤ w X p q := by unfold w val; split <;> positivity
lemma w_bound (X : ℕ) (hp : 2 ≤ p) (q : ℕ) : w X p q ≤ 4 := by
  unfold w
  split
  · exact val_le ((ratio_prop hp).2 q)
  · norm_num

lemma w_decr (X : ℕ) (hp : 2 ≤ p) : Antitone (w X p) := by
  intro i j hij
  by_cases h : window X p j
  · have hu : p*i ≤ p*j := Nat.mul_le_mul_left _ hij
    have h' : window X p i := ⟨hu.trans h.1,
      (rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num : (0:ℝ) ≤ 0.000001)).trans h.2⟩
    have hm := (ratio_prop hp).1 hij
    have hp' := ((ratio_prop hp).2 j).1
    rw [w,w,ite_eq_left h,ite_eq_left h']
    unfold val
    gcongr
  · rw [w, ite_eq_right h]
    exact w_nonneg _ _ _

set_option maxHeartbeats 1650000 in
lemma pair_data (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Squarefree (p*q) ∧ rank (p*q) = 2 ∧ (p*q).minFac = p := by
  have hp' := hp.one_lt
  have hq' := hq.one_lt
  have hn : 1 < p*q := by nlinarith
  have h := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at h
  have hs : Squarefree (p*q) :=
    (Nat.squarefree_iff_nodup_primeFactorsList (by omega : p*q ≠ 0)).mpr
      (h.nodup_iff.mpr (by simp [hlt.ne]))
  refine ⟨hs,h.length_eq,?_⟩
  have hi := (Nat.mem_primeFactorsList (by omega : p*q ≠ 0)).mpr
    ⟨Nat.minFac_prime hn.ne',Nat.minFac_dvd _⟩
  have hu := h.mem_iff.mp hi
  simp at hu
  have hj := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  omega

lemma J_pair (hp : 0 < p) (hq : 0 < q) (h : (p*q).minFac = p) :
    J (p*q) = val (ratio p q) := by
  unfold J val ratio
  rw [h,Nat.cast_mul,log_mul (by positivity) (by positivity)]

def fine (X p : ℕ) : Prop := 2*(log X)^40 ≤ p
def semis (X : ℕ) := (A X).filter fun n => rank n = 2
def level (n : ℕ) := Nat.log 2 n.minFac
def target (X : ℕ) := (semis X).filter (fun n => fine X n.minFac)
def block (X k : ℕ) := (target X).filter fun n => level n = k
def pool (X k : ℕ) := (range (2*2^k)).filter (fun p => p.Prime ∧ 2^k ≤ p ∧ fine X p)
def rows (X k : ℕ) := 2*X / 2^k + 1
def cells (X k : ℕ) := (range (rows X k) ×ˢ pool X k).filter (fun r =>
  r.1.Prime ∧ r.2 < r.1 ∧ window X r.2 r.1)
def term (θ : ℝ) (n : ℕ) := (J n:ℂ) * e (n*θ)
def primeMask (q : ℕ) : ℂ := if q.Prime then 1 else 0

lemma ee (x : ℝ) : e x = phase x := (Real.fourierChar_apply x).symm
lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by rw [ee,norm_phase]

lemma right_sum (X : ℕ) (θ : ℝ) : F 3 X θ = ∑ n ∈ semis X, term θ n := by
  unfold semis F f term
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : rank n = 2 <;> simp [h]

lemma in_cell {z : ℕ × ℕ} (hz : z ∈ cells X k) :
    z.2*z.1 ∈ block X k ∧ (z.2*z.1).minFac = z.2 := by
  obtain ⟨h,hq,lt,hw⟩ := mem_filter.mp hz
  obtain ⟨hh,hp,hlo,hf⟩ := mem_filter.mp (mem_product.mp h).2
  obtain ⟨hs,hr,hm⟩ := pair_data hp hq lt
  have hh' := mem_range.mp hh
  have he : Nat.log 2 z.2 = k := (Nat.log_eq_iff (.inr ⟨by decide,hp.ne_zero⟩)).mpr
    ⟨hlo,by rw [pow_succ,mul_comm]; exact hh'⟩
  have hpq : 2 ≤ z.2*z.1 := hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hpq,hw.1⟩,hs,?_⟩,hr⟩,?_⟩,?_⟩,hm⟩
  · rw [hm]; exact hw.2
  · rw [hm]; exact hf
  · unfold level; rw [hm,he]

set_option maxHeartbeats 1650000 in
lemma from_cell (hn : n ∈ block X k) : ∃ z ∈ cells X k, z.2 * z.1 = n := by
  obtain ⟨hn,hl⟩ := mem_filter.mp hn
  obtain ⟨hn,hf⟩ := mem_filter.mp hn
  obtain ⟨hn,hr⟩ := mem_filter.mp hn
  obtain ⟨hi,hs,hw⟩ := mem_filter.mp hn
  obtain ⟨p,q,hp,hq,hpq,rfl,hm⟩ := factors hs hr
  unfold level at hl
  rw [hm] at hf hw hl
  obtain ⟨hlo,hhi⟩ := (Nat.log_eq_iff (.inr ⟨by decide,hp.ne_zero⟩)).mp hl
  rw [pow_succ,mul_comm] at hhi
  have ht := (mem_Icc.mp hi).2
  have hu : q < rows X k := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [mul_comm]; exact (Nat.mul_le_mul_right _ hlo).trans ht))
  exact ⟨(q,p),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hu,mem_filter.mpr
    ⟨mem_range.mpr hhi,hp,hlo,hf⟩⟩,hq,hpq,ht,hw⟩,rfl⟩

set_option maxHeartbeats 1650000 in
lemma block_sum (X k : ℕ) (θ : ℝ) :
    (∑ n ∈ block X k, term θ n) =
      ∑ m ∈ range (rows X k), primeMask m * ∑ p ∈ pool X k,
        (1:ℂ) * column θ (w X) id m p := by
  symm
  trans ∑ z ∈ cells X k, term θ (z.2*z.1)
  · unfold cells
    rw [sum_filter,sum_product]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hp' := (mem_filter.mp hp).2.1
    by_cases h : m.Prime ∧ p < m ∧ window X p m
    · have hd := (pair_data hp' h.1 h.2.1).2.2
      simp only [primeMask,column,w,id_eq,term,ite_eq_left h,ite_eq_left h.1,ite_eq_left h.2.1,
        ite_eq_left h.2.2,one_mul,J_pair hp'.pos h.1.pos hd,ee,Nat.cast_mul]
      ring_nf
    · simp only [primeMask,column,w,id_eq,ite_eq_right h,one_mul]
      split_ifs <;> simp; tauto
  · refine sum_bij (fun z _ => z.2*z.1) (fun _ h => (in_cell h).1) ?_
      (fun _ h => by obtain ⟨z,hz,he⟩ := from_cell h; exact ⟨z,hz,he⟩) (fun _ _ => rfl)
    intro z hz y hy he
    have e : z.2 = y.2 := by rw [← (in_cell hz).2,← (in_cell hy).2,he]
    have hp := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).2.1
    change z.2*z.1 = y.2*y.1 at he
    rw [e] at he
    exact Prod.ext (Nat.mul_left_cancel hp.pos he) e

set_option maxHeartbeats 1650000 in
/-- Extract a rational outside the major denominator range. The numerator is
kept as an integer so the spacing bound can be applied without a reduction. -/
lemma approx_minor (ht : θ ∈ minor X) (hQ : 1 ≤ Q X) (hx : Q X ≤ X) :
    ∃ a : ℤ, ∃ q : ℕ, Q X < q ∧ q*Q X ≤ X ∧ IsCoprime a (q:ℤ) ∧
      |θ - (a:ℝ)/q| ≤ 1 / (q:ℝ)^2 := by
  let b := X/Q X
  have hbp : 0 < b := Nat.div_pos hx hQ
  obtain ⟨r,hr,hl⟩ := exists_rat_abs_sub_le_and_den_le θ hbp
  have hd := r.pos
  have hn : 0 < X := hQ.trans hx
  have hd' : (1:ℝ) ≤ r.den := by exact_mod_cast hd
  have hb' : (0:ℝ) < b := by positivity
  have hh : (0:ℝ) < r.den := by positivity
  rw [Rat.cast_def] at hr
  refine ⟨r.num,r.den,?_,(Nat.mul_le_mul_right _ hl).trans
    (Nat.div_mul_le_self _ _),r.isCoprime_num_den,hr.trans ?_⟩
  · by_contra! he
    have hmul : |θ*r.den - r.num| < 1 := by
      rw [← div_mul_cancel₀ (r.num:ℝ) hh.ne',← sub_mul,abs_mul,abs_of_pos hh]
      exact (mul_le_mul_of_nonneg_right hr hh.le).trans_lt (by
        field_simp; linarith)
    have ht1 : 0 ≤ θ*r.den := mul_nonneg ht.1.1 hh.le
    have ht2 : θ*r.den ≤ r.den := mul_le_of_le_one_left hh.le ht.1.2
    have hnum : (-1:ℝ) < r.num := by linarith [abs_lt.mp hmul]
    have hnum' : (r.num:ℝ) < (r.den:ℝ)+1 := by linarith [abs_lt.mp hmul]
    have h1 : (-1:ℤ) < r.num := by exact_mod_cast hnum
    have h2 : r.num < (r.den:ℤ) + 1 := by exact_mod_cast hnum'
    apply ht.2
    refine ⟨r.den,r.num.natAbs,hd,he,by omega,r.reduced,?_⟩
    have eq : (r.num.natAbs:ℝ) = r.num := by
      rw [← Int.cast_natCast,show (r.num.natAbs:ℤ) = r.num by omega]
    rw [eq]
    refine hr.trans ?_
    have ht' : X < (b+1)*Q X := Nat.lt_mul_of_div_lt (lt_add_one b) hQ
    have ht'' : (X:ℝ) < ((b:ℝ)+1)*Q X := by exact_mod_cast ht'
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact ht''.le.trans (by
      rw [← mul_assoc,mul_comm (Q X:ℝ)]
      exact le_mul_of_one_le_right (by positivity) hd')
  · have hl' : (r.den:ℝ) ≤ b := by exact_mod_cast hl
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

set_option maxHeartbeats 1650000 in
lemma Q_bounds : ∀ᶠ X : ℕ in atTop,
    1 ≤ Q X ∧ Q X ≤ X ∧ (log X)^40 ≤ Q X := by
  have h := (isLittleO_log_rpow_rpow_atTop (500:ℕ) zero_lt_one).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)]
      with X he hX
  change 2 ≤ log X at hX
  have hl : 1 ≤ log X := by linarith
  have hu : 1 ≤ (log X)^40 := one_le_pow₀ hl
  have hm : (log X)^40 + 1 ≤ (log X)^500 := calc
    _ ≤ (log X)^41 := by rw [pow_succ]; nlinarith
    _ ≤ _ := pow_le_pow_right₀ hl (by decide)
  unfold Q
  have hq : (log X)^40 ≤ (⌊(log X)^500⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one ((log X)^500)]
  refine ⟨by exact_mod_cast hu.trans hq,?_,hq⟩
  have hh : (log X)^500 ≤ (X:ℝ) := by
    simpa [Real.norm_of_nonneg (show 0 ≤ (log X)^500 by positivity)] using he
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (log X)^500)).trans hh

set_option maxHeartbeats 1650000 in
lemma box_budget {L x h p q u : ℝ} (hl : 100 ≤ L) (hx : 0 < x)
    (hh : L^40 ≤ h) (hp : L^40 ≤ p) (hq : L^40 ≤ q)
    (hs : h*p ≤ 3*x) (hq' : q*L^40 ≤ x) (hu : u ≤ 3*L) :
    h * (2*(4:ℝ)^2 * ((2*(2*p)/q+1) * (2*h + 4*q*u))) * (2*p) ≤ (x/L^18)^2 := by
  have hl' : 1 ≤ L := by linarith
  have hp' := (one_le_pow₀ hl').trans hp
  have hh' := (one_le_pow₀ hl').trans hh
  have hqp := (one_le_pow₀ hl').trans hq
  have hx1 : h*p/q * L^40 ≤ 3*x := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ h*p)).trans
      (mul_le_mul_of_nonneg_right hs (by positivity))
  have hx2 : h*L^40 ≤ 3*x := (mul_le_mul_of_nonneg_left hp (by positivity)).trans hs
  have hx3 : p*L^40 ≤ 3*x := (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    ((mul_comm _ _).le.trans hs)
  have hx4 : p*L^40 * u ≤ 3*x*(3*L) := by
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ p*L^40)).trans
      (mul_le_mul_of_nonneg_right hx3 (by positivity))
  have hx5 : q*L^40*u ≤ x*(3*L) := (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ q*L^40)).trans (mul_le_mul_of_nonneg_right hq' (by positivity))
  have hr : ((2*(2*p)/q+1) * (2*h + 4*q*u)) * L^40 ≤ 186*L*x := by
    rw [show ((2*(2*p)/q+1)*(2*h+4*q*u))*L^40 =
      8*(h*p/q*L^40) + 16*(p*L^40*u) + 2*(h*L^40) + 4*(q*L^40*u) by field_simp; ring]
    nlinarith only [hx1,hx2,hx4,hx5,mul_le_mul_of_nonneg_right hl' hx.le]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < L^40)
  calc
    _ = 64 * (h*p) * (((2*(2*p)/q+1)*(2*h+4*q*u))*L^40) := by ring
    _ ≤ 64 * (h*p) * (186*L*x) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ 64 * (3*x) * (186*L*x) := by gcongr
    _ ≤ (x/L^18)^2*L^40 := by
      have he : 35712 ≤ L^3 := le_trans (by norm_num : (35712:ℝ) ≤ 100^3)
        (pow_le_pow_left₀ (by norm_num) hl _)
      have hmul := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ L*x^2)
      rw [show (x/L^18)^2*L^40 = L^3*(L*x^2) by field_simp]
      linarith only [hmul]

set_option maxHeartbeats 1650000 in
lemma box_size (hn : (block X k).Nonempty) :
    (log X)^40 ≤ (rows X k:ℝ) ∧ (log X)^40 ≤ ((2^k:ℕ):ℝ) ∧
      (rows X k:ℝ)*((2^k:ℕ):ℝ) ≤ 3*(X:ℝ) := by
  obtain ⟨n,hn⟩ := hn
  obtain ⟨z,hz,_⟩ := from_cell hn
  obtain ⟨hz,_,ht,hw⟩ := mem_filter.mp hz
  obtain ⟨hi,hz⟩ := mem_product.mp hz
  obtain ⟨hl,hp,hlo,hf⟩ := mem_filter.mp hz
  have hi := mem_range.mp hi
  have hl := mem_range.mp hl
  have e1 : (z.2:ℝ) < rows X k := by exact_mod_cast ht.trans hi
  have e2 : (z.2:ℝ) < 2*((2^k:ℕ):ℝ) := by exact_mod_cast hl
  unfold fine at hf
  have ht' := hp.two_le.trans ht.le
  have hpow : 2^k ≤ X := by
    have hh : 2^k*2 ≤ 2*X := (Nat.mul_le_mul hlo ht').trans hw.1
    omega
  refine ⟨by linarith [show 0 ≤ (log X)^40 by positivity],by linarith,?_⟩
  have eq : rows X k * 2^k ≤ 3*X := by
    unfold rows
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (2*X) (2^k)
    omega
  exact_mod_cast eq

lemma log_two_le (hx : 2 ≤ X) : log (2*(X:ℝ)) ≤ 2 * log X := by
  rw [log_mul (by positivity) (by positivity)]
  linarith [log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hx : (2:ℝ) ≤ X)]

set_option maxHeartbeats 1650000 in
lemma block_estimate (hx : 2 ≤ X) (hl : 100 ≤ log X) (ht : θ ∈ minor X)
    (hc : 1 ≤ Q X ∧ Q X ≤ X ∧ (log X)^40 ≤ Q X) (k : ℕ) :
    ‖∑ n ∈ block X k, term θ n‖ ≤ X/(log X)^18 := by
  rcases (block X k).eq_empty_or_nonempty with he|he
  · rw [he,sum_empty,norm_zero]; positivity
  obtain ⟨hh,hp,hs⟩ := box_size he
  obtain ⟨a,q,hq,hqx,ha,hθ⟩ := approx_minor ht hc.1 hc.2.1
  have hqp := hc.1.trans hq.le
  have hq' : (log X)^40 ≤ q := hc.2.2.trans (by exact_mod_cast hq.le)
  have hqx' : (q:ℝ)*(log X)^40 ≤ X :=
    (mul_le_mul_of_nonneg_left hc.2.2 (by positivity : (0:ℝ) ≤ q)).trans (by exact_mod_cast hqx)
  have hu : 1 + log (2*(q:ℝ)) ≤ 3 * log X := by
    have eq : q ≤ X := (Nat.le_mul_of_pos_right _ hc.1).trans hqx
    have h : (q:ℝ) ≤ X := by exact_mod_cast eq
    linarith [log_two_le hx, log_le_log (by positivity : (0:ℝ) < 2*q) (show 2*(q:ℝ) ≤ 2*X by gcongr)]
  rw [block_sum]
  have h0 (p) (h : p ∈ pool X k) : 2 ≤ p := (mem_filter.mp h).2.1.two_le
  have h := antitone_typeII θ a q hqp ha hθ (rows X k) (2*2^k) (pool X k)
    (filter_subset _ _) primeMask (fun _ => 1) (w X) id 4
    (fun p hp => w_decr X (h0 p hp)) (fun p _ j => w_nonneg _ _ _)
    (fun p hp => w_bound X (h0 p hp) _)
  have hu' : (∑ n ∈ range (rows X k), ‖primeMask n‖^2) ≤ (rows X k:ℝ) := calc
    _ ≤ ∑ _ ∈ range (rows X k), (1:ℝ) := sum_le_sum fun n _ => by
      unfold primeMask; split <;> simp
    _ = _ := by simp
  have ht' : (∑ _ ∈ pool X k, ‖(1:ℂ)‖^2) ≤ ((2*2^k:ℕ):ℝ) := by
    simpa using (show ((pool X k).card:ℝ) ≤ ((2*2^k:ℕ):ℝ) by
      exact_mod_cast (card_filter_le _ _).trans (card_range _).le)
  have hlog := log_nonneg (by exact_mod_cast (show 1 ≤ 2*q by omega) : (1:ℝ) ≤ 2*q)
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ?_
  have hb := box_budget hl (by positivity : (0:ℝ) < X) hh hp hq' hs hqx' hu
  rw [show ((2*2^k:ℕ):ℝ) = 2*((2^k:ℕ):ℝ) by push_cast; rfl] at ht' ⊢
  exact le_trans (by gcongr) hb

lemma logSaving (k : ℕ) (u : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℕ in atTop, u*(log X)^k ≤ (X:ℝ)^r := by
  have he : (fun x : ℝ => log x ^ k) =o[atTop] (fun x => x^r) := by
    simpa using (isLittleO_log_rpow_rpow_atTop k hr)
  have hb := (he.const_mul_left u).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb] with X h
  simpa [Real.norm_of_nonneg (by positivity : 0 ≤ (X:ℝ)^r)] using
    (le_trans (le_abs_self _) (show |u * (log X)^k| ≤ 1 * ‖(X:ℝ)^r‖ from h))

set_option maxHeartbeats 1650000 in
lemma small_sum (hx : 2 ≤ X) (h1 : 2*(log X)^40 ≤ (X:ℝ)^((0.5:ℝ)*0.000001))
    (h2 : 4*(log X)^17 ≤ (X:ℝ)^(0.5:ℝ)) (θ : ℝ) :
    ‖∑ n ∈ (semis X).filter (fun n => ¬fine X n.minFac), term θ n‖ ≤ X/(log X)^17 := by
  let B := (semis X).filter (fun n => ¬ fine X n.minFac)
  have hi : B ⊆ Icc 1 ⌊(X:ℝ)^(0.5:ℝ)⌋₊ := by
    intro n hn
    obtain ⟨hn,hf⟩ := mem_filter.mp hn
    obtain ⟨hi,_,hr⟩ := mem_filter.mp (mem_filter.mp hn).1
    refine mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hi).1,Nat.le_floor ?_⟩
    by_contra! hlt
    apply hf
    unfold fine
    rw [rpow_mul (by positivity)] at h1
    exact h1.trans ((rpow_le_rpow (by positivity) hlt.le (by norm_num)).trans hr)
  have hc : (B.card:ℝ) ≤ (X:ℝ)^(0.5:ℝ) := by
    have h := card_le_card hi
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hm (n) (hn : n ∈ B) : ‖term θ n‖ ≤ 4 := by
    obtain ⟨h,hr⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨p,q,hp,hq,_,rfl,he⟩ := factors (mem_filter.mp h).2.1 hr
    rw [term,norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,
      J_pair hp.pos hq.pos he,abs_of_nonneg (sq_nonneg _)]
    exact val_le ((ratio_prop hp.two_le).2 _)
  refine (norm_sum_le _ _).trans ((sum_le_sum hm).trans ?_)
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ) < X)
  rw [sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul hc h2 (by positivity) (by positivity)).trans_eq
    (by rw [← rpow_add (by positivity)]; norm_num)

set_option maxHeartbeats 1650000 in
lemma target_sum (hx : 2 ≤ X) (hl : 100 ≤ log X) (ht : θ ∈ minor X)
    (hc : 1 ≤ Q X ∧ Q X ≤ X ∧ (log X)^40 ≤ Q X) :
    ‖∑ n ∈ target X, term θ n‖ ≤ 5*X / (log X)^17 := by
  let K := Nat.log 2 (2*X)
  have hm (n) (hn : n ∈ target X) : level n ∈ range (K+1) := by
    have h := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      ((Nat.minFac_le (by omega : 0 < n)).trans h.2)))
  have hK : (K:ℝ)+1 ≤ 5*log X := by
    have h : (2:ℝ)^K ≤ 2*X := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2*X ≠ 0)
    have h' := (log_le_log (by positivity) h).trans (log_two_le hx)
    rw [log_pow] at h'
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α := ℝ) K]
  rw [← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun k _ => block_estimate hx hl ht hc k)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  have hp := log_pos (by exact_mod_cast hx : (1:ℝ) < X)
  exact (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (X:ℝ)/(log X)^18)).trans_eq (by field_simp)

/-- Uniform cancellation for the marked semiprime polynomial on the complement
of the major arcs, with the original sharp roughness condition. -/
theorem semiprime_minor :
    ∀ᶠ X : ℕ in atTop, ∀ θ ∈ minor X, ‖F 3 X θ‖ ≤ X/(log X)^16 := by
  filter_upwards [eventually_ge_atTop 2,Q_bounds,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 100),
    logSaving 40 2 (by norm_num : (0:ℝ) < 0.5 * 0.000001),
    logSaving 17 4 (by norm_num : (0:ℝ) < 0.5)] with X hx hc hl h1 h2
  intro θ ht
  change 100 ≤ log X at hl
  rw [right_sum,← sum_filter_add_sum_filter_not (semis X) (fun n => fine X n.minFac)]
  refine (norm_add_le ..).trans ((add_le_add (target_sum hx hl ht hc)
    (small_sum hx h1 h2 θ)).trans ?_)
  have hp : 0 < log X := by linarith
  field_simp
  nlinarith

def poly (T : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) := ∑ n ∈ T, (a n:ℂ)*e (n*t)
def unit := Set.Icc (0:ℝ) 1

lemma cont_poly (T : Finset ℕ) (a : ℕ → ℝ) : Continuous (poly T a) := by
  unfold poly e
  fun_prop

lemma cont_F (i X : ℕ) : Continuous (F i X) := cont_poly (A X) (f i)

set_option maxHeartbeats 1650000 in
lemma orthog (m n : ℕ) :
    (∫ t in unit, e (((m:ℝ)-n)*t)) = if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst n
    simp [unit,e]
  rw [ite_eq_right h,unit,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  let z : ℂ := (↑((m:ℤ)-n:ℤ):ℂ) * (2 * (π:ℂ) * Complex.I)
  have hz : z ≠ 0 := by
    have he : (↑((m:ℤ)-n:ℤ):ℂ) ≠ 0 := by
      exact Int.cast_ne_zero.mpr (by omega : (m:ℤ)-n ≠ 0)
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    exact mul_ne_zero he (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
  have ef : (fun t : ℝ => e (((m:ℝ)-n)*t)) = fun t : ℝ => Complex.exp (z*t) := by
    ext1 t
    unfold z e
    congr 1
    push_cast
    ring
  rw [ef,integral_exp_mul_complex hz,Complex.ofReal_one,mul_one,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,show Complex.exp z = 1 from Complex.exp_int_mul_two_pi_mul_I _,sub_self,zero_div]

set_option maxHeartbeats 1650000 in
lemma poly_energy (T : Finset ℕ) (a : ℕ → ℝ) :
    (∫ t in unit, ‖poly T a t‖^2) = ∑ n ∈ T, (a n)^2 := by
  let Z (m n : ℕ) (t : ℝ) := ((a m:ℂ)*a n)*e (((m:ℝ)-n)*t)
  have eq (t : ℝ) : ((‖poly T a t‖^2:ℝ):ℂ) = ∑ m ∈ T, ∑ n ∈ T, Z m n t := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',poly,map_sum,sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold Z
    rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,ee,ee,phase_mul_conj,ee,sub_mul]
  have hi (m n) : Continuous (Z m n) := by unfold Z e; fun_prop
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [eq]
  rw [integral_finsetSum (μ := volume.restrict unit) T (fun m _ => (continuous_finsetSum T
    (fun n _ => hi m n)).integrableOn_Icc)]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum (μ := volume.restrict unit) T (fun n _ => (hi m n).integrableOn_Icc)]
  unfold Z
  simp_rw [integral_const_mul,orthog]
  simp [hm,sq]

set_option maxHeartbeats 1650000 in
lemma measurable_minor (X : ℕ) : MeasurableSet (minor X) := by
  have h : MeasurableSet {t : ℝ | major X t} := by
    unfold major
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun q => ?_
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun a => ?_
    by_cases he : 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ a.Coprime q
    · have eq : {t : ℝ | 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ (Q X:ℝ)/X} =
        {t : ℝ | |t-(a:ℝ)/q| ≤ (Q X:ℝ)/X} := by
          ext t
          exact ⟨fun h => h.2.2.2.2,fun h => ⟨he.1,he.2.1,he.2.2.1,he.2.2.2,h⟩⟩
      rw [eq]
      exact measurableSet_le (f := fun t : ℝ => |t-(a:ℝ)/q|) (by fun_prop) measurable_const
    · convert MeasurableSet.empty (α := ℝ) using 1
      ext t; simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
      exact fun ht => he ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1⟩
  exact measurableSet_Icc.inter h.compl

set_option maxHeartbeats 1650000 in
/-- A restricted real Bessel estimate with a bounded multiplier on any
measurable part of the unit interval. -/
theorem restricted_bessel {s : Set ℝ} (hs : MeasurableSet s) (hs' : s ⊆ unit)
    {G H : ℝ → ℂ} (hg : Continuous G) (hh : Continuous H) {B : ℝ}
    (hb : ∀ t ∈ s, ‖H t‖ ≤ B) (T : Finset ℕ) :
    (∑ n ∈ T, (∫ t in s, (G t * H t * e (-(n:ℝ)*t)).re)^2) ≤
      B^2 * ∫ t in unit, ‖G t‖^2 := by
  let R (n : ℕ) (t : ℝ) := (G t * H t * e (-(n:ℝ)*t)).re
  let b (n) := ∫ t in s, R n t
  let V (t : ℝ) := 2 * (G t * H t * conj (poly T b t)).re
  let W (t : ℝ) := B^2 * ‖G t‖^2 + ‖poly T b t‖^2
  have hv : Continuous V := by
    have := cont_poly T b
    unfold V
    fun_prop
  have hw : Continuous W := by
    have := cont_poly T b
    unfold W
    fun_prop
  have hc (n : ℕ) : Continuous (fun t => b n * R n t) := by unfold R e; fun_prop
  have eq (t : ℝ) : V t = 2 * ∑ n ∈ T, b n * R n t := by
    have he (n : ℕ) : conj (e (n*t)) = e (-(n:ℝ)*t) := by
      unfold e
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
      push_cast; ring
    unfold V poly
    rw [map_sum,mul_sum,Complex.re_sum]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul,Complex.conj_ofReal,he,mul_left_comm,Complex.re_ofReal_mul]
  have left : (∫ t in s, V t) = 2 * ∑ n ∈ T, (b n)^2 := by
    simp_rw [eq]
    rw [integral_const_mul,integral_finsetSum T (fun n _ =>
      ((hc n).integrableOn_Icc.mono_set hs'))]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul,sq]
  have right : (∫ t in unit, W t) = B^2*(∫ t in unit, ‖G t‖^2) + ∑ n ∈ T, (b n)^2 := by
    have hi : IntegrableOn (fun t => B^2 * ‖G t‖^2) unit := by
      apply Continuous.integrableOn_Icc
      fun_prop
    have hi' : IntegrableOn (fun t => ‖poly T b t‖^2) unit :=
      ((cont_poly T b).norm.pow 2).integrableOn_Icc
    unfold W
    rw [integral_add hi hi',integral_const_mul,poly_energy]
  have le : (∫ t in s, V t) ≤ ∫ t in unit, W t := by
    have hn : 0 ≤ᵐ[volume.restrict unit] W := Eventually.of_forall
      (fun t => show 0 ≤ W t by unfold W; positivity)
    refine le_trans ?_ (setIntegral_mono_set hw.integrableOn_Icc hn (Eventually.of_forall hs'))
    refine setIntegral_mono_on (hv.integrableOn_Icc.mono_set hs')
      (hw.integrableOn_Icc.mono_set hs') hs ?_
    intro t ht
    unfold V W
    have hi := Complex.re_le_norm (G t * H t * conj (poly T b t))
    rw [norm_mul,norm_mul,RCLike.norm_conj] at hi
    nlinarith only [hi,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hb t ht) (norm_nonneg (G t))) (norm_nonneg (poly T b t)),
      sq_nonneg (B*‖G t‖ - ‖poly T b t‖)]
  rw [left,right] at le
  change (∑ n ∈ T, (b n)^2) ≤ _
  linarith

set_option maxHeartbeats 1650000 in
lemma energy_left (X : ℕ) (hi : i < 3) :
    (∫ t in unit, ‖F i X t‖^2) ≤ 128 * X := by
  have hc : (A X).card ≤ 2*X := by
    have h : (A X).card ≤ (Icc 2 (2*X)).card := card_filter_le _ _
    rw [Nat.card_Icc] at h
    omega
  change (∫ t in unit, ‖poly (A X) (f i) t‖^2) ≤ _
  rw [poly_energy]
  have hp (n) (hn : n ∈ A X) : (f i n)^2 ≤ 64 := by
    unfold f
    rw [ite_eq_right hi.ne]
    split
    · rename_i h
      have hr : rank n = 2 ∨ rank n = 3 := h.imp And.right And.left
      exact (pow_le_pow_left₀ (W_nn n) (W_le (mem_filter.mp hn).2.1 hr) 2).trans_eq (by norm_num)
    · norm_num
  refine (sum_le_sum hp).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have : ((A X).card:ℝ) ≤ 2 * X := by exact_mod_cast hc
  linarith

lemma exceptional_energy (X : ℕ) (hh : ∀ θ ∈ minor X, ‖F 3 X θ‖ ≤ X/(log X)^16)
    (T : Finset ℕ) (hi : i < 3) :
    (∑ n ∈ T, (I i X n)^2) ≤ (X/(log X)^16)^2*(128 * X) := by
  have h := restricted_bessel (measurable_minor X) (fun _ h => h.1)
    (cont_F i X) (cont_F 3 X) hh T
  exact h.trans (mul_le_mul_of_nonneg_left (energy_left X hi) (sq_nonneg _))

set_option maxHeartbeats 1650000 in
lemma target_floor (hX : 2 ≤ X) (hL : 4/(0.009*2*c) ≤ log X)
    (hn : n ∈ Icc X (2*X)) : (X:ℝ)/(log X)^3 ≤ 0.009*Y n := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  have hc := Cfac_prod.2
  have hs : 2*c ≤ S n := by
    unfold S
    apply le_mul_of_one_le_right (by positivity)
    refine one_le_prod₀ fun p hp => ?_
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith : (0:ℝ) < p-2)]
    linarith
  have hn' : (X:ℝ) ≤ n := by exact_mod_cast hl
  have hnx : (n:ℝ) ≤ 2*X := by exact_mod_cast hr
  have h1 := log_pos (by exact_mod_cast hX : (1:ℝ) < X)
  have h2 := log_pos (by exact_mod_cast (hX.trans hl) : (1:ℝ) < n)
  have hn0 : 0 < n := by omega
  have he := pow_le_pow_left₀ h2.le ((log_le_log (by positivity) hnx).trans (log_two_le hX)) 2
  have hh : 4 ≤ 0.009*S n*log X :=
    ((div_le_iff₀ (by positivity : (0:ℝ) < 0.009*2*c)).mp hL).trans (by
      rw [mul_comm, mul_assoc (0.009:ℝ) 2 c]
      gcongr)
  unfold Y
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (n:ℝ)*(2*log X)^2 := mul_le_mul hn' he (sq_nonneg _) (by positivity)
    _ = 4*((n:ℝ)*(log X)^2) := by ring
    _ ≤ 0.009*S n*log X*((n:ℝ)*(log X)^2) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1650000 in
theorem count_bad (T : Finset ℕ) (hX : 2 ≤ X) (hl : 100 ≤ log X)
    (hL : 4/(0.009*2*c) ≤ log X)
    (hh : ∀ θ ∈ minor X, ‖F 3 X θ‖ ≤ X/(log X)^16)
    (hT : ∀ n ∈ T, n ∈ Icc X (2*X) ∧ ∃ i : ℕ, i < 3 ∧ 0.009*Y n < |I i X n|) :
    (T.card:ℝ) ≤ X/(log X)^12 := by
  have hx : (0:ℝ) < X := by positivity
  have hlog : 0 < log X := by linarith
  have hm (n) (hn : n ∈ T) : ((X:ℝ)/(log X)^3)^2 ≤ ∑ i ∈ range 3, (I i X n)^2 := by
    obtain ⟨hi,i,h1,h2⟩ := hT n hn
    have hb := (target_floor hX hL hi).trans h2.le
    have he := pow_le_pow_left₀ (by positivity) hb 2
    rw [sq_abs] at he
    exact he.trans (single_le_sum (f := fun j => (I j X n)^2)
      (fun j _ => sq_nonneg _) (mem_range.mpr h1))
  have he := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,sum_comm] at he
  have hu := he.trans (sum_le_sum fun i hi => exceptional_energy X hh T (mem_range.mp hi))
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat] at hu
  apply le_of_mul_le_mul_right (hu.trans ?_) (by positivity)
  have hk : (384:ℝ) ≤ (log X)^14 := by
    have h0 := pow_le_pow_right₀ (by linarith : 1 ≤ log X) (by decide : 2 ≤ (14:ℕ))
    nlinarith
  field_simp
  linarith

lemma finish :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      (((Finset.Icc X (2*X)).filter (fun N =>
        Even N ∧ ∃ i : ℕ, i < 3 ∧ 0.009*Y N < |I i X N|)).card:ℝ) ≤
        (X:ℝ)/(Real.log (X:ℝ))^12 := by
  have hlim : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2,hlim.eventually (eventually_ge_atTop 100),
    hlim.eventually (eventually_ge_atTop (4/(0.009*2*c))),semiprime_minor] with X hx hl hu hh
  exact count_bad _ hx hl hu hh fun n hn =>
    ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.2⟩

end
end RoughExceptions

set_option maxHeartbeats 1100000 in

theorem Conjectures.Goldbach.RoughRoughMinorExceptionCount : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    let Q := fun X : ℕ => ⌊(Real.log (X:ℝ))^500⌋₊
    let rank := fun n : ℕ => n.primeFactorsList.length
    let W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
    let J := fun m : ℕ =>
      let x := Real.log (m.minFac:ℝ) / Real.log (m:ℝ)
      (0.2*min (x/0.249) 1 + 1.6*x)^2
    let big := fun n : ℕ => n ≤ (n.primeFactors.sup id)^2
    let f := fun i n : ℕ =>
      if i = 3 then (if rank n = 2 then J n else 0)
      else if ((i = 0 ∧ rank n = 2) ∨
        (rank n = 3 ∧ ((i = 1 ∧ big n) ∨ (i = 2 ∧ ¬big n)))) then W n else 0
    let F := fun (i X : ℕ) (t : ℝ) =>
      ∑ n ∈ (Finset.Icc 2 (2*X)).filter (fun n : ℕ =>
        Squarefree n ∧ (n:ℝ)^(0.000001:ℝ) ≤ (n.minFac:ℝ)), (f i n:ℂ) * e (n*t)
    let major := fun (X : ℕ) (t : ℝ) =>
      ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ (Q X:ℝ)/X
    let I := fun i X N : ℕ =>
      ∫ t in {t : ℝ | t ∈ Set.Icc 0 1 ∧ ¬major X t},
        (F i X t * F 3 X t * e (-(N:ℝ)*t)).re
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      (((Finset.Icc X (2*X)).filter (fun N =>
        Even N ∧ ∃ i : ℕ, i < 3 ∧ 0.009*Y N < |I i X N|)).card:ℝ) ≤
        (X:ℝ)/(Real.log (X:ℝ))^12) := by
  intro C S Y e Q rank W J big f F major I
  have hf : f = RoughExceptions.f := by
    funext i n
    dsimp only [f,RoughExceptions.f]
    by_cases hi : i = 3
    · rw [ite_eq_left hi, ite_eq_left hi]; rfl
    rw [ite_eq_right hi,ite_eq_right hi]
    split <;> rename_i h
    · split
      · rfl
      · rename_i hn; exact False.elim (hn h)
    · split
      · rename_i hp; exact False.elim (h hp)
      · rfl
  have hF : F = RoughExceptions.F := by
    dsimp only [F]
    rw [hf]; rfl
  have hi : I = RoughExceptions.I := by
    dsimp only [I]
    rw [hF]; rfl
  rw [hi]
  exact RoughExceptions.finish
