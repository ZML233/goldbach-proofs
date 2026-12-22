import Mathlib
import Conjectures.Goldbach.RoughLowRankConvolutionLevel
namespace CutGeom
private lemma charge (f : ℝ → ℝ) (hf : Monotone f ∨ Antitone f) :
    ∃ w : ℝ → ℝ, (∀ t, w t ∈ Set.Icc (0:ℝ) 2) ∧
    ∀ u v : ℝ, v ≤ u → w u ≤ w v ∧ (w v < w u + 1 →
    (f u < 0 ↔ f v < 0) ∧ (f u ≤ 0 ↔ f v ≤ 0)) := by
  rcases hf with h|h
  · refine ⟨fun t => (if f t < 0 then 1 else 0) + (if f t ≤ 0 then 1 else 0), ?_, ?_⟩
    · intro t; constructor <;> simp only <;> split_ifs <;> norm_num
    intro u v huv
    have := h huv
    simp only
    split_ifs <;> constructor <;> grind
  · refine ⟨fun t => (if f t < 0 then 0 else 1) + (if f t ≤ 0 then 0 else 1), ?_, ?_⟩
    · intro t; constructor <;> simp only <;> split_ifs <;> norm_num
    intro u v huv
    have := h huv
    simp only
    split_ifs <;> constructor <;> grind

lemma charges {h k : ℕ} (a : Fin h → Fin k → ℝ) (b c : Fin h → ℝ) (d e : Fin k → ℝ) :
    ∃ V : ℝ → ℝ, (∀ u, V u ∈ Set.Icc (0:ℝ) (2*h)) ∧ ∀ u v : ℝ, v ≤ u →
    V u ≤ V v ∧ (V v < V u + 1 → ∀ j,
    let cut := fun t => (∑ i, a j i * (d i + e i*t)) + b j * t + c j
    (cut u < 0 ↔ cut v < 0) ∧ (cut u ≤ 0 ↔ cut v ≤ 0)) := by
  let f := fun j (t : ℝ) => (∑ i, a j i * (d i + e i*t)) + b j * t + c j
  have mono (j : Fin h) : Monotone (f j) ∨ Antitone (f j) := by
    let s := (∑ i, a j i * e i) + b j
    have eq (t : ℝ) : f j t = (∑ i, a j i * d i) + s*t + c j := by
      simp only [f,s,mul_add,← mul_assoc,Finset.sum_add_distrib,add_mul,Finset.sum_mul]
      ring
    rcases le_total 0 s with hs|hs
    · left; intro x y hxy; rw [eq,eq]; gcongr
    · right; intro x y hxy; rw [eq,eq]; linarith [mul_le_mul_of_nonpos_left hxy hs]
  choose w hw hw' using fun j => charge (f j) (mono j)
  refine ⟨fun t => ∑ j, w j t, ?_, ?_⟩
  · intro u
    exact ⟨Finset.sum_nonneg fun j _ => (hw j u).1,
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hw j u).2)).trans (by simp [mul_comm])⟩
  intro u v huv
  refine ⟨Finset.sum_le_sum fun j _ => (hw' j u v huv).1, ?_⟩
  intro hlt j
  apply (hw' j u v huv).2
  have hle := Finset.single_le_sum (f := fun i => w i v - w i u)
    (fun i _ => sub_nonneg.mpr (hw' i u v huv).1) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib] at hle
  linarith
end CutGeom


/- The least-prime decomposition and summation change of variables are adapted
   from PrimeVariation.rows_factor and PrimeVariation.split_sum in the archived
   RoughLowRankConvolutionLevel proof. -/
namespace CutRows
open PrimeVariation Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {N n k m p r h : ℕ} {z C : ℝ}

def sel (N k : ℕ) (z : ℝ) := (Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ n.primeFactorsList.length = k ∧ z ≤ n.minFac ∧
      (N:ℝ) ≤ (n:ℝ)*log N^3 ∧ (N:ℝ) ≤ ((N-n:ℕ):ℝ)*log N^3)
def ok (N k m : ℕ) := 1 < m ∧ Squarefree m ∧ m.Coprime N ∧ 1 + rank m = k
abbrev active (N k : ℕ) (z : ℝ) (m p : ℕ) :=
  p*m ∈ sel N k z ∧ (p*m).minFac = p
def X (k n : ℕ) (i : Fin k) := log ((n.primeFactorsList.getD i.val 1:ℕ):ℝ) / log n
def Z (N n : ℕ) := log N / log n
def box (x : Fin k → ℝ) (v : ℝ) :=
  (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧ v ∈ Set.Icc (1:ℝ) 2

set_option maxHeartbeats 1200000 in
lemma factors (hN : 1 ≤ N) (hk : 2 ≤ k) (hp : p ∈ primes N z) (hm : 1 ≤ m) :
    active N k z m p ↔ ok N k m ∧ good N m p := by
  obtain ⟨_,hp,hz⟩ := mem_filter.mp hp
  have h2 := hp.two_le
  have hpm : 2 ≤ p*m := h2.trans (Nat.le_mul_of_pos_right _ hm)
  have hr : (p*m).primeFactorsList.length = 1 + rank m := rank_mul hp hm
  simp only [active,sel,mem_filter,mem_Ico,ok,good,start,past,Nat.squarefree_mul_iff,
    Nat.coprime_mul_iff_left,hr,not_or,not_le,not_lt,Nat.mem_primeFactors,
    hp.coprime_iff_not_dvd,hp,true_and]
  constructor
  · rintro ⟨⟨⟨-,hU⟩,⟨hc,-,hs⟩,⟨hpn,hmn⟩,heq,-,hl,hr'⟩,he⟩
    have h1 : 1 < m := by
      by_contra! h
      obtain rfl : m = 1 := by omega
      simp [rank] at heq
      omega
    have hlt : p < m.minFac := by
      have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime h1.ne').two_le
        (dvd_mul_of_dvd_right (Nat.minFac_dvd m) p)
      rw [he] at hle
      exact lt_of_le_of_ne hle fun e => hc (e ▸ Nat.minFac_dvd m)
    exact ⟨⟨h1,hs,hmn,heq⟩,hl,⟨hlt,hU,hr'⟩,fun h => hpn h.1⟩
  rintro ⟨⟨h1,hs,hmn,heq⟩,hl,⟨hlt,hU,hr'⟩,hpn⟩
  obtain ⟨he,hc⟩ := least hp h1 hlt
  exact ⟨⟨⟨hpm,hU⟩,⟨hp.coprime_iff_not_dvd.mp hc,hp.squarefree,hs⟩,
    ⟨fun h => hpn ⟨h,by omega⟩,hmn⟩,heq,he.symm ▸ hz,hl,hr'⟩,he⟩

lemma factor_log (n i : ℕ) (hn : 1 ≤ n) :
    log (n.primeFactorsList.getD i 1) ∈ Set.Icc (0:ℝ) (log n) := by
  refine ⟨log_natCast_nonneg _,?_⟩
  by_cases h : i < n.primeFactorsList.length
  · rw [List.getD_eq_getElem _ _ h]
    have hm := List.getElem_mem h
    have := Nat.pos_of_mem_primeFactorsList hm
    exact log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_mem_primeFactorsList hm))
  rw [List.getD_eq_default _ _ (le_of_not_gt h)]
  exact log_le_log (by simp) (Nat.cast_le.mpr hn)

lemma boxed (hl : 1 ≤ log N) (hcut : log N ^ 60 ≤ (N:ℝ))
    (hn : n ∈ sel N k z) : box (X k n) (Z N n) := by
  obtain ⟨hn',-,-,-,-,hs,-⟩ := mem_filter.mp hn
  obtain ⟨h2,hlt⟩ := mem_Ico.mp hn'
  have hlog : 0 < log n := log_pos (by exact_mod_cast h2)
  have hnn : 0 < (n:ℝ) := by positivity
  refine ⟨fun i => ⟨div_nonneg (factor_log n i.val (by omega)).1 hlog.le,
    (div_le_one hlog).mpr (factor_log n i.val (by omega)).2⟩,
    (one_le_div hlog).mpr (log_le_log hnn (Nat.cast_le.mpr hlt.le)),?_⟩
  have hx : log N ^ 6 ≤ (N:ℝ) := (pow_le_pow_right₀ hl (by decide : 6 ≤ 60)).trans hcut
  have hL : 0 < log N := by linarith
  have hv : log N ^ 3 ≤ (n:ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hL 3)
    rw [← pow_add]
    exact hx.trans hs
  have hsq : (N:ℝ) ≤ (n:ℝ)^2 := hs.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hv hnn.le)
  have hlog' := log_le_log (by exact_mod_cast (show 0 < N by omega) : (0:ℝ) < N) hsq
  rw [log_pow] at hlog'
  exact (div_le_iff₀ hlog).mpr (by norm_num at hlog'; exact hlog')

def off (i : ℕ) : ℝ := if i = 0 then 1 else 0
def slope (N m i : ℕ) : ℝ :=
  if i = 0 then -(log m / log N) else log (m.primeFactorsList.getD (i-1) 1) / log N

lemma slope_bound (hl : 1 ≤ log N) (hm : m ∈ Icc 1 N) (i : ℕ) :
    |slope N m i| ≤ 1 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  have hlog := log_le_log (by positivity : (0:ℝ) < m) (Nat.cast_le.mpr h2)
  have hL : 0 < log N := by linarith
  unfold slope
  split
  · rw [abs_neg, abs_of_nonneg (div_nonneg (log_natCast_nonneg _) hL.le)]
    exact (div_le_one hL).mpr hlog
  rw [abs_of_nonneg (div_nonneg (log_natCast_nonneg _) hL.le)]
  exact (div_le_one hL).mpr ((factor_log m _ h1).2.trans hlog)

lemma model (hl : 1 ≤ log N) (hp : p.Prime) (hm : 1 ≤ m)
    (he : (p*m).minFac = p) (i : Fin k) :
    X k (p*m) i = off i.val + slope N m i.val * Z N (p*m) := by
  have h2 := hp.two_le.trans (Nat.le_mul_of_pos_right p hm)
  have hL : 0 < log N := by linarith
  have hlog : 0 < log ↑(p*m) := log_pos (by exact_mod_cast h2)
  have hv : (p*m).primeFactorsList = p :: m.primeFactorsList := by
    have hs := Nat.primeFactorsList_add_two (p*m-2)
    rw [Nat.sub_add_cancel h2,he,Nat.mul_div_cancel_left m hp.pos] at hs
    exact hs
  unfold X off slope Z
  rw [hv]
  cases hi : i.val with
  | zero =>
    simp only [ite_true, List.getD, List.getElem?_cons_zero, Option.getD_some]
    have hpm : log ↑(p*m) = log p + log m := by
      rw [Nat.cast_mul,log_mul (by exact_mod_cast hp.ne_zero) (by positivity)]
    field_simp
    linarith
  | succ l =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    change log (m.primeFactorsList.getD l 1) / log ↑(p*m) = _
    field_simp <;> ring

def weight (N k : ℕ) (z : ℝ) (f : (Fin k → ℝ) → ℝ → ℝ) (s : ℝ) (p m : ℕ) :=
  if active N k z m p then max (s * f (X k (p*m)) (Z N (p*m))) 0 else 0

lemma recover (N k : ℕ) (z : ℝ) (f : (Fin k → ℝ) → ℝ → ℝ) (F : ℕ → ℝ) :
    (∑ n ∈ sel N k z, f (X k n) (Z N n) * F n) =
    ∑ p ∈ primes N z, ∑ m ∈ Icc 1 N,
      (weight N k z f 1 p m - weight N k z f (-1) p m) * F (p*m) := by
  let B := primes N z ×ˢ Icc 1 N
  let D := B.filter (fun x => x.1*x.2 ∈ sel N k z ∧ (x.1*x.2).minFac = x.1)
  symm
  calc
    _ = ∑ x ∈ D, f (X k (x.1*x.2)) (Z N (x.1*x.2)) * F (x.1*x.2) := by
      unfold D B
      rw [sum_filter,sum_product]
      refine sum_congr rfl fun p hp => sum_congr rfl fun m hm => ?_
      simp only [weight, active]
      split_ifs <;> simp only [neg_one_mul, one_mul, sub_self, zero_mul] <;>
        congr 1 <;> simp only [max_def] <;> split_ifs <;> linarith
    _ = _ := by
      refine sum_bij' (fun x _ => x.1*x.2) (fun n _ => (n.minFac,n/n.minFac))
        (fun x hx => (mem_filter.mp hx).2.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro n hn
        have h := mem_filter.mp hn
        obtain ⟨h2,hlt⟩ := mem_Ico.mp h.1
        have hp := Nat.minFac_prime (show n ≠ 1 by omega)
        have he := Nat.minFac_le (by omega : 0 < n)
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hp.pos,he.trans hlt.le⟩,hp,h.2.2.2.2.1⟩,
          mem_Icc.mpr ⟨Nat.div_pos he hp.pos,(Nat.div_le_self _ _).trans hlt.le⟩⟩,?_⟩
        simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd n),and_true] using hn
      · rintro ⟨p,m⟩ hx
        have h := mem_filter.mp hx
        have hp := (mem_filter.mp (mem_product.mp h.1).1).2.1
        have he : (p*m).minFac = p := h.2.2
        simp only [he,Nat.mul_div_cancel_left m hp.pos]
      intro n _
      exact Nat.mul_div_cancel' (Nat.minFac_dvd n)

end
end CutRows


namespace CutRows
open PrimeVariation Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {N n k m p r h : ℕ} {z C : ℝ}

def B (N p m : ℕ) := min (Z N (p*m)) 2
lemma decreasing (hp : p.Prime) (hm : 1 ≤ m) (hpr : p ≤ r) : B N r m ≤ B N p m := by
  have h2 := hp.two_le.trans (Nat.le_mul_of_pos_right p hm)
  have hlog : 0 < log ↑(p*m) := log_pos (by exact_mod_cast h2)
  exact min_le_min (div_le_div_of_nonneg_left (log_natCast_nonneg N) hlog
    (log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_right m hpr))) le_rfl

lemma squeeze {s x y : ℝ} (hs : |s| = 1) :
    |max (s*x) 0 - max (s*y) 0| ≤ |x-y| := by
  have ht : |s*x-s*y| = |x-y| := by rw [← mul_sub, abs_mul, hs, one_mul]
  rw [← ht, max_def, max_def]
  split_ifs <;> exact abs_le.mpr ⟨by linarith [le_abs_self (s*x-s*y),neg_le_abs (s*x-s*y)],
    by linarith [le_abs_self (s*x-s*y),neg_le_abs (s*x-s*y)]⟩

set_option maxHeartbeats 2900000 in
lemma controls (hN : 1 ≤ N) (hk : 2 ≤ k) (hl : 1 ≤ log N) (hcut : log N ^ 60 ≤ (N:ℝ))
    (hb : 2*(h:ℝ) + 2 + 2*C*(1+k) ≤ 20 * log N) (hC : 0 ≤ C)
    (z : ℝ) (a : Fin h → Fin k → ℝ) (b c : Fin h → ℝ) (f : (Fin k → ℝ) → ℝ → ℝ)
    (hf : ∀ x v, box x v → |f x v| ≤ 1)
    (hlip : ∀ x v y u, box x v → box y u →
      (∀ j, ((∑ i, a j i*x i) + b j*v + c j < 0 ↔ (∑ i, a j i*y i) + b j*u + c j < 0) ∧
      ((∑ i, a j i*x i) + b j*v + c j ≤ 0 ↔ (∑ i, a j i*y i) + b j*u + c j ≤ 0)) →
      |f x v - f y u| ≤ C*(|v-u| + ∑ i, |x i - y i|))
    (s : ℝ) (hs : |s| = 1) : Rows N z (weight N k z f s) := by
  have hunit (p m : ℕ) : weight N k z f s p m ∈ Set.Icc (0:ℝ) 1 := by
    unfold weight
    split
    · rename_i hv
      refine ⟨le_max_right _ _, max_le ((le_abs_self _).trans ?_) zero_le_one⟩
      rw [abs_mul,hs,one_mul]
      exact hf _ _ (boxed hl hcut hv.1)
    exact ⟨le_rfl,zero_le_one⟩
  refine ⟨fun p _ m _ => ⟨(hunit p m).1, (hunit p m).2.trans (by norm_num)⟩,?_,?_⟩
  · intro p hp m hm hw
    have ha : active N k z m p := by by_contra h; exact hw (if_neg h)
    have hg := ((factors hN hk hp (mem_Icc.mp hm).1).mp ha).2
    have hp' : p < m.minFac := lt_of_not_ge fun e => hg.2.1 (Or.inl e)
    have hz := (mem_filter.mp hp).2.2.trans (Nat.cast_le.mpr hp'.le)
    exact ⟨(mem_Ico.mp (mem_filter.mp ha.1).1).2.le,
      hz.trans (Nat.cast_le.mpr (Nat.minFac_le (mem_Icc.mp hm).1)),
      fun d hd hd' => hz.trans (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hd.two_le hd'))⟩
  intro m hm
  let d := fun i : Fin k => off i.val
  let e := fun i : Fin k => slope N m i.val
  obtain ⟨V,hV,hchange⟩ := CutGeom.charges a b c d e
  let D := C*(1+k)
  have hD : 0 ≤ D := by unfold D; positivity
  let T := fun p => B N p m
  have hT (p : ℕ) : T p ∈ Set.Icc (0:ℝ) 2 :=
    ⟨le_min (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (by norm_num),
     min_le_right _ _⟩
  let R := fun p => (switches N m p : ℝ) + V (T p) + D*(2-T p)
  refine ⟨R, ?_, ?_⟩
  · intro p hp
    have hsw : (switches N m p : ℝ) ≤ 2 * N.primeFactors.card + 2 := by exact_mod_cast switches_le N m p
    have hd : D*(2-T p) ≤ D*2 := mul_le_mul_of_nonneg_left (sub_le_self _ (hT p).1) hD
    unfold R
    refine ⟨add_nonneg (add_nonneg (by positivity) (hV _).1)
      (mul_nonneg hD (sub_nonneg.mpr (hT p).2)),?_⟩
    unfold D at hd ⊢
    linarith only [hsw,hd,(hV (T p)).2,few_factors hN,hb,hl]
  intro p hp r hr hpr
  have htp : T r ≤ T p := decreasing (mem_filter.mp hp).2.1 (mem_Icc.mp hm).1 hpr
  obtain ⟨hv,hc⟩ := hchange (T p) (T r) htp
  obtain ⟨hsw,hgood⟩ := switches_mono hpr N m
  have hsw' : (switches N m p:ℝ) ≤ switches N m r := by exact_mod_cast hsw
  have hbase : D*(T p - T r) ≤ R r - R p := by unfold R; linarith only [hv,hsw']
  have hnn := mul_nonneg hD (sub_nonneg.mpr htp)
  by_cases large : 1 ≤ R r - R p
  · exact abs_le.mpr ⟨by linarith [(hunit p m).1,(hunit r m).2],
      by linarith [(hunit p m).2,(hunit r m).1]⟩
  have heq : switches N m p = switches N m r := by
    by_contra hne
    have he : (switches N m p:ℝ) + 1 ≤ switches N m r := by exact_mod_cast lt_of_le_of_ne hsw hne
    unfold R at large
    linarith only [hnn,he,hv,large]
  have hh : V (T r) < V (T p) + 1 := by
    unfold R at large
    linarith only [hnn,hsw',large]
  have hi : active N k z m p ↔ active N k z m r := by
    rw [factors hN hk hp (mem_Icc.mp hm).1, factors hN hk hr (mem_Icc.mp hm).1,hgood heq]
  by_cases hap : active N k z m p
  · have har := hi.mp hap
    have bp := boxed hl hcut hap.1
    have br := boxed hl hcut har.1
    have tp : T p = Z N (p*m) := min_eq_left bp.2.2
    have tr : T r = Z N (r*m) := min_eq_left br.2.2
    have xp (i : Fin k) : X k (p*m) i = d i + e i*T p := by
      rw [tp]; exact model hl (mem_filter.mp hp).2.1 (mem_Icc.mp hm).1 hap.2 i
    have xr (i : Fin k) : X k (r*m) i = d i + e i*T r := by
      rw [tr]; exact model hl (mem_filter.mp hr).2.1 (mem_Icc.mp hm).1 har.2 i
    have hsign := hc hh
    have hbound := hlip _ _ _ _ bp br (by
      intro j
      rw [← tp, ← tr]
      simp_rw [xp,xr]
      exact hsign j)
    have hsum : (∑ i, |X k (p*m) i - X k (r*m) i|) ≤ k*(T p-T r) := by
      calc
        _ ≤ ∑ _i : Fin k, (T p-T r) := by
          refine sum_le_sum fun i _ => ?_
          rw [xp, xr, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr htp)]
          exact mul_le_of_le_one_left (sub_nonneg.mpr htp) (slope_bound hl hm i.val)
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    unfold weight
    rw [if_pos hap,if_pos har]
    refine (squeeze hs).trans (hbound.trans (le_trans ?_ hbase))
    rw [←tp,←tr,abs_of_nonneg (sub_nonneg.mpr htp)]
    unfold D
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [hsum]) hC
  unfold weight
  rw [if_neg hap,if_neg (mt hi.mpr hap),sub_zero,abs_zero]
  exact hnn.trans hbase
end
end CutRows

open Filter Real
set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.RoughCutPrimeVariationRows : (by
  classical
  exact
    ∀ k h : ℕ, 2 ≤ k → ∀ η C : ℝ, 0 < η → η ≤ 1/100 → 0 ≤ C →
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
    let L := Real.log N
    let z := (N:ℝ)^η
    let P := (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ z ≤ p)
    let A := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ n.primeFactorsList.length = k ∧ z ≤ n.minFac ∧
      (N:ℝ) ≤ (n:ℝ)*L^3 ∧ (N:ℝ) ≤ ((N-n:ℕ):ℝ)*L^3)
    let box := fun (x : Fin k → ℝ) (v : ℝ) =>
      (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧ v ∈ Set.Icc (1:ℝ) 2
    let X := fun (n : ℕ) (i : Fin k) =>
      Real.log ((n.primeFactorsList.getD i.val 1:ℕ):ℝ) / Real.log n
    let Z := fun n : ℕ => L / Real.log n
    let Row := fun (w : ℕ → ℕ → ℝ) =>
      (∀ p ∈ P, ∀ m ∈ Finset.Icc 1 N, w p m ∈ Set.Icc (0:ℝ) 4) ∧
      (∀ p ∈ P, ∀ m ∈ Finset.Icc 1 N, w p m ≠ 0 →
        p*m ≤ N ∧ z ≤ m ∧ ∀ d : ℕ, d.Prime → d ∣ m → z ≤ d) ∧
      (∀ m ∈ Finset.Icc 1 N, ∃ V : ℕ → ℝ,
        (∀ p ∈ P, V p ∈ Set.Icc (0:ℝ) (32*L)) ∧
        ∀ p ∈ P, ∀ r ∈ P, p ≤ r → |w p m - w r m| ≤ V r - V p)
    ∀ (a : Fin h → Fin k → ℝ) (b c : Fin h → ℝ) (f : (Fin k → ℝ) → ℝ → ℝ),
    let cut := fun (j : Fin h) (x : Fin k → ℝ) (v : ℝ) =>
      (∑ i, a j i*x i) + b j*v + c j
    (∀ x v, box x v → |f x v| ≤ 1) →
    (∀ x v y u, box x v → box y u →
      (∀ j, (cut j x v < 0 ↔ cut j y u < 0) ∧ (cut j x v ≤ 0 ↔ cut j y u ≤ 0)) →
      |f x v - f y u| ≤ C*(|v-u| + ∑ i, |x i - y i|)) →
    let W := fun n => f (X n) (Z n)
    let w := fun (s : ℝ) (p m : ℕ) =>
      if p*m ∈ A ∧ (p*m).minFac = p then max (s*W (p*m)) 0 else 0
    Row (w 1) ∧ Row (w (-1)) ∧
    ∀ F : ℕ → ℝ,
      (∑ n ∈ A, W n * F n) =
        ∑ p ∈ P, ∑ m ∈ Finset.Icc 1 N, (w 1 p m - w (-1) p m) * F (p*m)) := by
  classical
  intro k h hk η C _ _ hC
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1,PrimeVariation.log_cut (by norm_num : (0:ℝ) < 1),
    hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (2*(h:ℝ)+2+2*C*(1+k)))] with N hN hcut hl hb
  intro _ L z P A box X Z Row a b c f cut hf hlip W w
  have hc : log N ^ 60 ≤ (N:ℝ) := by simpa using hcut.1
  change 1 ≤ log N at hl
  change 2*(h:ℝ)+2+2*C*(1+k) ≤ log N at hb
  have hrow := CutRows.controls hN hk hl hc (by linarith only [hb,hl]) hC z a b c f hf hlip
  have hp := hrow 1 (by norm_num)
  have hm := hrow (-1) (by norm_num)
  exact ⟨⟨hp.unit,hp.support,hp.variation⟩,⟨hm.unit,hm.support,hm.variation⟩,
    CutRows.recover N k z f⟩

