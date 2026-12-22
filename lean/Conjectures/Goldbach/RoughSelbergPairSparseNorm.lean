import Mathlib
import Conjectures.Goldbach.RoughDivisorIdealSieveWeights
open Finset Real
noncomputable section
namespace SparseRows
def tau (n : ℕ) := (n.divisors.card : ℝ)
def M (N : ℕ) := 1 + Real.log N
lemma oneM {N : ℕ} (h : 1 ≤ N) : 1 ≤ M N :=
  le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr h))
lemma tp {i : ℕ} (hi : 1 ≤ i) : 1 ≤ tau i := by
  apply Nat.one_le_cast.mpr
  exact card_pos.mpr ⟨i,Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩⟩
lemma tphi {i : ℕ} (hi : 1 ≤ i) : (i:ℝ) ≤ tau i * i.totient := by
  have h : i ≤ i.divisors.card * i.totient := calc
    i = ∑ d ∈ i.divisors, d.totient := (Nat.sum_totient i).symm
    _ ≤ ∑ _d ∈ i.divisors, i.totient := sum_le_sum fun d hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hi) (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp
  unfold tau
  exact_mod_cast h
lemma mult_bound {N d : ℕ} (hd : 1 ≤ d) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (Z : ℝ) (h : (∑ j ∈ Icc 1 (N / d), w (d*j)) ≤ Z) :
    (∑ n ∈ (Icc 1 N).filter (d ∣ ·), w n) ≤ Z := by
  refine le_trans (sum_le_sum_of_injOn (fun n => n / d) ?_ ?_ ?_ (fun a _ _ => hw (d*a))) h
  · intro a ha b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (d*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,had⟩ := mem_filter.mp ha
    obtain ⟨ha,hb⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha had) hd, Nat.div_le_div_right hb⟩
  · intro a ha
    rw [Nat.mul_div_cancel' (mem_filter.mp ha).2]
def Moment (N : ℕ) : Prop :=
  ∀ r : ℕ, (∑ n ∈ Icc 1 N, tau n ^ r / (n:ℝ)) ≤ M N ^ (2^r:ℕ)
lemma tmul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have h : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro k hk
    obtain ⟨hk,hne⟩ := Nat.mem_divisors.mp hk
    obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hk
    exact mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hi,left_ne_zero_of_mul hne⟩,
       Nat.mem_divisors.mpr ⟨hj,right_ne_zero_of_mul hne⟩⟩,rfl⟩
  have ht := (card_le_card h).trans card_image_le
  rw [card_product] at ht
  unfold tau
  exact_mod_cast ht
lemma allMoments (N : ℕ) (hn : 1 ≤ N) : Moment N := by
  intro r
  induction r with
  | zero => simpa [harmonic_eq_sum_Icc,M] using harmonic_le_one_add_log N
  | succ r ih =>
    let w := fun i : ℕ => tau i ^ r / (i:ℝ)
    have hw (n : ℕ) : 0 ≤ w n := by unfold w tau; positivity
    let I := Icc 1 N
    have hc (n : ℕ) (hn : n ∈ I) : I.filter (· ∣ n) = n.divisors := by
      have h := mem_Icc.mp hn
      ext i
      simp only [I,mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun x => ⟨x.2,by omega⟩,fun x =>
        ⟨⟨Nat.pos_of_dvd_of_pos x.1 h.1,(Nat.le_of_dvd h.1 x.1).trans h.2⟩,x.1⟩⟩
    calc
      _ = ∑ n ∈ I, ∑ d ∈ I, if d ∣ n then w n else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_filter,hc i hi]
        simp [w,tau,pow_succ',mul_div_assoc]
      _ ≤ ∑ d ∈ I, w d * M N ^ (2^r:ℕ) := by
        rw [sum_comm]
        refine sum_le_sum fun d hd => ?_
        rw [← sum_filter]
        apply mult_bound (mem_Icc.mp hd).1 w hw
        have h0 : (∑ i ∈ Icc 1 (N/d), w i) ≤ M N ^ (2^r:ℕ) := le_trans
          (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self ..))
            (fun _ _ _ => hw _)) ih
        apply le_trans _ (mul_le_mul_of_nonneg_left h0 (hw d))
        rw [mul_sum]
        refine sum_le_sum fun j hj => ?_
        unfold w
        rw [div_mul_div_comm,Nat.cast_mul]
        exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (by unfold tau; positivity)
          (tmul d j) r).trans_eq (mul_pow _ _ _)) (by positivity)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ 2, pow_mul,sq]
        have h : 0 ≤ M N := by have := oneM hn; linarith only [this]
        exact mul_le_mul_of_nonneg_right ih (by positivity)


def D (N R : ℕ) := (Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ (d : ℕ) := ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)
def Z (N R : ℕ) := ∑ k ∈ D N R, (ψ k)⁻¹
def c (N R d : ℕ) := (ArithmeticFunction.moebius d : ℝ) * (d.totient : ℝ) / Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
def hits (N u q : ℕ) := (((Ico 1 N).filter (fun n : ℕ => u ∣ n ∧ q ∣ N-n)).card : ℝ)
def P (N R T u : ℕ) := ∑ d ∈ D N R, ∑ e ∈ D N T,
        |c N R d * c N T e| *
          (hits N u (Nat.lcm d e) + (N : ℝ) / ((u : ℝ) * (Nat.lcm d e).totient))
def F (N : ℕ) (a : ℕ → ℝ) (x : ℕ) :=
  Real.sqrt (∑ g ∈ Icc 1 (N / x), (a (g*x))^2 / (g : ℝ))
def normM (N : ℕ) (a : ℕ → ℝ) :=
  ∑ x ∈ Icc 1 N, F N a x / (x : ℝ)

lemma mu_pair {d k : ℕ} (h : Squarefree k) (hd : d ∣ k) :
    (ArithmeticFunction.moebius (k/d) : ℝ) * (ArithmeticFunction.moebius k : ℝ) =
      (ArithmeticFunction.moebius d : ℝ) := by
  have he := Nat.mul_div_cancel' hd
  have hco : d.Coprime (k/d) := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.isUnit_iff]
    apply h
    exact (Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)).trans (dvd_of_eq he)
  have hm : ArithmeticFunction.moebius k =
      ArithmeticFunction.moebius d * ArithmeticFunction.moebius (k/d) :=
    (congrArg ArithmeticFunction.moebius he.symm).trans
      (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hco)
  have hs : (ArithmeticFunction.moebius (k/d) : ℝ)^2 = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree (h.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hm,Int.cast_mul,mul_left_comm,← sq,hs,mul_one]
lemma weight {N R : ℕ} (he : Even N) (hr : 1 ≤ R) (d : ℕ) (hd : d ∈ D N R) :
    |c N R d| ≤ 1 := by
  have h1 : 1 ∈ D N R := by simp [D,hr]
  have hD : ∀ j ∈ D N R, 0 < j ∧ Odd j ∧ Squarefree j ∧ ∀ i : ℕ, i ∣ j → i ∈ D N R := by
    intro j hj
    obtain ⟨h,hf,hc⟩ := mem_filter.mp hj
    obtain ⟨hp,hj⟩ := mem_Icc.mp h
    refine ⟨hp,Nat.coprime_two_right.mp (hc.of_dvd_right (even_iff_two_dvd.mp he)),hf,?_⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hi hp,
      (Nat.le_of_dvd hp hi).trans hj⟩,hf.squarefree_of_dvd hi,hc.of_dvd_left hi⟩
  have hb := (Conjectures.Goldbach.RoughDivisorIdealSieveWeights (D N R) h1 hD).2.2.1 d hd
  simp only [one_div] at hb
  apply le_trans (le_of_eq (congrArg abs ?_)) hb
  unfold c
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hm := mu_pair (mem_filter.mp (mem_filter.mp hk).1).2.1 (mem_filter.mp hk).2
  change _ = (d.totient : ℝ) * ((ArithmeticFunction.moebius (k / d) : ℝ) *
    ((ArithmeticFunction.moebius k : ℝ) / (ψ k * Z N R)))
  simp only [div_eq_mul_inv,mul_inv_rev]
  rw [← hm]
  ring
lemma ppos (N R T u : ℕ) : 0 ≤ P N R T u := by unfold P hits; positivity
lemma tpos (n : ℕ) : 0 ≤ tau n := by unfold tau; positivity
lemma fp (N : ℕ) (a : ℕ → ℝ) (x : ℕ) : 0 ≤ F N a x := sqrt_nonneg _

lemma pair (N R T q : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ D N R, ∑ e ∈ D N T, if Nat.lcm d e ∣ q then (1:ℝ) else 0) ≤ tau q ^ 2 := by
  rw [← sum_product']
  have hs : (D N R ×ˢ D N T).filter (fun x => Nat.lcm x.1 x.2 ∣ q) ⊆
      q.divisors ×ˢ q.divisors := by
    intro x hx
    obtain ⟨ha,hb⟩ := Nat.lcm_dvd_iff.mp (mem_filter.mp hx).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,by omega⟩,Nat.mem_divisors.mpr ⟨hb,by omega⟩⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h := card_le_card hs
  rw [card_product] at h
  unfold tau
  rw [sq]
  exact_mod_cast h
lemma phiCost {N R T : ℕ} (hn : 1 ≤ N) (hr : R*T ≤ N) :
    (∑ d ∈ D N R, ∑ e ∈ D N T, (↑(Nat.lcm d e).totient : ℝ)⁻¹) ≤ M N ^ 8 := by
  let I := Icc 1 N
  have h (d : ℕ) (hd : d ∈ D N R) (e : ℕ) (he : e ∈ D N T) : Nat.lcm d e ∈ I := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hd).1
    obtain ⟨h3,h4⟩ := mem_Icc.mp (mem_filter.mp he).1
    exact mem_Icc.mpr ⟨Nat.lcm_pos h1 h3,
      (Nat.lcm_le_mul h1 h3).trans ((Nat.mul_le_mul h2 h4).trans hr)⟩
  calc
    _ = ∑ q ∈ I, ∑ d ∈ D N R, ∑ e ∈ D N T,
        if q = Nat.lcm d e then ((q.totient:ℝ)⁻¹) else 0 := by
          rw [sum_comm (s := I)]
          refine sum_congr rfl fun d hd => ?_
          rw [sum_comm (s := I)]
          refine sum_congr rfl fun e he => ?_
          simp [h d hd e he]
    _ ≤ ∑ q ∈ I, tau q ^ 3 / (q:ℝ) := by
      refine sum_le_sum fun q hq => ?_
      have hp := (mem_Icc.mp hq).1
      have hf := Nat.totient_pos.mpr hp
      calc
        _ ≤ (∑ d ∈ D N R, ∑ e ∈ D N T, if Nat.lcm d e ∣ q then (1:ℝ) else 0) *
            (q.totient:ℝ)⁻¹ := by
          simp only [sum_mul]
          refine sum_le_sum fun d _ => sum_le_sum fun e _ => ?_
          by_cases he : q = Nat.lcm d e
          · subst q; simp
          simp only [ite_eq_right he]
          split <;> positivity
        _ ≤ tau q ^ 2 * (tau q / (q:ℝ)) := by
          have hh : ((q.totient:ℝ)⁻¹) ≤ tau q / (q:ℝ) := by
            rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
            exact tphi hp
          exact mul_le_mul (pair N R T q hp) hh (by positivity) (sq_nonneg _)
        _ = _ := by ring
    _ ≤ _ := allMoments N hn 3
lemma row {N R T : ℕ} (hn : 1 ≤ N) (he : Even N) (hr : 1 ≤ R) (ht : 1 ≤ T)
    (hrt : R*T ≤ N) (u : ℕ) :
    P N R T u ≤ (∑ n ∈ Ico 1 N, if u ∣ n then tau (N-n)^2 else 0) +
      (N:ℝ) / u * M N ^ 8 := by
  calc
    _ ≤ ∑ d ∈ D N R, ∑ e ∈ D N T,
        (hits N u (Nat.lcm d e) + (N : ℝ) / ((u : ℝ) * (Nat.lcm d e).totient)) := by
      refine sum_le_sum fun d hd => sum_le_sum fun e he' => ?_
      apply mul_le_of_le_one_left (by unfold hits; positivity)
      rw [abs_mul]
      exact mul_le_one₀ (weight he hr d hd) (abs_nonneg _) (weight he ht e he')
    _ ≤ _ := by
      simp only [sum_add_distrib]
      apply add_le_add
      · have eq (q : ℕ) : hits N u q =
            ∑ n ∈ Ico 1 N, if u ∣ n ∧ q ∣ N-n then (1:ℝ) else 0 := by
          simp [hits, ← sum_filter]
        simp only [eq]
        rw [show (∑ d ∈ D N R, ∑ e ∈ D N T, ∑ n ∈ Ico 1 N, if u ∣ n ∧ Nat.lcm d e ∣ N-n then (1:ℝ) else 0) =
            ∑ n ∈ Ico 1 N, ∑ d ∈ D N R, ∑ e ∈ D N T, if u ∣ n ∧ Nat.lcm d e ∣ N-n then (1:ℝ) else 0 by
          rw [sum_comm (s := Ico 1 N)]
          exact sum_congr rfl fun d _ => sum_comm]
        refine sum_le_sum fun n hn' => ?_
        by_cases hu : u ∣ n
        · simp only [hu,true_and,if_true]
          exact pair N R T (N-n) (by have := mem_Ico.mp hn'; omega)
        simp [hu]
      · apply le_trans _ (mul_le_mul_of_nonneg_left (phiCost hn hrt) (show (0:ℝ) ≤ N / (u:ℝ) by positivity))
        simp only [mul_sum, div_eq_mul_inv]
        exact le_of_eq (by simp [mul_inv_rev,mul_assoc,mul_comm])

def v (N : ℕ) (a : ℕ → ℝ) (x g : ℕ) :=
  if g ≤ N / x then |a (g*x)| / Real.sqrt g / x else 0
lemma vp (N : ℕ) (a : ℕ → ℝ) (x g : ℕ) : 0 ≤ v N a x g := by
  unfold v;split <;> positivity
lemma vf (N : ℕ) (a : ℕ → ℝ) (x : ℕ) :
    Real.sqrt (∑ g ∈ Icc 1 N, (v N a x g)^2) = F N a x / x := by
  have h (g : ℕ) : (v N a x g)^2 =
      (if g ≤ N/x then a (g*x)^2 / g else (0:ℝ)) / (x:ℝ)^2 := by
    unfold v
    split <;> simp [div_pow,sq_abs]
  simp only [h,← sum_div,← sum_filter]
  have hh : (Icc 1 N).filter (fun g => g ≤ N/x) = Icc 1 (N/x) := by
    ext g
    simp only [mem_filter,mem_Icc]
    have := Nat.div_le_self N x
    omega
  rw [hh, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rfl
lemma kernel (N : ℕ) (a : ℕ → ℝ) :
    (∑ u ∈ Icc 1 N, ∑ t ∈ Icc 1 N, |a u| * |a t| / (Nat.lcm u t : ℝ)) ≤
      normM N a ^ 2 := by
  let I := Icc 1 N
  let enc := fun p : ℕ × ℕ =>
    let g := p.1.gcd p.2
    (p.1 / g, p.2 / g, g)
  have henc (p : ℕ × ℕ) : ((enc p).2.2 * (enc p).1, (enc p).2.2 * (enc p).2.1) = p :=
    Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)) (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..))
  calc
    _ ≤ ∑ x ∈ I, ∑ y ∈ I, ∑ g ∈ I, v N a x g * v N a y g := by
      have he (x : ℕ) : (∑ y ∈ I, ∑ g ∈ I, v N a x g * v N a y g) =
          ∑ z ∈ I ×ˢ I, v N a x z.2 * v N a z.1 z.2 := (sum_product' ..).symm
      simp only [he]
      rw [← sum_product',← sum_product' (s := I) (t := I ×ˢ I)]
      refine sum_le_sum_of_injOn enc ?_ ?_ ?_ (fun _ _ _ => mul_nonneg (vp ..) (vp ..))
      · exact fun p _ q _ he => (henc p).symm.trans (by rw [he];exact henc q)
      · rintro _ hh
        obtain ⟨⟨u,t⟩,h,rfl⟩ := mem_image.mp hh
        obtain ⟨hu,ht⟩ := mem_product.mp h
        obtain ⟨hu,hu'⟩ := mem_Icc.mp hu
        obtain ⟨ht,ht'⟩ := mem_Icc.mp ht
        have hg := Nat.gcd_pos_of_pos_left t (show 0 < u from hu)
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u t)) hg,
            (Nat.div_le_self ..).trans hu'⟩,mem_product.mpr
            ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_right u t)) hg,
            (Nat.div_le_self ..).trans ht'⟩,mem_Icc.mpr ⟨hg,(Nat.le_of_dvd hu (Nat.gcd_dvd_left u t)).trans hu'⟩⟩⟩
      · rintro ⟨u,t⟩ h
        obtain ⟨hu,ht⟩ := mem_product.mp h
        obtain ⟨hu,hu'⟩ := mem_Icc.mp hu
        obtain ⟨ht,ht'⟩ := mem_Icc.mp ht
        let g := u.gcd t
        let x := u/g
        let y := t/g
        have hg : 0 < g := Nat.gcd_pos_of_pos_left t hu
        have hx : 0 < x := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u t)) hg
        have hy : 0 < y := Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_right u t)) hg
        have hux : g*x = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
        have hty : g*y = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
        have hl : u.lcm t = g*x*y := by
          apply Nat.eq_of_mul_eq_mul_left hg
          calc
            _ = u*t := Nat.gcd_mul_lcm ..
            _ = (g*x)*(g*y) := by rw [hux,hty]
            _ = _ := by ring
        change |a u| * |a t| / (u.lcm t:ℝ) ≤ v N a x g * v N a y g
        unfold v
        rw [ite_eq_left ((Nat.le_div_iff_mul_le hx).mpr (hux.trans_le hu')),
            ite_eq_left ((Nat.le_div_iff_mul_le hy).mpr (hty.trans_le ht')),hux,hty,hl]
        push_cast
        have hh : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt (by positivity)
        apply le_of_eq
        rw [div_mul_div_comm, div_mul_div_comm,hh]
        ring
    _ ≤ _ := by
      unfold normM
      rw [sq,sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      simpa only [vf] using Real.sum_mul_le_sqrt_mul_sqrt (Icc 1 N) (v N a x) (v N a y)

def fsum (N : ℕ) (a : ℕ → ℝ) (n : ℕ) :=
  ∑ u ∈ Icc 1 N, if u ∣ n then |a u| else 0
lemma fsum2 (N : ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ Ico 1 N, fsum N a n ^ 2) ≤ (N:ℝ) * normM N a ^ 2 := by
  let I := Icc 1 N
  have hh (u t : ℕ) (hu : u ∈ I) (ht : t ∈ I) :
      (∑ n ∈ I, (if u ∣ n then |a u| else 0) * (if t ∣ n then |a t| else 0)) ≤
        (N:ℝ) * (|a u| * |a t| / (u.lcm t:ℝ)) := by
    have hlt := Nat.lcm_pos (mem_Icc.mp hu).1 (mem_Icc.mp ht).1
    have hx (n : ℕ) : (if u ∣ n then |a u| else 0) * (if t ∣ n then |a t| else 0) =
        if u.lcm t ∣ n then |a u| * |a t| else 0 := by
      simp only [Nat.lcm_dvd_iff]
      split_ifs <;> grind
    simp only [hx, ← sum_filter]
    apply mult_bound hlt (fun _ => |a u| * |a t|) (fun _ => by positivity)
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := N) (n := u.lcm t))
      (by positivity : (0:ℝ) ≤ |a u| * |a t|)).trans_eq (by ring)
  have hs : Ico 1 N ⊆ I := Ico_subset_Icc_self
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (kernel N a) (Nat.cast_nonneg N))
  unfold fsum
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun u hu => ?_
  rw [sum_comm]
  exact sum_le_sum fun t ht => by simpa only [mul_comm] using hh u t hu ht
lemma t4 {N : ℕ} (hn : 1 ≤ N) :
    (∑ n ∈ Ico 1 N, (tau (N-n)^2)^2) ≤ (N:ℝ) * (M N ^ 8)^2 := by
  have hp : (∑ i ∈ Icc 1 N, tau i ^ 4 / i) ≤ M N ^ (16:ℕ) := allMoments N hn 4
  rw [← pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N))
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun n => N-n) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro i hi j hj h
    have hi' := mem_Ico.mp hi
    have hj' := mem_Ico.mp hj
    change N-i = N-j at h
    omega
  · rintro _ hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have := mem_Ico.mp hi
    rw [mem_Icc];omega
  · intro i hi
    have hi' := mem_Ico.mp hi
    have hpos : 0 < N-i := by omega
    rw [← pow_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [mul_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le N i)) (by unfold tau; positivity)
lemma hitCost {N : ℕ} (hn : 1 ≤ N) (a : ℕ → ℝ) :
    (∑ u ∈ Icc 1 N, |a u| * (∑ n ∈ Ico 1 N, if u ∣ n then tau (N-n)^2 else 0)) ≤
      (N:ℝ) * M N ^ 8 * normM N a := by
  simp only [mul_sum]
  rw [sum_comm]
  have h0 : 0 ≤ normM N a := by unfold normM F;positivity
  calc
    _ = ∑ n ∈ Ico 1 N, fsum N a n * (tau (N-n)^2) := by
      simp only [fsum,sum_mul,ite_mul,mul_ite,zero_mul,mul_zero]
    _ ≤ _ := by
      apply le_trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
      apply le_trans (mul_le_mul (Real.sqrt_le_sqrt (fsum2 N a)) (Real.sqrt_le_sqrt (t4 hn))
        (by positivity) (by positivity))
      rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq h0,Real.sqrt_sq (by positivity)]
      exact le_of_eq (by rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]; ring)

lemma selfF (N : ℕ) (a : ℕ → ℝ) (x : ℕ) (hx : x ∈ Icc 1 N) : |a x| ≤ F N a x := by
  obtain ⟨hp,hn⟩ := mem_Icc.mp hx
  have h : (1:ℕ) ∈ Icc 1 (N/x) := mem_Icc.mpr ⟨le_rfl,Nat.div_pos hn hp⟩
  have hh := single_le_sum (f := fun g : ℕ => a (g*x)^2 / (g:ℝ))
    (fun _ _ => by positivity) h
  simpa only [F,one_mul,Nat.cast_one,div_one,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hh
lemma first {N R T : ℕ} (hn : 1 ≤ N) (he : Even N) (hr : 1 ≤ R) (ht : 1 ≤ T)
    (hrt : R*T ≤ N) (a : ℕ → ℝ) :
    (∑ u ∈ Icc 1 N, |a u| * P N R T u) ≤ 3 * (N:ℝ) * M N ^ 8 * normM N a := by
  have h0 : 0 ≤ normM N a := by unfold normM F;positivity
  calc
    _ ≤ ∑ u ∈ Icc 1 N, |a u| * ((∑ n ∈ Ico 1 N, if u ∣ n then tau (N-n)^2 else 0) +
        (N:ℝ) / u * M N ^ 8) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (row hn he hr ht hrt u) (abs_nonneg _)
    _ ≤ N * M N ^ 8 * normM N a + N * M N ^ 8 * normM N a := by
      simp only [mul_add,sum_add_distrib]
      apply add_le_add (hitCost hn a)
      unfold normM
      rw [mul_sum]
      refine sum_le_sum fun x hx => ?_
      calc
        _ = (N:ℝ) * M N ^ 8 * (|a x| / x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (selfF N a x hx) (by positivity)) (by positivity)
    _ ≤ _ := by linarith [show 0 ≤ (N:ℝ) * M N ^ 8 * normM N a by positivity]
lemma cube_norm {N : ℕ} (hn : 1 ≤ N) :
    normM N (fun x => tau x ^ 3) ≤ M N ^ 40 := by
  have hm := allMoments N hn
  have hl : 0 ≤ M N := le_trans zero_le_one (oneM hn)
  have hs (x : ℕ) :
      F N (fun j => tau j ^ 3) x ≤ tau x ^ 3 * M N ^ 32 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (pow_nonneg (tpos x) _) (by positivity),?_⟩
    rw [mul_pow,← pow_mul,← pow_mul]
    have hh : (∑ g ∈ Icc 1 (N/x), tau g ^ 6 / (g:ℝ)) ≤ M N ^ (64:ℕ) :=
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self ..))
        (fun _ _ _ => by positivity)).trans (hm 6)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (show 0 ≤ tau x ^ 6 by positivity))
    rw [mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [← pow_mul, ← mul_div_assoc,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tpos _) ((tmul g x).trans_eq (mul_comm ..)) _) (by positivity)
  calc
    _ ≤ ∑ x ∈ Icc 1 N, tau x ^ 3 / x * M N ^ 32 := by
      refine sum_le_sum fun x _ => ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hs x) (by positivity)
    _ ≤ M N ^ 8 * M N ^ 32 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hm 3) (by positivity)
    _ = _ := (pow_add _ 8 32).symm
lemma second {N R T : ℕ} (hn : 1 ≤ N) (he : Even N) (hr : 1 ≤ R) (ht : 1 ≤ T)
    (hrt : R*T ≤ N) (W : ℝ) (_hw : 0 < W) :
    Real.sqrt W * (∑ u ∈ (Icc 1 N).filter (fun u => W < tau u ^ 2), tau u ^ 2 * P N R T u) ≤
        3 * (N : ℝ) * M N ^ 48 := by
  rw [mul_sum]
  calc
    _ ≤ ∑ u ∈ Icc 1 N, |tau u ^ 3| * P N R T u := by
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun u _ _ => mul_nonneg (abs_nonneg _) (ppos ..)))
      intro u hu
      have h : Real.sqrt W ≤ tau u := (Real.sqrt_le_iff.mpr ⟨tpos _, (mem_filter.mp hu).2.le⟩)
      rw [← mul_assoc, abs_of_nonneg (pow_nonneg (tpos _) _),pow_succ' (tau u) 2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (ppos ..)
    _ ≤ 3 * (N:ℝ) * M N ^ 8 * normM N (fun u => tau u ^ 3) := first hn he hr ht hrt _
    _ ≤ _ := by
      rw [show (48:ℕ) = 8+40 by decide,pow_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (cube_norm hn) (by positivity)

end SparseRows
end
open SparseRows

theorem Conjectures.Goldbach.RoughSelbergPairSparseNorm : (by
  classical
  exact
    let D := fun N R : ℕ => (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)
    let Z := fun N R : ℕ => ∑ k ∈ D N R, (ψ k)⁻¹
    let c := fun N R d : ℕ => (ArithmeticFunction.moebius d : ℝ) * (d.totient : ℝ) / Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
    let τ := fun u : ℕ => (u.divisors.card : ℝ)
    ∀ N R T : ℕ, 2 ≤ N → Even N → 1 ≤ R → 1 ≤ T → R*T ≤ N →
    let I := Finset.Icc 1 N
    let L := 1 + Real.log N
    let hits := fun u q : ℕ =>
      (((Finset.Ico 1 N).filter (fun n : ℕ => u ∣ n ∧ q ∣ N-n)).card : ℝ)
    let P := fun u : ℕ =>
      ∑ d ∈ D N R, ∑ e ∈ D N T,
        |c N R d * c N T e| *
          (hits u (Nat.lcm d e) + (N : ℝ) / ((u : ℝ) * (Nat.lcm d e).totient))
    let M := fun α : ℕ → ℝ =>
      ∑ x ∈ I, Real.sqrt (∑ g ∈ Finset.Icc 1 (N / x), (α (g*x))^2 / (g : ℝ)) / (x : ℝ)
    (∀ α : ℕ → ℝ, (∑ u ∈ I, |α u| * P u) ≤ 3 * (N : ℝ) * L^8 * M α) ∧
    (∀ W : ℝ, 0 < W →
      Real.sqrt W * (∑ u ∈ I.filter (fun u : ℕ => W < τ u ^ 2), τ u ^ 2 * P u) ≤
        3 * (N : ℝ) * L^48)) := by
  classical
  dsimp only
  intro N R T hn he hr ht hrt
  exact ⟨first (by omega : 1 ≤ N) he hr ht hrt, second (by omega : 1 ≤ N) he hr ht hrt⟩
