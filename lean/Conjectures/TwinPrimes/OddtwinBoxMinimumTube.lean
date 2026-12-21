import Mathlib
import Conjectures.TwinPrimes.FqtShortDivisorGeneratingSeries.Singular

/-
We use the verified FqtShortDivisorGeneratingSeries modules for monic
polynomial counts and convergence and positivity of the Euler products.

The finite upper-bound sieve below tests centered products with total degree
at most 4z. Orthogonality costs 8z degrees in a progression. A nonzero term
forces two coprime rough divisors with degrees within sqrt n of one another.
Sieve each divisor separately and then sieve the remaining pair jointly in
its CRT progression. This gives four factors of 1/(z+1) and only O(n^(3/2))
degree pairs. At each fixed cutoff ratio the label sums are uniformly bounded.
-/

open Finset
namespace TubeSieve
noncomputable section
open scoped Classical

variable {ι X : Type} [DecidableEq ι]

def bit (p : Prop) : ℝ := if p then 1 else 0
def vol (d : ι → ℕ) (t : Finset ι) := ∑ i ∈ t, d i
def independent (s : Finset X) (P : Finset ι) (d : ι → ℕ) (M : ℕ)
    (H : X → ι → Prop) (g : ι → ℝ) :=
  ∀ t ⊆ P, vol d t ≤ M →
    (∑ x ∈ s, ∏ i ∈ t, bit (H x i)) = (s.card:ℝ) * ∏ i ∈ t, g i

lemma expand {s : Finset X} {P : Finset ι} {d : ι → ℕ} {M : ℕ}
    {H : X → ι → Prop} {g : ι → ℝ} (h : independent s P d M H g)
    {t : Finset ι} (ht : t ⊆ P) (hd : vol d t ≤ M) (f : ι → Prop → ℝ) :
    (∑ x ∈ s, ∏ i ∈ t, f i (H x i)) =
      (s.card:ℝ) * ∏ i ∈ t, (g i * f i True + (1-g i)*f i False) := by
  let b i := f i True - f i False
  have ex i p : f i p = b i * bit p + f i False := by
    by_cases hp : p
    · rw [show p = True from propext (iff_true_intro hp)]
      simp [bit,b]
    · rw [show p = False from propext (iff_false_intro hp)]
      simp [bit]
  have ex' i : g i * f i True + (1-g i)*f i False = b i * g i + f i False := by
    unfold b; ring
  conv_lhs =>
    arg 2
    ext x
    rw [prod_congr rfl (fun i (_ : i ∈ t) => ex i (H x i))]
  simp_rw [ex',prod_add,prod_mul_distrib]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hl := mem_powerset.mp ha
  have hh := h a (hl.trans ht) ((sum_le_sum_of_subset hl).trans hd)
  rw [← sum_mul, ← mul_sum, hh]
  ring

def odds (g : ℝ) := g / (1-g)
def val (g : ℝ) (p : Prop) : ℝ := if p then -1 else odds g

lemma gram {s : Finset X} {P : Finset ι} {d : ι → ℕ} {M : ℕ}
    {H : X → ι → Prop} {g : ι → ℝ} (h : independent s P d (2*M) H g)
    (hg : ∀ i ∈ P, g i < 1)
    {a b : Finset ι} (ha : a ⊆ P) (hb : b ⊆ P) (da : vol d a ≤ M) (db : vol d b ≤ M) :
    (∑ x ∈ s, (∏ i ∈ a, val (g i) (H x i))*(∏ i ∈ b, val (g i) (H x i))) =
    if a = b then (s.card:ℝ) * ∏ i ∈ a, odds (g i) else 0 := by
  let f := fun (i : ι) (p : Prop) =>
    (if i ∈ a then val (g i) p else 1)*(if i ∈ b then val (g i) p else 1)
  have hd : vol d (a ∪ b) ≤ 2*M := by
    have h₀ : vol d (a ∪ b) + vol d (a ∩ b) = vol d a + vol d b := sum_union_inter
    unfold vol at *
    omega
  have h₀ := expand h (union_subset ha hb) hd f
  have hp (x : X) :
      ∏ i ∈ a ∪ b, f i (H x i) = (∏ i ∈ a, val (g i) (H x i))*(∏ i ∈ b, val (g i) (H x i)) := by
    unfold f
    rw [prod_mul_distrib,← prod_filter,← prod_filter,
      show (a ∪ b).filter (· ∈ a) = a by ext; simp,
      show (a ∪ b).filter (· ∈ b) = b by ext; simp]
  simp_rw [hp] at h₀
  rw [h₀]
  split
  · rename_i he
    subst b
    rw [union_idempotent]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hn := sub_pos.mpr (hg i (ha hi))
    simp only [f,hi,ite_true,val,ite_false,odds]
    field_simp
    ring
  · rename_i he
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ a ↔ i ∈ b) := by
      by_contra! hh
      exact he (Finset.ext hh)
    rw [prod_eq_zero (i:=i) (by simp; tauto),mul_zero]
    have ht : i ∈ P := by
      by_cases hu : i ∈ a
      · exact ha hu
      · exact hb (by tauto)
    have hn := sub_pos.mpr (hg i ht)
    unfold f val odds
    split_ifs <;> first | tauto | (field_simp; ring)

end
end TubeSieve


open Finset
namespace TubeSieve
noncomputable section
open scoped Classical

variable {ι X : Type} [DecidableEq ι]

def wt (g : ι → ℝ) (t : Finset ι) := ∏ i ∈ t, odds (g i)
def mass (g : ι → ℝ) (P : Finset ι) := ∏ i ∈ P, (1+odds (g i))
def keep (P : Finset ι) (d : ι → ℕ) (M : ℕ) := P.powerset.filter (fun t => vol d t ≤ M)

lemma wt_nn {P : Finset ι} {g : ι → ℝ} (hg : ∀ i ∈ P, 0 ≤ g i ∧ g i < 1)
    {t : Finset ι} (ht : t ⊆ P) : 0 ≤ wt g t :=
  prod_nonneg (fun i hi => div_nonneg (hg i (ht hi)).1 (sub_nonneg.mpr (hg i (ht hi)).2.le))

lemma decomp (g : ι → ℝ) (P : Finset ι) : (∑ t ∈ P.powerset, wt g t) = mass g P :=
  (prod_one_add _).symm

lemma moment {P : Finset ι} {g : ι → ℝ} (hg : ∀ i ∈ P, 0 ≤ g i ∧ g i < 1)
    (d : ι → ℕ) : (∑ t ∈ P.powerset, wt g t * (vol d t:ℝ)) =
      mass g P * ∑ i ∈ P, g i * d i := by
  induction P using Finset.induction_on with
  | empty => simp [vol]
  | @insert i P hi ih =>
    have h1 := hg i (mem_insert_self i P)
    have h2 := sub_pos.mpr h1.2
    have he : (1+odds (g i)) * g i = odds (g i) := by unfold odds; field_simp; ring
    have hx := ih (fun j hj => hg j (mem_insert_of_mem hj))
    rw [sum_powerset_insert hi, sum_insert hi, hx, show mass g (insert i P) =
        (1+odds (g i))*mass g P from prod_insert hi]
    have hq : (∑ t ∈ P.powerset, wt g (insert i t) * (vol d (insert i t):ℝ)) =
        odds (g i) * ((d i:ℝ) * mass g P + mass g P * ∑ j ∈ P, g j * d j) := by
      rw [← hx, ← decomp, mul_sum, ← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have h : i ∉ t := fun e => hi (mem_powerset.mp ht e)
      unfold wt vol
      rw [prod_insert h,sum_insert h,Nat.cast_add]
      ring
    rw [hq]
    linear_combination -mass g P * (d i:ℝ) * he

lemma half {P : Finset ι} {g : ι → ℝ} (hg : ∀ i ∈ P, 0 ≤ g i ∧ g i < 1)
    {d : ι → ℕ} {M : ℕ} (hm : 0 < M) (hs : 2 * (∑ i ∈ P, g i * d i) ≤ (M:ℝ)) :
    mass g P ≤ 2 * ∑ t ∈ keep P d M, wt g t := by
  have hm' : (0:ℝ) < M := by positivity
  have h0 : 0 ≤ mass g P := by
    rw [← decomp]
    exact sum_nonneg fun _ ht => wt_nn hg (mem_powerset.mp ht)
  have h₁ : (M:ℝ) * mass g P ≤ M * (∑ t ∈ keep P d M, wt g t) +
      mass g P * ∑ i ∈ P, g i * d i := by
    rw [← moment hg d, ← decomp, keep, sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have hnn := wt_nn hg (mem_powerset.mp ht)
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i e
      rw [mul_zero, zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge e)) hnn
  have h₂ := mul_le_mul_of_nonneg_left hs h0
  apply le_of_mul_le_mul_left _ hm'
  linarith

end
end TubeSieve


open Finset
namespace TubeSieve
noncomputable section
open scoped Classical

variable {ι X : Type} [DecidableEq ι]

/-- A finite-dimensional upper-bound sieve. Only joint hit counts through twice
the degree budget are needed. The ambient set need not have positive mass. -/
lemma sieve {s t : Finset X} {P : Finset ι} {d : ι → ℕ} {M : ℕ}
    {H : X → ι → Prop} {g : ι → ℝ} (h : independent s P d (2*M) H g)
    (hg : ∀ i ∈ P, 0 ≤ g i ∧ g i < 1) (hm : 0 < M)
    (hs : 2 * (∑ i ∈ P, g i * d i) ≤ (M:ℝ))
    (hsub : t ⊆ s) (ht : ∀ x ∈ t, ∀ i ∈ P, ¬ H x i) :
    (t.card:ℝ) ≤ 2 * (s.card:ℝ) * ∏ i ∈ P, (1-g i) := by
  let J := keep P d M
  let Z := ∑ a ∈ J, wt g a
  let A (x : X) (a : Finset ι) := ∏ i ∈ a, val (g i) (H x i)
  have hj {a} (ha : a ∈ J) : a ⊆ P ∧ vol d a ≤ M :=
    ⟨mem_powerset.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have h1 : (∑ x ∈ s, (∑ a ∈ J, A x a)^2) = (s.card:ℝ) * Z := by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    unfold Z
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm,sum_eq_single_of_mem a ha]
    · have he := gram h (fun i hi => (hg i hi).2) (hj ha).1 (hj ha).1 (hj ha).2 (hj ha).2
      rw [ite_eq_left rfl] at he
      exact he
    · intro b hb hne
      have he := gram h (fun i hi => (hg i hi).2) (hj hb).1 (hj ha).1 (hj hb).2 (hj ha).2
      rw [ite_eq_right hne] at he
      exact he
  have h2 : (t.card:ℝ)*Z^2 ≤ (s.card:ℝ)*Z := by
    rw [← h1]
    calc
      _ = ∑ x ∈ t, (∑ a ∈ J, A x a)^2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun x hx => ?_
        congr 1
        exact sum_congr rfl fun a ha => prod_congr rfl fun i hi =>
          (show odds (g i) = val (g i) (H x i) from
            (ite_eq_right (ht x hx i ((hj ha).1 hi))).symm)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have h3 : mass g P * (∏ i ∈ P, (1-g i)) = 1 := by
    unfold mass
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i hi => ?_
    have := sub_pos.mpr (hg i hi).2
    unfold odds
    field_simp
    ring
  have hp : 0 < mass g P := prod_pos fun i hi =>
    zero_lt_one.trans_le (le_add_of_nonneg_right (div_nonneg (hg _ hi).1 (sub_pos.mpr (hg _ hi).2).le))
  have h4 : mass g P ≤ 2*Z := half hg hm hs
  have hz : 0 < Z := by linarith
  rw [sq,← mul_assoc] at h2
  have h5 := le_of_mul_le_mul_right h2 hz
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ 2*Z*t.card := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 2*((t.card:ℝ)*Z) := by ring
    _ ≤ 2*(s.card:ℝ) := by linarith
    _ = _ := by rw [mul_left_comm, h3, mul_one]

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def primes (F : Type) [Field F] [Fintype F] [DecidableEq F] (z : ℕ) :=
  (upto F z).filter Irreducible
def p₁ (p : F[X]) : ℝ := (normP p)⁻¹
def p₂ (h p : F[X]) : ℝ := if p ∣ h then p₁ p else 2*p₁ p

lemma good (F : Type) [Field F] [Fintype F] [DecidableEq F] (z : ℕ) : Good (primes F z) :=
  fun _ hp => ⟨(mem_upto.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩

lemma sub_primes {a : F[X]} {n z : ℕ} (ha : a ∈ mon F n) (hn : n ≤ z) :
    pr a ⊆ primes F z := by
  intro p hp
  obtain ⟨hm,hdeg⟩ := mem_mon.mp ha
  obtain ⟨⟨h,i⟩,j⟩ := (mem_pr hm.ne_zero).mp hp
  exact mem_filter.mpr ⟨mem_upto.mpr ⟨h,(natDegree_le_of_dvd j hm.ne_zero).trans
      (hdeg.le.trans hn)⟩,i⟩

lemma count_pow {l n : ℕ} (hl : l ≤ n) :
    ((Fintype.card F ^ (n-l) : ℕ) : ℝ) = orderF F ^ n * (orderF F ^ l)⁻¹ := by
  have hq : 0 < orderF F := zero_lt_one.trans order_gt
  rw [Nat.cast_pow,← div_eq_mul_inv,eq_div_iff (by positivity)]
  exact (pow_add (orderF F) (n-l) l).symm.trans (by rw [Nat.sub_add_cancel hl])

lemma avg_size (F : Type) [Field F] [Fintype F] [DecidableEq F] (z : ℕ) :
    (∑ p ∈ primes F z, p₁ p * (p.natDegree:ℝ)) ≤ (z:ℝ) := by
  have hq : 0 < orderF F := zero_lt_one.trans order_gt
  apply le_of_mul_le_mul_left _ (show 0 < orderF F ^ z by positivity)
  rw [mul_sum]
  have h (a : F[X]) (ha : a ∈ mon F z) :
      (∑ p ∈ primes F z, if p ∣ a then (p.natDegree:ℝ) else 0) ≤ (z:ℝ) := by
    obtain ⟨hm,he⟩ := mem_mon.mp ha
    let S := (primes F z).filter (fun p => p ∣ a)
    have hs : S ⊆ pr a := by
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      exact (mem_pr hm.ne_zero).mpr ⟨good F z p h₁,h₂⟩
    have hle := (natDegree_le_of_dvd (rad_dvd hm.ne_zero hs) hm.ne_zero).trans he.le
    rw [((good_pr a).mono hs).degree] at hle
    rw [← sum_filter,← Nat.cast_sum]
    exact_mod_cast hle
  have ht := sum_le_sum h
  rw [sum_comm,sum_const,card_mon,nsmul_eq_mul,Nat.cast_pow] at ht
  refine le_trans (le_of_eq (sum_congr rfl fun p hp => ?_)) ht
  have hh := (mem_filter.mp hp).1
  rw [← sum_filter,sum_const,card_multiples hh,nsmul_eq_mul,count_pow (mem_upto.mp hh).2,mul_assoc]
  rfl

lemma prod_one (F : Type) [Field F] [Fintype F] [DecidableEq F] (z : ℕ) :
    (z+1:ℝ) * ∏ p ∈ primes F z, (1 - p₁ p) ≤ 1 := by
  have hq : 1 < orderF F := order_gt
  have hq' : 0 < orderF F := by linarith
  have h := total_le (good F z) (b := fun _ => (1:ℝ)) (fun _ => zero_le_one)
    (inv_nonneg.mpr hq'.le) (inv_lt_one_of_one_lt₀ hq) z
  have ht : total (primes F z) (fun _ => 1) (orderF F)⁻¹ z = z+1 := by
    unfold total
    rw [sum_upto]
    have hc (n : ℕ) (hn : n ∈ range (z+1)) :
        (∑ a ∈ mon F n, weight (cut (primes F z) (fun _ => 1)) a *
          (orderF F)⁻¹ ^ a.natDegree) = 1 := by
      calc
        _ = ∑ _a ∈ mon F n, (orderF F)⁻¹ ^ n := by
          refine sum_congr rfl fun a ha => ?_
          rw [cut_full _ (sub_primes ha (by have := mem_range.mp hn; omega)), (mem_mon.mp ha).2]
          simp [weight]
        _ = _ := by
          rw [sum_const,card_mon,nsmul_eq_mul,Nat.cast_pow,inv_pow]
          exact mul_inv_cancel₀ (pow_ne_zero _ hq'.ne')
    rw [sum_congr rfl hc]
    simp
  rw [ht] at h
  have hx (p : F[X]) (hp : p ∈ primes F z) : 0 < 1 - p₁ p :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (norm_gt (good F z _ hp)))
  refine (mul_le_mul_of_nonneg_right h (prod_nonneg (fun p hp => (hx p hp).le))).trans ?_
  rw [← prod_mul_distrib]
  apply le_of_eq
  refine prod_eq_one fun p hp => ?_
  have hn := hx p hp
  unfold euler
  rw [inv_pow, mul_one]
  change (1 + p₁ p / (1 - p₁ p)) * (1 - p₁ p) = 1
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  ring

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def sing (h : F[X]) := ∏' p, FqtShort.factor h p
lemma sing_pos (ho : Odd (Fintype.card F)) {h : F[X]} (hh : h ≠ 0) : 0 < sing h :=
  (prod_pos ho).trans_le (FqtShort.prod_le ho hh)

lemma trunc_prod (ho : Odd (Fintype.card F)) {h : F[X]} (hh : h ≠ 0)
    (s : Finset (Atom F)) :
    (∏ p ∈ s, FqtShort.factor h p) * sing (1:F[X]) ≤ sing h := by
  have hp : 0 ≤ ∏ p ∈ s, FqtShort.factor h p :=
    prod_nonneg fun p _ => (factor_pos ho p).le.trans (factor_le h p)
  have h1 : (∏ p ∈ s, FqtShort.factor 1 p) ≤ 1 :=
    prod_le_one₀ (fun p _ => (factor_pos ho p).le) (fun p _ => by
      rw [FqtShort.factor,ite_eq_right (atom_not_dvd_one p)]
      exact sub_le_self _ (by positivity))
  have lim : Filter.Tendsto (fun a : Finset (Atom F) => ∏ p ∈ a, FqtShort.factor 1 p)
      Filter.atTop (nhds (sing (1:F[X]))) := prod_ok one_ne_zero
  apply le_of_tendsto_of_tendsto (lim.const_mul (∏ p ∈ s, FqtShort.factor h p))
    (show Filter.Tendsto (fun a : Finset (Atom F) => ∏ p ∈ a, FqtShort.factor h p)
      Filter.atTop (nhds (sing h)) from prod_ok hh)
  filter_upwards [Filter.eventually_ge_atTop s] with a ha
  rw [← prod_sdiff ha,← prod_sdiff (f := FqtShort.factor h) ha,mul_comm _ (∏ p ∈ s, FqtShort.factor h p)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right
    (prod_nonneg fun _ _ => (factor_pos ho _).le) h1).trans
      (prod_le_prod₀ (fun _ _ => (factor_pos ho _).le) (fun _ _ => factor_le h _))) hp

lemma local_factor (h : F[X]) (p : Atom F) :
    1-p₂ h p.val = (1-p₁ p.val)^2 * FqtShort.factor h p := by
  have hp : 1 < normP p.val := norm_gt p.property
  have hn : 0 < normP p.val := by linarith
  have he := sub_pos.mpr hp
  have hs := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  by_cases hd : p.val ∣ h
  · rw [p₂,ite_eq_left hd,FqtShort.factor,ite_eq_left hd]
    unfold p₁
    field_simp
  · rw [p₂,ite_eq_right hd,FqtShort.factor,ite_eq_right hd]
    unfold p₁
    field_simp
    ring

lemma rate_bounds {p : F[X]} (hp : p.Monic ∧ Irreducible p)
    (ho : Odd (Fintype.card F)) (h : F[X]) :
    0 ≤ p₂ h p ∧ p₂ h p < 1 ∧ p₂ h p ≤ 2*p₁ p := by
  have h0 := norm_gt hp
  have h1 : 0 < p₁ p := inv_pos.mpr (by linarith)
  have h2 : p₁ p < 1 := inv_lt_one_of_one_lt₀ h0
  have he : 0 < 1-p₂ h p := by
    rw [local_factor h ⟨p,hp⟩]
    exact mul_pos (sq_pos_of_pos (sub_pos.mpr h2))
      ((factor_pos ho _).trans_le (factor_le _ _))
  unfold p₂ at *
  split_ifs at * <;> constructor <;> first | linarith | constructor <;> linarith

lemma prod_two (ho : Odd (Fintype.card F)) {h : F[X]} (hh : h ≠ 0) (z : ℕ) :
    (z+1:ℝ)^2 * (∏ p ∈ primes F z, (1-p₂ h p)) ≤ sing h / sing (1:F[X]) := by
  let s := (primes F z).subtype (fun p => p.Monic ∧ Irreducible p)
  have aux (f : F[X] → ℝ) : (∏ p ∈ s, f p.val) = ∏ p ∈ primes F z, f p :=
    prod_subtype_of_mem f (good F z)
  rw [← aux (fun p => 1-p₂ h p)]
  simp_rw [local_factor]
  rw [prod_mul_distrib,prod_pow,aux (fun p => 1-p₁ p),← mul_assoc,← mul_pow]
  have hn : 0 ≤ (z+1:ℝ) * ∏ p ∈ primes F z, (1-p₁ p) := mul_nonneg (by positivity)
    (prod_nonneg fun p hp => (sub_pos.mpr (inv_lt_one_of_one_lt₀ (norm_gt (good F z p hp)))).le)
  have hp : 0 ≤ ∏ p ∈ s, FqtShort.factor h p := prod_nonneg
    fun _ _ => (factor_pos ho _).le.trans (factor_le _ _)
  refine (mul_le_of_le_one_left hp (pow_le_one₀ hn (prod_one F z))).trans ?_
  exact (le_div_iff₀ (sing_pos ho one_ne_zero)).mpr (trunc_prod ho hh s)

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def fiber (n : ℕ) (W a : F[X]) := (mon F n).filter fun x => W ∣ x-a

lemma shift {W a : F[X]} (ha : W ∣ a) (x : F[X]) : W ∣ x-a ↔ W ∣ x := by
  exact ⟨fun h => by simpa using dvd_add h ha,fun h => dvd_sub h ha⟩

lemma move {W b a : F[X]} (ha : W ∣ b-a) (x : F[X]) : W ∣ x-b ↔ W ∣ x-a := by
  exact ⟨fun h => by simpa [sub_add_sub_cancel] using dvd_add h ha,
    fun h => by simpa using dvd_sub h ha⟩

lemma stay {x y : F[X]} {n : ℕ} (hx : x ∈ mon F n) (hy : y.degree < n) :
    x + y ∈ mon F n := by
  obtain ⟨h,t⟩ := mem_mon.mp hx
  have hd : y.degree < x.degree := by rw [degree_eq_natDegree h.ne_zero,t]; exact hy
  exact mem_mon.mpr ⟨h.add_of_left hd,(natDegree_add_eq_left_of_degree_lt hd).trans t⟩

lemma card_fiber {n : ℕ} {W : F[X]} (a : F[X]) (hw : W.Monic) (hn : W.natDegree ≤ n) :
    (fiber n W a).card = Fintype.card F ^ (n-W.natDegree) := by
  let b := a %ₘ W
  have h : W ∣ a-b := ⟨a /ₘ W, by
    change a - a %ₘ W = _
    linear_combination -(modByMonic_add_div a W)⟩
  have hb : b.degree < n := by
    have e := degree_modByMonic_lt a hw
    rw [degree_eq_natDegree hw.ne_zero] at e
    exact e.trans_le (by exact_mod_cast hn)
  rw [← card_multiples (mem_upto.mpr ⟨hw,hn⟩)]
  refine card_bij' (fun x _ => x-b) (fun x _ => x+b) ?_ ?_
    (fun x _ => sub_add_cancel x b) (fun x _ => add_sub_cancel_right x b)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨by rw [sub_eq_add_neg]; exact stay hx (by rwa [degree_neg]),
      (move h x).mp he⟩
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨stay hx hb,(move h _).mpr (by simpa)⟩

lemma meet {W p : F[X]} (hc : IsCoprime W p) (n : ℕ) (a b : F[X]) :
    ∃ c : F[X], (fiber n W a).filter (fun x => p ∣ x-b) = fiber n (W*p) c := by
  obtain ⟨u,v,e⟩ := hc
  let c := a + (b-a)*u*W
  have hw : W ∣ c-a := ⟨(b-a)*u, by unfold c; ring⟩
  have hp : p ∣ c-b := ⟨(a-b)*v, by unfold c; linear_combination (b-a)*e⟩
  have hc' : IsCoprime W p := ⟨u,v,e⟩
  refine ⟨c,?_⟩
  ext x
  simp only [fiber,mem_filter,and_assoc,← move hw,← move hp]
  exact and_congr_right fun _ => ⟨fun ⟨h₁,h₂⟩ => hc'.mul_dvd h₁ h₂,
    fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩⟩

lemma disj {p q : F[X]} (hp : p.Monic ∧ Irreducible p)
    (hq : q.Monic ∧ Irreducible q) (h : p ≠ q) : IsCoprime p q :=
  hp.2.coprime_iff_not_dvd.mpr (fun e => h (eq_of_monic_of_associated hp.1 hq.1
    ((hp.2.dvd_irreducible_iff_associated hq.2).mp e)))

lemma size_lift {n : ℕ} {W p : F[X]} (hw : W.Monic) (hp : p.Monic)
    (hn : W.natDegree + p.natDegree ≤ n) (a b : F[X]) :
    ((fiber n (W*p) b).card:ℝ) = (fiber n W a).card * p₁ p := by
  rw [card_fiber _ hw (by omega),card_fiber _ (hw.mul hp) (by rwa [hw.natDegree_mul hp]),
      hw.natDegree_mul hp, ← Nat.sub_sub]
  rw [Nat.cast_pow (Fintype.card F) (n-W.natDegree)]
  exact count_pow (F := F) (n := n - W.natDegree) (l := p.natDegree) (by omega)

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]


def hit (r x p : F[X]) := p ∣ x ∨ p ∣ x-r

lemma joint (r : F[X]) (n : ℕ) (t : Finset F[X]) (ht : Good t) (W a : F[X])
    (hw : W.Monic) (hc : ∀ p ∈ t, IsCoprime W p)
    (hd : W.natDegree + vol natDegree t ≤ n) :
    (∑ x ∈ fiber n W a, ∏ p ∈ t, bit (hit r x p)) =
      ((fiber n W a).card:ℝ) * ∏ p ∈ t, p₂ r p := by
  induction t using Finset.induction_on generalizing W a with
  | empty => simp
  | @insert p t hp ih =>
    have hpp := ht _ (mem_insert_self p t)
    have ht' : Good t := fun _ h => ht _ (mem_insert_of_mem h)
    rw [vol,sum_insert hp] at hd
    let f (x : F[X]) := ∏ l ∈ t, bit (hit r x l)
    have hm (b : F[X]) :
        (∑ x ∈ fiber n W a, bit (p ∣ x-b) * f x) =
        ((fiber n W a).card:ℝ) * p₁ p * ∏ l ∈ t, p₂ r l := by
      obtain ⟨c,e⟩ := meet (hc _ (mem_insert_self _ _)) n a b
      have hc' : ∀ l ∈ t, IsCoprime (W*p) l := by
        intro l hl
        exact (hc _ (mem_insert_of_mem hl)).mul_left
          (disj hpp (ht' _ hl) (by rintro rfl; contradiction))
      have he := ih ht' (W*p) c (hw.mul hpp.1) hc'
        (by rw [hw.natDegree_mul hpp.1,vol]; omega)
      rw [size_lift hw hpp.1 (by omega) a c] at he
      rw [← he,← e,sum_filter]
      exact sum_congr rfl fun x _ => by simp only [bit,ite_mul,one_mul,zero_mul,f]
    simp only [prod_insert hp]
    by_cases hr : p ∣ r
    · have aux (x : F[X]) : hit r x p ↔ p ∣ x-0 := by simp [hit,shift hr]
      simp_rw [aux]
      rw [← mul_assoc,show p₂ r p = p₁ p from ite_eq_left hr]
      exact hm 0
    · have aux (x : F[X]) : bit (hit r x p) = bit (p ∣ x-0) + bit (p ∣ x-r) := by
        by_cases h : p ∣ x
        · have h' : ¬p ∣ x-r := fun e => hr (by simpa using dvd_sub h e)
          simp [hit,bit,h,h']
        · simp [hit,bit,h]
      simp_rw [aux,add_mul]
      rw [sum_add_distrib,hm 0,hm r,show p₂ r p = 2*p₁ p from ite_eq_right hr]
      ring

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]


def free (z : ℕ) (x : F[X]) := ∀ p ∈ primes F z, ¬p ∣ x
def allowed (F : Type) [Field F] [Fintype F] [DecidableEq F] (z l : ℕ) :=
  (mon F l).filter (free z)

lemma sift {z n : ℕ} (ho : Odd (Fintype.card F)) (hz : 0 < z)
    (r : F[X]) {W a : F[X]} (hw : W.Monic) (hf : free z W)
    (hd : W.natDegree + 8*z ≤ n)
    {t : Finset F[X]} (hsub : t ⊆ fiber n W a)
    (ht : ∀ x ∈ t, free z x ∧ free z (x-r)) :
    (t.card:ℝ) ≤ 2 * orderF F ^ (n-W.natDegree) * ∏ p ∈ primes F z, (1-p₂ r p) := by
  have hi : independent (fiber n W a) (primes F z) natDegree (2*(4*z)) (hit r) (p₂ r) := by
    intro u hu hv
    exact joint r n u (fun p hp => good _ _ p (hu hp)) W a hw
      (fun p hp => ((good _ _ p (hu hp)).2.coprime_iff_not_dvd.mpr (hf _ (hu hp))).symm)
      (by omega)
  have hb (p) (hp : p ∈ primes F z) := rate_bounds (good F z p hp) ho r
  have ha : (∑ p ∈ primes F z, p₂ r p * p.natDegree) ≤ 2*z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_size F z) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    exact sum_le_sum fun p hp => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb p hp).2.2 (by positivity)
  have e := sieve hi (fun p hp => ⟨(hb _ hp).1,(hb _ hp).2.1⟩) (by omega)
    (by push_cast; linarith) hsub
    (fun x hx p hp => not_or.mpr ⟨(ht x hx).1 p hp,(ht x hx).2 p hp⟩)
  rw [card_fiber _ hw (by omega),Nat.cast_pow] at e
  exact e

lemma one_bound (ho : Odd (Fintype.card F)) {z l : ℕ} (hz : 0 < z) (hl : 8*z ≤ l) :
    ((allowed F z l).card:ℝ) * (z+1:ℝ) ≤ 2 * orderF F ^ l := by
  have hc : free z (1:F[X]) := fun p hp => (good F z p hp).2.not_isUnit.imp
    (fun h => isUnit_of_dvd_one h)
  have e := sift ho hz (0:F[X]) monic_one hc (n := l) (a := 0) (by simpa)
    (t := allowed F z l) (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,one_dvd _⟩)
    (fun x hx => ⟨(mem_filter.mp hx).2,by simpa using (mem_filter.mp hx).2⟩)
  simp only [natDegree_one,tsub_zero,p₂,dvd_zero,ite_true] at e
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
  rw [mul_assoc,mul_comm _ (z+1:ℝ)]
  have : 0 < orderF F := zero_lt_one.trans order_gt
  exact mul_le_of_le_one_right (by positivity) (prod_one F z)

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]


def sliced (z n : ℕ) (r A B : F[X]) :=
  (mon F n).filter fun x => IsCoprime A B ∧ A ∣ x ∧ B ∣ x-r ∧ free z x ∧ free z (x-r)

lemma two_bound (ho : Odd (Fintype.card F)) {r : F[X]} (hr : r ≠ 0)
    {z l k n : ℕ} (hz : 0 < z) (hd : l+k+8*z ≤ n) {A B : F[X]}
    (ha : A ∈ allowed F z l) (hb : B ∈ allowed F z k) :
    ((sliced z n r A B).card:ℝ) * (z+1:ℝ)^2 ≤
      2 * orderF F ^ (n-(l+k)) * (sing r / sing (1:F[X])) := by
  have hq : 0 < orderF F := zero_lt_one.trans order_gt
  by_cases hc : IsCoprime A B
  · obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨hm,hl⟩ := mem_mon.mp ha
    obtain ⟨hm',hk⟩ := mem_mon.mp hb
    have hdeg : (A*B).natDegree = l+k := by rw [hm.natDegree_mul hm',hl,hk]
    obtain ⟨c,e⟩ := meet hc n 0 r
    have hf : free z (A*B) := fun p hp => (not_or.mpr ⟨ha' p hp,hb' p hp⟩) ∘
      (good F z p hp).2.prime.dvd_mul.mp
    have hs : sliced z n r A B ⊆ fiber n (A*B) c := by
      rw [← e]
      intro x hx
      obtain ⟨hx,_,hu,hv,_⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by simpa⟩,hv⟩
    have h := sift ho hz r (hm.mul hm') hf (by simpa [hdeg]) hs
      (fun x hx => (mem_filter.mp hx).2.2.2.2)
    rw [hdeg] at h
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
    rw [mul_assoc,mul_comm _ ((z+1:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (prod_two ho hr z) (by positivity)
  · have h1 := sing_pos ho (one_ne_zero (α := F[X]))
    have h2 := sing_pos ho hr
    simp only [sliced,hc,false_and,filter_false,card_empty,Nat.cast_zero,zero_mul]
    positivity

lemma union_bound {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    {a b : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ s, ((f x).card:ℝ) * a ≤ b) :
    ((s.biUnion f).card:ℝ) * a ≤ s.card * b := by
  have he : ((s.biUnion f).card:ℝ) ≤ ∑ x ∈ s, ((f x).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  refine (mul_le_mul_of_nonneg_right he ha).trans ?_
  rw [sum_mul]
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum h)

def anchors (n z : ℕ) (r : F[X]) (l k : ℕ) :=
  (allowed F z l).biUnion fun A => (allowed F z k).biUnion fun B => sliced z n r A B

lemma box_bound (ho : Odd (Fintype.card F)) {r : F[X]} (hr : r ≠ 0)
    {z l k n : ℕ} (hz : 0 < z) (hd : l+k+8*z ≤ n) (hl : 8*z ≤ l) (hk : 8*z ≤ k) :
    ((anchors n z r l k).card:ℝ) * (z+1:ℝ)^4 ≤
      8 * orderF F ^ n * (sing r / sing (1:F[X])) := by
  let d := (z+1:ℝ)
  let V := 2 * orderF F ^ (n-(l+k)) * (sing r / sing (1:F[X]))
  have hq : 0 < orderF F := zero_lt_one.trans order_gt
  have h1 := sing_pos ho (one_ne_zero (α := F[X]))
  have h2 := sing_pos ho hr
  have hp : 0 ≤ V := by unfold V; positivity
  have h : ((anchors n z r l k).card:ℝ) * d^2 ≤
      (allowed F z l).card * ((allowed F z k).card * V) :=
    union_bound _ _ (sq_nonneg _) fun _ ha =>
      union_bound _ _ (sq_nonneg _) fun _ hb => two_bound ho hr hz hd ha hb
  calc
    _ = ((anchors n z r l k).card:ℝ) * d^2 * d^2 := by unfold d; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg d)
    _ = (((allowed F z l).card:ℝ)*d) * (((allowed F z k).card:ℝ)*d) * V := by ring
    _ ≤ (2 * orderF F ^ l) * (2 * orderF F ^ k) * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul (one_bound ho hz hl) (one_bound ho hz hk)
        (by unfold d; positivity) (by positivity)) hp
    _ = 8 * (orderF F ^ l * orderF F ^ k * orderF F ^ (n-(l+k))) *
        (sing r / sing (1:F[X])) := by unfold V; ring
    _ = _ := by rw [← pow_add,← pow_add,Nat.add_sub_of_le (by omega : l+k ≤ n)]

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]


def window (n z l : ℕ) := (Icc (l - n.sqrt) (l + n.sqrt)).filter fun k =>
  8*z ≤ l ∧ 8*z ≤ k ∧ l+k+8*z ≤ n
def strip (n z : ℕ) (r : F[X]) :=
  (range n).biUnion fun l => (window n z l).biUnion fun k => anchors n z r l k

lemma strip_bound (ho : Odd (Fintype.card F)) {r : F[X]} (hr : r ≠ 0)
    {z : ℕ} (hz : 0 < z) (n : ℕ) :
    ((strip n z r).card:ℝ) * (z+1:ℝ)^4 ≤ (n:ℝ) *
      ((2*n.sqrt+1:ℝ) * (8 * orderF F ^ n * (sing r / sing (1:F[X])))) := by
  have hq : 0 < orderF F := zero_lt_one.trans order_gt
  have h1 := sing_pos ho (one_ne_zero (α := F[X]))
  have h2 := sing_pos ho hr
  conv => rhs; lhs; rw [← card_range n]
  refine union_bound _ _ (by positivity) fun l _ => ?_
  have hw : (window n z l).card ≤ 2*n.sqrt+1 := by
    unfold window
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show ((window n z l).card:ℝ) ≤
    2*n.sqrt+1 by exact_mod_cast hw) (by positivity))
  refine union_bound _ _ (by positivity) fun k hk => ?_
  obtain ⟨_,hl,hk,hd⟩ := mem_filter.mp hk
  exact box_bound ho hr hz hd hl hk

lemma window_mem {l k n z : ℕ} (hn : 2500 ≤ n) (hz : 1000*z ≤ n)
    (hl : (n:ℝ)/5 ≤ l) (hu : (l:ℝ) ≤ 48*n/100) (hg : ((k:ℝ)-l)^2 < n) :
    l ∈ range n ∧ k ∈ window n z l := by
  have hp : 5*l ≥ n := by exact_mod_cast (show 5*(l:ℝ) ≥ n from by linarith)
  have hq : 100*l ≤ 48*n := by exact_mod_cast (show 100*(l:ℝ) ≤ 48*n from by linarith)
  have hb : 50 * n.sqrt ≤ n := by
    have he := Nat.sqrt_le n
    by_cases h : n.sqrt < 50
    · omega
    · nlinarith
  have hd : l-n.sqrt ≤ k ∧ k ≤ l+n.sqrt := by
    rcases le_total l k with h|h
    · have d : (k-l) ≤ n.sqrt := Nat.le_sqrt'.mpr (by
        have : ((↑(k-l):ℝ))^2 < n := by simpa [Nat.cast_sub h] using hg
        exact_mod_cast this.le)
      omega
    · have d : (l-k) ≤ n.sqrt := Nat.le_sqrt'.mpr (by
        have : ((↑(l-k):ℝ))^2 < n := by rw [Nat.cast_sub h,sub_sq_comm]; exact hg
        exact_mod_cast this.le)
      omega
  exact ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨mem_Icc.mpr hd,by omega⟩⟩

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]


open UniqueFactorizationMonoid
def shape (x : F[X]) := (normalizedFactors x).map natDegree

lemma factors_monic {x : F[X]} (hx : x.Monic) (p : F[X]) (hp : p ∈ normalizedFactors x) :
    p.Monic := ((mem_pr hx.ne_zero).mp (Multiset.mem_toFinset.mpr hp)).1.1

lemma shape_sum {x : F[X]} (hx : x.Monic) : (shape x).sum = x.natDegree := by
  have h := factors_monic hx
  have hm : (normalizedFactors x).prod.Monic := by
    simpa using monic_multiset_prod_of_monic _ id h
  rw [shape,← natDegree_multiset_prod_of_monic _ h,
    eq_of_monic_of_associated hm hx (prod_normalizedFactors hx.ne_zero)]

lemma shape_free {z : ℕ} {x : F[X]} (hx : x.Monic) (h : ∀ j ∈ shape x, z < j) :
    free z x := by
  intro p hp hd
  have hv := (mem_pr hx.ne_zero).mpr ⟨good F z _ hp,hd⟩
  have hh := h _ (Multiset.mem_map.mpr ⟨p,Multiset.mem_toFinset.mp hv,rfl⟩)
  exact (not_lt_of_ge (mem_upto.mp (mem_filter.mp hp).1).2) hh

lemma select_map {α β : Type} (g : α → β) {s : Multiset α} {m : Multiset β}
    (h : m ≤ s.map g) : ∃ t ≤ s, t.map g = m := by
  induction m using Multiset.induction_on generalizing s with
  | empty => exact ⟨0,Multiset.zero_le _,rfl⟩
  | cons a m ih =>
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp
      (Multiset.mem_of_le h (Multiset.mem_cons_self _ _))
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.map_cons,Multiset.cons_le_cons_iff] at h
    obtain ⟨t,ht,rfl⟩ := ih h
    exact ⟨b ::ₘ t,Multiset.cons_le_cons _ ht,Multiset.map_cons _ _ _⟩

lemma choose_anchor {x : F[X]} {z : ℕ} (hx : x.Monic) (hf : free z x)
    {m : Multiset ℕ} (h : m ≤ shape x) : ∃ A ∈ allowed F z m.sum, A ∣ x := by
  obtain ⟨t,ht,rfl⟩ := select_map natDegree h
  have hd := (Multiset.prod_dvd_prod_of_le ht).trans (prod_normalizedFactors hx.ne_zero).dvd
  have hm : ∀ p ∈ t, p.Monic := fun p hp => factors_monic hx p (Multiset.mem_of_le ht hp)
  have ht' : t.prod.Monic := by simpa using monic_multiset_prod_of_monic t id hm
  exact ⟨t.prod,mem_filter.mpr ⟨mem_mon.mpr ⟨ht',natDegree_multiset_prod_of_monic _ hm⟩,
    fun p hp h' => hf _ hp (h'.trans hd)⟩,hd⟩

lemma least_anchor {x : F[X]} {z k : ℕ} (hx : x.Monic) (hf : free z x)
    (h : k ∈ shape x) : ∃ B ∈ allowed F z k, B ∣ x := by
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨⟨hmon,_⟩,hd⟩ := (mem_pr hx.ne_zero).mp (Multiset.mem_toFinset.mpr hp)
  exact ⟨p,mem_filter.mpr ⟨mem_mon.mpr ⟨hmon,rfl⟩,fun q hq h => hf _ hq (h.trans hd)⟩,hd⟩

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]


/- We adapt the multiplicity-label count from our OddtwinLowSquareModel. -/
def marks (m : Multiset ℕ) :=
  m.toFinset.biUnion fun d => (range (m.count d)).image fun i => (d,i)

def len (m : Multiset ℕ) (x : ↥(marks m)) := x.val.1

lemma stored (m : Multiset ℕ) :
    (univ : Finset ↥(marks m)).val.map (len m) = m := by
  apply Multiset.ext.mpr
  intro j
  rw [Multiset.count_map, ← Finset.filter_val]
  change ((univ : Finset ↥(marks m)).filter (fun x => j = len m x)).card = m.count j
  have hm (x : ℕ × ℕ) : x ∈ marks m ↔ x.2 < m.count x.1 := by
    rcases x with ⟨d,i⟩
    simp [marks, Multiset.count_pos, and_iff_right_iff_imp]
    intro h
    exact Multiset.count_pos.mp (by omega)
  conv => rhs; rw [← card_range (m.count j)]
  refine card_bij (fun x _ => x.val.2) ?_ ?_ ?_
  · intro x hx
    rw [mem_range, (mem_filter.mp hx).2]
    exact (hm x.val).mp x.property
  · intro x hx y hy e
    exact Subtype.ext (Prod.ext ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2) e)
  · intro i hi
    exact ⟨⟨(j,i),(hm (j,i)).mpr (mem_range.mp hi)⟩,mem_filter.mpr ⟨mem_univ _, rfl⟩,rfl⟩


def frac (n : ℕ) (m : Multiset ℕ) (S : Finset ↥(marks m)) : ℝ :=
  ∑ j ∈ S, (len m j:ℝ) / n

def zsum (n : ℕ) (I : Set ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(marks m),
    let t := frac n m S
    if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * (t-425/1000) *
      (-1:ℝ)^Sᶜ.card else 0

lemma mark_card (m : Multiset ℕ) : Fintype.card ↥(marks m) = m.card := by
  have e := congrArg Multiset.card (stored m)
  rwa [Multiset.card_map,Finset.card_val,card_univ] at e

lemma zbound {n : ℕ} (m : Multiset ℕ) {I : Set ℝ} (hi : I ⊆ Set.Icc (0:ℝ) 1)
    {N : ℕ} (hn : m.card ≤ N) :
    |zsum n I m| ≤ (2:ℝ)^N := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Finset ↥(marks m), (1:ℝ) := by
      refine sum_le_sum fun S _ => ?_
      dsimp only
      split
      · rename_i ht
        obtain ⟨h1,h2⟩ := hi ht
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
        split <;> rw [abs_le] <;> constructor <;> linarith
      · norm_num
    _ = (2:ℝ)^m.card := by rw [sum_const, card_univ, Fintype.card_finset,mark_card]; simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn

lemma witness {n : ℕ} {I : Set ℝ} {m : Multiset ℕ}
    (hz : zsum n I m ≠ 0) : ∃ u ≤ m, (u.sum:ℝ)/n ∈ I := by
  obtain ⟨S,_,h⟩ := exists_ne_zero_of_sum_ne_zero hz
  have ht : frac n m S ∈ I := by
    by_contra he
    simp [he] at h
  refine ⟨S.val.map (len m), (Multiset.map_le_map (f := len m)
    (Finset.val_le_iff.mpr (subset_univ S))).trans_eq (stored m),?_⟩
  rw [← sum_eq_multiset_sum,Nat.cast_sum,sum_div]
  exact ht

lemma small_shape {x : F[X]} {n z : ℕ} (hx : x.Monic) (hd : x.natDegree = n)
    (h : ∀ j ∈ shape x, z < j) {κ : ℝ} (hk : 0 < κ) (hu : κ*n < z+1) :
    (shape x).card ≤ ⌊1/κ⌋₊ := by
  have hb : (shape x).card * (z+1) ≤ n := by
    have e := Multiset.card_nsmul_le_sum (s := shape x) (a := z+1) h
    rwa [smul_eq_mul,shape_sum hx,hd] at e
  apply Nat.le_floor
  rw [le_div_iff₀ hk]
  by_cases hn : n = 0
  · have ht : (shape x).card = 0 := by
      rw [hn,Nat.le_zero] at hb
      exact (mul_eq_zero.mp hb).resolve_right (Nat.succ_ne_zero _)
    simp [ht]
  · have he : ((shape x).card:ℝ) * (z+1:ℝ) ≤ n := by exact_mod_cast hb
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ))
    rw [one_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu.le (by positivity)).trans he

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]


def least (m : Multiset ℕ) :=
  if hm : m.toFinset.Nonempty then m.toFinset.min' hm else 0

def tight (n : ℕ) (a b : ℝ) (m : Multiset ℕ) :=
  {u : ℝ | u ∈ Set.Ico a b ∧ ((least m:ℝ) - u*n)^2 < n}

def bounded (a b l e : ℝ) :=
  1/5 ≤ a ∧ b ≤ 48/100 ∧ 0 ≤ l ∧ e ≤ 1

def value (n : ℕ) (a b l e D : ℝ) (s m : Multiset ℕ) :=
  if ∀ j ∈ m, D*(n:ℝ) < (j:ℝ) then 0 else
    zsum n (tight n a b m) s * zsum n (Set.Ico l e) m

lemma value_bound {a b l e : ℝ} (hb : bounded a b l e) (n N : ℕ) (D : ℝ)
    {s m : Multiset ℕ} (hs : s.card ≤ N) (hm : m.card ≤ N) :
    |value n a b l e D s m| ≤ ((2:ℝ)^N)^2 := by
  obtain ⟨h1,h2,h3,h4⟩ := hb
  unfold value
  split
  · simp only [abs_zero]; positivity
  · rw [abs_mul,sq]
    have ht : tight n a b m ⊆ Set.Icc (0:ℝ) 1 := by
      rintro u ⟨⟨hx,hy⟩,_⟩
      exact ⟨by linarith,by linarith⟩
    have hu : Set.Ico l e ⊆ Set.Icc (0:ℝ) 1 := by
      rintro u ⟨hx,hy⟩
      exact ⟨h3.trans hx,hy.le.trans h4⟩
    exact mul_le_mul (zbound _ ht hs) (zbound _ hu hm) (abs_nonneg _) (by positivity)

lemma on_strip {a b l e D : ℝ} (hb : bounded a b l e)
    {n z : ℕ} (hn : 2500 ≤ n) (hz : 1000*z ≤ n)
    {x y r : F[X]} (hx : x ∈ mon F n) (hy : y.Monic)
    (hd : ∀ p, p ∣ x-r ↔ p ∣ y) (hs : Squarefree (x*y))
    (hf : free z x) (hg : free z y)
    (hv : value n a b l e D (shape x) (shape y) ≠ 0) :
    x ∈ strip n z r := by
  unfold value at hv
  split at hv
  · contradiction
  rename_i ht
  have hm : least (shape y) ∈ shape y := by
    push Not at ht
    obtain ⟨j,hj,_⟩ := ht
    have e : (shape y).toFinset.Nonempty := ⟨j,Multiset.mem_toFinset.mpr hj⟩
    rw [least,dif_pos e]
    exact Multiset.mem_toFinset.mp (min'_mem _ e)
  have ht := left_ne_zero_of_mul hv
  obtain ⟨u,hu,⟨h1,h2⟩,h3⟩ := witness ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from by omega)
  rw [div_mul_cancel₀ _ hn'.ne'] at h3
  have hl := (le_div_iff₀ hn').mp (hb.1.trans h1)
  have hk := (div_le_iff₀ hn').mp (h2.le.trans hb.2.1)
  obtain ⟨h1,h2⟩ := window_mem hn hz (by linarith : (n:ℝ)/5 ≤ u.sum) (by linarith) h3
  obtain ⟨A,ha,hax⟩ := choose_anchor (mem_mon.mp hx).1 hf hu
  obtain ⟨B,hb,hby⟩ := least_anchor hy hg hm
  have hc : IsCoprime A B := IsRelPrime.isCoprime (fun _ h h' =>
    hs _ (mul_dvd_mul (h.trans hax) (h'.trans hby)))
  exact mem_biUnion.mpr ⟨_,h1,mem_biUnion.mpr ⟨_,h2,mem_biUnion.mpr
    ⟨A,ha,mem_biUnion.mpr ⟨B,hb,mem_filter.mpr
      ⟨hx,hc,hax,(hd _).mpr hby,hf,fun p hp hv => hg p hp ((hd _).mp hv)⟩⟩⟩⟩⟩

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]


def translate (s : Fˣ) (h : F[X]) := - C (↑s⁻¹:F) * h

lemma trans_dvd (s : Fˣ) (h x p : F[X]) :
    p ∣ x-translate s h ↔ p ∣ C (s:F)*x + h := by
  have he : C (s:F)*(x-translate s h) = C (s:F)*x + h := by
    rw [translate,mul_sub,← mul_assoc,mul_neg,← C_mul,Units.mul_inv,C_1,neg_mul,one_mul,
      sub_neg_eq_add]
  rw [← he,(isUnit_C.mpr s.isUnit).dvd_mul_left]

lemma trans_ne (s : Fˣ) {h : F[X]} (hh : h ≠ 0) : translate s h ≠ 0 :=
  mul_ne_zero (isUnit_C.mpr s⁻¹.isUnit).neg.ne_zero hh

lemma trans_sing (s : Fˣ) (h : F[X]) : sing (translate s h) = sing h := by
  apply tprod_congr
  intro p
  have e := (isUnit_C.mpr s⁻¹.isUnit).neg
  by_cases hp : p.val ∣ h
  · exact (ite_eq_left (e.dvd_mul_left.mpr hp)).trans (ite_eq_left hp).symm
  · exact (ite_eq_right (mt e.dvd_mul_left.mp hp)).trans (ite_eq_right hp).symm

def enc (n : ℕ) (x : Fin n → F) := (X:F[X])^n + ∑ i, C (x i) * X^(i:ℕ)

lemma mon_sum (n : ℕ) (f : F[X] → ℝ) : (∑ x, f (enc n x)) = ∑ x ∈ mon F n, f x := by
  have he : mon F n = univ.image (enc (F := F) n) := by rw [mon,low,image_image]; rfl
  have hi : Set.InjOn (enc (F := F) n) ↑(univ : Finset (Fin n → F)) := by
    rw [← card_image_iff,← he,card_mon,card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [he,sum_image hi]

def tested (n z : ℕ) (s : Fˣ) (h : F[X]) (a b l e D : ℝ) (x : F[X]) : ℝ :=
  let y := C (s:F) * x + h
  if y.Monic ∧ y.natDegree = n ∧ Squarefree (x*y) ∧
      (∀ j ∈ shape x, z < j) ∧ (∀ j ∈ shape y, z < j) then
    value n a b l e D (shape x) (shape y) else 0

lemma supported {a b l e : ℝ} (hb : bounded a b l e) (D : ℝ)
    {n z : ℕ} (hn : 2500 ≤ n) (hz : 1000*z ≤ n)
    {κ : ℝ} (hk : 0 < κ) (hu : κ*n < z+1)
    (s : Fˣ) (h : F[X]) {x : F[X]} (hx : x ∈ mon F n)
    (ht : tested n z s h a b l e D x ≠ 0) :
    x ∈ strip n z (translate s h) ∧ |tested n z s h a b l e D x| ≤ ((2:ℝ)^⌊1/κ⌋₊)^2 := by
  unfold tested at *
  dsimp only at ht ⊢
  split at ht
  · rename_i hy
    rw [ite_eq_left hy]
    obtain ⟨hm,hd,hs,hf,hg⟩ := hy
    obtain ⟨hx',hd'⟩ := mem_mon.mp hx
    exact ⟨on_strip hb hn hz hx hm (trans_dvd s h x) hs (shape_free hx' hf)
      (shape_free hm hg) ht,value_bound hb _ _ _ (small_shape hx' hd' hf hk hu)
      (small_shape hm hd hg hk hu)⟩
  · contradiction

lemma total_bound {a b l e : ℝ} (hb : bounded a b l e) (D : ℝ)
    {n z : ℕ} (hn : 2500 ≤ n) (hz : 1000*z ≤ n)
    {κ : ℝ} (hk : 0 < κ) (hu : κ*n < z+1)
    (s : Fˣ) (h : F[X]) :
    |∑ x, tested n z s h a b l e D (enc n x)| ≤
      ((strip n z (translate s h)).card:ℝ) * ((2:ℝ)^⌊1/κ⌋₊)^2 := by
  rw [mon_sum,← sum_filter_ne_zero]
  let S := (mon F n).filter fun x => tested n z s h a b l e D x ≠ 0
  have ha (x) (hx : x ∈ S) := supported hb D hn hz hk hu s h
    (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hs : S ⊆ strip n z (translate s h) := fun x hx => (ha x hx).1
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _
    (fun x hx => (ha x hx).2)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hs) (sq_nonneg _)

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]


lemma scale_down {x q s S n t u κ δ b M : ℝ} (hq : 0 < q) (hs : 0 < s)
    (hS : 0 < S) (hn : 0 < n) (ht : 0 ≤ t) (hk : 0 < κ)
    (hb : κ*n ≤ b) (hu : u ≤ δ*n) (hm : 0 ≤ M)
    (hv : |x| ≤ t*M) (hw : t*b^4 ≤ n * (u * (8*q*(s/S)))) :
    |n^2/(q*s) * x| ≤ δ * (8*M/(S*κ^4)) := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < n^2/(q*s))]
  have ht' : t*(κ*n)^4 ≤ n * ((δ*n) * (8*q*(s/S))) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 4) ht)
      (hw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
        (by positivity)) hn.le))
  calc
    _ ≤ n^2/(q*s) * (t*M) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (t*(κ*n)^4) * (M/(q*s*κ^4*n^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ M/(q*s*κ^4*n^2))
    _ = _ := by field_simp

lemma width {δ : ℝ} (hd : 0 < δ) {n : ℕ} (hn : 1 ≤ n) (hu : 9/δ^2 ≤ n) :
    (2*n.sqrt+1:ℝ) ≤ δ*n := by
  have hs : (1:ℝ) ≤ n.sqrt := by exact_mod_cast (Nat.le_sqrt.mpr hn : 1 ≤ n.sqrt)
  have ht : (n.sqrt:ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have ha := (div_le_iff₀ (by positivity : 0 < δ^2)).mp hu
  have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)
  have he : 3 * (n.sqrt:ℝ) ≤ δ*n := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  linarith

def cutoff (κ : ℝ) (n : ℕ) := min ⌊κ*n⌋₊ (n-1)

lemma cuts {κ δ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/1000) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, 2500 ≤ n ∧ 0 < cutoff κ n ∧
      1000 * cutoff κ n ≤ n ∧ κ*n < cutoff κ n + 1 ∧
      (2*n.sqrt+1:ℝ) ≤ δ*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1/κ) (9/δ^2))
  filter_upwards [Filter.eventually_ge_atTop N,Filter.eventually_ge_atTop 2500] with n hn ht
  have hle := hN.le.trans (Nat.cast_le.mpr hn)
  have hb : 1000 * ⌊κ*n⌋₊ ≤ n := by
    have ha := (Nat.floor_le (a := κ*(n:ℝ)) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg n))
    exact_mod_cast (show 1000 * (⌊κ*n⌋₊:ℝ) ≤ n from by linarith)
  have he : cutoff κ n = ⌊κ*n⌋₊ := min_eq_left (by omega)
  rw [he]
  have hp : 1 ≤ κ*n := by
    rw [mul_comm]; exact (div_le_iff₀ hk).mp ((max_le_iff.mp hle).1)
  exact ⟨ht,Nat.floor_pos.mpr hp,hb,Nat.lt_floor_add_one _,width hd (by omega)
    (max_le_iff.mp hle).2⟩

end
end TubeSieve


open Finset Polynomial FqtShort
namespace TubeSieve
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]


def series (h : F[X]) := ∏' p : {P : F[X] // P.Monic ∧ Irreducible P},
  if p.val ∣ h then (1 - (orderF F ^ p.val.natDegree)⁻¹)⁻¹
  else 1 - ((orderF F ^ p.val.natDegree)-1)⁻¹ ^ 2

lemma series_eq (h : F[X]) : series h = sing h := by
  apply tprod_congr
  intro p
  by_cases h' : p.val ∣ h
  · rw [ite_eq_left h',FqtShort.factor,ite_eq_left h']; rfl
  · rw [ite_eq_right h',FqtShort.factor,ite_eq_right h',one_div,inv_pow]; rfl

lemma result (ho : Odd (Fintype.card F)) {a b l e : ℝ} (hb : bounded a b l e) (D : ℝ)
    {ε : ℝ} (he : 0 < ε) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/1000) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : Fˣ) (h : F[X]), h ≠ 0 →
      |(n:ℝ)^2/(orderF F ^ n * series h) *
        ∑ x, tested n (cutoff κ n) s h a b l e D (enc n x)| ≤ ε := by
  let M := ((2:ℝ)^⌊1/κ⌋₊)^2
  let R := 8*M / (sing (1:F[X])*κ^4)
  have hs := sing_pos ho (one_ne_zero (α := F[X]))
  have hr : 0 < R := by unfold R M; positivity
  have hq : 0 < orderF F := zero_lt_one.trans order_gt
  filter_upwards [cuts hk hk' (div_pos he hr)] with n hn
  obtain ⟨hn,hz,hz',hu,hd⟩ := hn
  intro s h hh
  rw [series_eq]
  have hw := strip_bound ho (trans_ne s hh) hz n
  rw [trans_sing] at hw
  have hv := total_bound hb D hn hz' hk hu s h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx := scale_down (by positivity) (sing_pos ho hh) hs hn' (by positivity) hk
    hu.le hd (sq_nonneg _) hv hw
  exact hx.trans_eq (div_mul_cancel₀ ε hr.ne')

lemma parity (h : (2 : F) ≠ 0) : Odd (Fintype.card F) := by
  apply Nat.odd_iff.mpr
  apply FiniteField.odd_card_of_char_ne_two
  intro e
  have ht : ((ringChar F:ℕ):F) = 0 := ringChar.Nat.cast_ringChar
  apply h
  rw [e,Nat.cast_ofNat] at ht
  exact ht

def grid : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]

lemma grid_bounds (i : ℕ) (hi : i < 4) :
    1/5 ≤ grid[i]?.getD 0 ∧ grid[i+1]?.getD 0 ≤ 48/100 := by
  interval_cases i <;> norm_num [grid]

end
end TubeSieve


open TubeSieve

theorem Conjectures.TwinPrimes.OddtwinBoxMinimumTube : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let both := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let least := fun (m : Multiset ℕ) =>
      if hm : m.toFinset.Nonempty then m.toFinset.min' hm else 0
    let gap := fun (n : ℕ) (u : ℝ) (m : Multiset ℕ) => (least m:ℝ) - u*n
    vanish (fun κ n s h => both κ n s h (fun r m =>
      if ∀ j ∈ m, dY*(n:ℝ) < (j:ℝ) then 0 else
      Zc n c {u | u ∈ Set.Ico a b ∧ (gap n u m)^2 < (n:ℝ)} r * Zc n c (Set.Ico l e) m))) := by
  classical
  intro F _ _ ho q sig en gd labels wt Z Zc y typ both vanish knots i j hi hj a b l e c D least gap ε he
  refine ⟨1/1000,by norm_num,?_⟩
  intro κ hk hk'
  have hi' := grid_bounds i hi
  have hj' := grid_bounds j (by omega)
  have hb : bounded a b l e :=
    ⟨hi'.1,hi'.2,(by norm_num : (0:ℝ) ≤ 1/5).trans hj'.1,
     hj'.2.trans (by norm_num : (48:ℝ)/100 ≤ 1)⟩
  filter_upwards [result (parity ho) hb D he hk hk'] with n hn
  exact fun s h hh => hn s h hh.1
