import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs

/-!
# The loss from a common moving floor

The quadratic kernel has an absolutely summable cubic-decay Fourier expansion.
The local factor at a small prime yields an extra saving. To sum the resulting
nonnegative bounds along translates of the primes, use a weighted truncation
of the divisor expansion followed by a two-residue upper sieve. A zeta ratio
keeps the growth of the frequency majorant strictly below quadratic.

Proof by allezgavin with Codex (GPT-6.3-Astra, GPT-6.2-Sol).
The two public JointDickman theorems used below are due to OpenAI, via the
Ember Edison community library. The Fourier identities use Mathlib.
-/

noncomputable section
open Finset
open scoped Real
namespace MV

def S (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

def scale (N : ℕ) : ℝ := S N * N / (Real.log N)^2

def hits (N : ℕ) : Finset ℕ := (Ico 2 N).filter (fun n => (N-n).Prime)

def K (N d : ℕ) : ℝ := (max (1 - 2 * (Real.log (d:ℝ) / Real.log (N:ℝ))) 0)^2

def F (N n : ℕ) : ℝ := ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * K N d

def rough (N : ℕ) (η : ℝ) : Finset ℕ :=
  (hits N).filter fun n => (N:ℝ)^η ≤ (n.minFac:ℝ)

def small (N : ℕ) (η : ℝ) : Finset ℕ :=
  (hits N).filter fun n => (n.minFac:ℝ) < (N:ℝ)^η

def good (N n : ℕ) (η : ℝ) : Prop :=
  Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
    (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ)

open scoped Classical in
def kept (N : ℕ) (η : ℝ) : Finset ℕ := (hits N).filter fun n => good N n η

def B (N : ℕ) (j : ℤ) (p : ℕ) : ℝ :=
  (1 - Real.cos ((j : ℝ) * Real.pi * Real.log p / Real.log N)) / 2

def V (N : ℕ) (T : ℝ) (p : ℕ) : ℝ :=
  min 1 (Real.sqrt (T * Real.log p / Real.log N))

def major (N : ℕ) (j : ℤ) (T : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, V N T p * (1 + B N j p)

def freq (j : ℤ) : ℝ := 1 + |(j : ℝ)|

def Sieve : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ (j : ℤ) (T : ℝ), 1 ≤ T →
    (∑ n ∈ hits N, major N j T n) ≤ C * scale N * T * freq j ^ (15/16 : ℝ)

def SmallEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 0.01 ∧
    ∀ᶠ N : ℕ in Filter.atTop, (∑ n ∈ small N η, |F N n|) ≤ ε * scale N

def CountEstimate : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in Filter.atTop, ((rough N η).card : ℝ) ≤ C * scale N

end MV

end

noncomputable section
open Finset Filter
namespace MV

lemma S_ge_one (N : ℕ) : 1 ≤ S N := by
  refine Finset.one_le_prod₀ ?_
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith : 0 < (p:ℝ) - 2)]
  linarith

theorem scale_pos {N : ℕ} (h : 3 ≤ N) : 0 < scale N := by
  have h1 : 0 < S N := lt_of_lt_of_le zero_lt_one (S_ge_one N)
  have h2 : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hL := Real.log_pos h2
  unfold scale
  positivity

lemma B_mem (N : ℕ) (j : ℤ) (p : ℕ) : B N j p ∈ Set.Icc (0:ℝ) 1 := by
  unfold B
  constructor
  · linarith [Real.cos_le_one ((j : ℝ) * Real.pi * Real.log p / Real.log N)]
  · linarith [Real.neg_one_le_cos ((j : ℝ) * Real.pi * Real.log p / Real.log N)]

lemma V_mem (N : ℕ) (T : ℝ) (p : ℕ) : V N T p ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨le_min zero_le_one (Real.sqrt_nonneg _), min_le_left _ _⟩

lemma freq_ge_one (j : ℤ) : 1 ≤ freq j :=
  le_add_of_nonneg_right (abs_nonneg _)

lemma major_nonneg (N : ℕ) (j : ℤ) (T : ℝ) (n : ℕ) : 0 ≤ major N j T n :=
  prod_nonneg fun p _ => mul_nonneg (V_mem N T p).1
    (add_nonneg zero_le_one (B_mem N j p).1)

end MV

end

noncomputable section
open Finset Filter
namespace MV

def Vprod (N : ℕ) (T : ℝ) (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, V N T p

def cost (D : Finset ℕ) : ℝ := ∏ p ∈ D, Real.exp (2 / (p:ℝ))

def Fixed : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, 1 ≤ T →
    ∀ (D : Finset ℕ), (∀ p ∈ D, Nat.Prime p ∧ p ≤ N) →
      ((D.prod id : ℕ) : ℝ) ≤ (N:ℝ) ^ (2/3 : ℝ) →
      (∑ n ∈ (hits N).filter (fun n : ℕ => D.prod id ∣ n), Vprod N T n) ≤
        C * scale N * T * cost D / (D.prod id : ℕ)

end MV

end

/-!
The two local exclusions are the primes dividing the translate and a
selected extra set of primes dividing the input.  The error bound only
needs one incomplete period.
-/

noncomputable section
open Finset
namespace MV

def roots (N : ℕ) (R : Finset ℕ) (p : ℕ) : Finset (ZMod p) :=
  if p ∈ R ∧ ¬p ∣ N then {0, (N : ZMod p)} else {(N : ZMod p)}

def density (N : ℕ) (R : Finset ℕ) (p : ℕ) : ℝ := ((roots N R p).card : ℝ) / (p : ℝ)

lemma density_eq (N : ℕ) (R : Finset ℕ) (p : ℕ) :
    density N R p = (if p ∈ R ∧ ¬p ∣ N then 2 else 1) / (p:ℝ) := by
  unfold density roots
  split_ifs with h
  · have hn := mt (ZMod.natCast_eq_zero_iff N p).mp h.2
    simp [Ne.symm hn]
  · simp

def localHit (N d : ℕ) (R : Finset ℕ) (m p : ℕ) : Prop :=
  ((d*m : ℕ) : ZMod p) ∈ roots N R p

instance (N d : ℕ) (R : Finset ℕ) (m p : ℕ) : Decidable (localHit N d R m p) := by
  unfold localHit
  infer_instance

def testVal (N d : ℕ) (R D : Finset ℕ) (m : ℕ) : ℝ :=
  ∏ p ∈ D, if localHit N d R m p then (1:ℝ) else 0

lemma testVal_mem (N d : ℕ) (R D : Finset ℕ) (m : ℕ) : testVal N d R D m ∈ Set.Icc (0:ℝ) 1 := by
  unfold testVal
  rw [prod_boole]
  split <;> simp

lemma testVal_periodic (N d : ℕ) (R D : Finset ℕ) (k m : ℕ) :
    testVal N d R D (k * D.prod id + m) = testVal N d R D m := by
  refine prod_congr rfl ?_
  intro p hp
  have hp0 : ((D.prod id : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_prod_of_mem id hp)
  simp only [localHit, Nat.cast_mul, Nat.cast_add, hp0, mul_zero, zero_add]

private def residues (M : ℕ) [NeZero M] : Fin M ≃ ZMod M where
  toFun m := m.val
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv m := Fin.ext (ZMod.val_natCast_of_lt m.isLt)
  right_inv x := ZMod.natCast_zmod_val x

private lemma full_period {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] (d : ℕ) (hc : Pairwise (Function.onFun Nat.Coprime a))
    (hd : d.Coprime (∏ i, a i)) (g : (i : ι) → ZMod (a i) → ℝ) :
    (∑ m ∈ range (∏ i, a i), ∏ i, g i ((d*m : ℕ) : ZMod (a i))) =
      ∏ i, ∑ x, g i x := by
  let M := ∏ i, a i
  have hp : 0 < M := prod_pos fun i _ => NeZero.pos (a i)
  let inst : NeZero M := ⟨hp.ne'⟩
  let e := ZMod.prodEquivPi a hc
  let f : Fin M ≃ ((i : ι) → ZMod (a i)) :=
    ((residues M).trans (ZMod.unitOfCoprime d hd).mulLeft).trans e.toEquiv
  have hf (m : Fin M) (i : ι) : f m i = ((d * m.val : ℕ) : ZMod (a i)) := by
    change e (↑(ZMod.unitOfCoprime d hd) * (m.val : ZMod M)) i = _
    rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, map_natCast]
    rfl
  rw [← Fin.sum_univ_eq_sum_range, Fintype.prod_sum]
  refine Eq.trans ?_ (f.sum_comp (fun x => ∏ i, g i (x i)))
  exact sum_congr rfl fun m _ => prod_congr rfl fun i _ => by rw [hf]

lemma testVal_sum (N d : ℕ) (R D : Finset ℕ)
    (hD : ∀ p ∈ D, Nat.Prime p ∧ ¬p ∣ d) :
    ∑ m ∈ range (D.prod id), testVal N d R D m =
      (D.prod id : ℕ) * ∏ p ∈ D, density N R p := by
  classical
  let a : D → ℕ := fun p => p.val
  have hc : Pairwise (Function.onFun Nat.Coprime a) := by
    intro p q hpq
    exact (Nat.coprime_primes (hD p p.property).1 (hD q q.property).1).mpr
      (fun h => hpq (Subtype.ext h))
  let M := D.prod id
  have hM : M = ∏ i, a i := (prod_coe_sort D id).symm
  have hp : 0 < M := prod_pos fun p hp => (hD p hp).1.pos
  let inst : ∀ p : D, NeZero (a p) := fun p => ⟨(hD p p.property).1.ne_zero⟩
  have hdm : d.Coprime M := Nat.coprime_prod_right_iff.mpr fun p hp' =>
    ((hD p hp').1.coprime_iff_not_dvd.mpr (hD p hp').2).symm
  let g := fun (p : D) (x : ZMod (a p)) => if x ∈ roots N R p then (1:ℝ) else 0
  calc
    _ = (∑ m ∈ range (∏ i, a i), ∏ p : D, g p ((d*m : ℕ) : ZMod (a p))) := by
      rw [← hM]
      refine sum_congr rfl ?_
      intro m _
      exact (prod_coe_sort D (fun p => if localHit N d R m p then (1:ℝ) else 0)).symm
    _ = ∏ p : D, ∑ x, g p x := full_period a d hc (hM ▸ hdm) g
    _ = ∏ p ∈ D, ((roots N R p).card : ℝ) := by
      rw [← prod_coe_sort D (fun p => ((roots N R p).card : ℝ))]
      refine prod_congr rfl ?_
      intro p _
      change (∑ x : ZMod (a p), if x ∈ roots N R (a p) then (1:ℝ) else 0) = ((roots N R (a p)).card : ℝ)
      simp
    _ = _ := by
      unfold density
      rw [prod_div_distrib, ← Nat.cast_prod]
      have he : (∏ p ∈ D, p) = M := rfl
      rw [← Nat.cast_prod, he]
      have mh : (M:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      change _ = (M:ℝ) * (_ / (M:ℝ))
      rw [mul_div_cancel₀ _ mh]

lemma testVal_error (N d : ℕ) (R D : Finset ℕ)
    (hD : ∀ p ∈ D, Nat.Prime p ∧ ¬p ∣ d) (m : ℕ) :
    |(∑ x ∈ range m, testVal N d R D x) -
      (m:ℝ) * ∏ p ∈ D, density N R p| ≤ (D.prod id : ℕ) := by
  let M := D.prod id
  let g := ∏ p ∈ D, density N R p
  let F := testVal N d R D
  have hp : 0 < M := prod_pos fun p hp => (hD p hp).1.pos
  have hsum : (∑ x ∈ range M, F x) = (M:ℝ) * g := testVal_sum N d R D hD
  have hper (k : ℕ) : (∑ x ∈ range (k*M), F x) = (↑(k*M):ℝ) * g := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      have hh : (∑ x ∈ range M, F (k*M+x)) = (M:ℝ)*g :=
        (sum_congr rfl fun x _ => testVal_periodic N d R D k x).trans hsum
      rw [hh, Nat.cast_add, add_mul]
  have h0 (r : ℕ) : 0 ≤ ∑ x ∈ range r, F x :=
    sum_nonneg fun x _ => (testVal_mem N d R D x).1
  have h1 (r : ℕ) : (∑ x ∈ range r, F x) ≤ (r:ℝ) := by
    simpa using sum_le_sum (s := range r) (f := F) (g := fun _ => (1:ℝ))
      (fun x _ => (testVal_mem N d R D x).2)
  have hMpos : 0 < (M:ℝ) := by exact_mod_cast hp
  have hg0 : 0 ≤ g := nonneg_of_mul_nonneg_right (hsum ▸ h0 M : 0 ≤ (M:ℝ)*g) hMpos
  have hg1 : g ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hMpos).mp
    rw [mul_one, ← hsum]
    exact h1 M
  have hr : ((m % M:ℕ):ℝ) ≤ (M:ℝ) := by exact_mod_cast (Nat.mod_lt m hp).le
  have hrep : m = m / M * M + m % M := by rw [Nat.mul_comm]; exact (Nat.div_add_mod m M).symm
  change |(∑ x ∈ range m, F x) - (m:ℝ)*g| ≤ (M:ℝ)
  rw [hrep, sum_range_add, hper, Nat.cast_add]
  have hh : (∑ x ∈ range (m % M), F (m/M*M+x)) = ∑ x ∈ range (m % M), F x :=
    sum_congr rfl fun x _ => testVal_periodic N d R D (m/M) x
  rw [hh, add_mul, add_sub_add_left_eq_sub]
  have hr0 : 0 ≤ ((m % M:ℕ):ℝ)*g := by positivity
  have hr1 := (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (m % M)) hg1).trans hr
  exact abs_le.mpr ⟨by linarith [h0 (m % M)], by linarith [h1 (m % M)]⟩

end MV

end

/-!
Finite sieve for the two translates. We use the approved OAI inputs
for the upper sieve and Mertens' theorem. Both are from the JointDickman
library of OpenAI, via the community modules listed above.
-/
noncomputable section
open Finset Real
namespace MV

def primes (x : ℝ) : Finset ℕ := (Icc 2 ⌊x⌋₊).filter Nat.Prime

theorem mem_primes {p : ℕ} {x : ℝ} : p ∈ primes x ↔ p.Prime ∧ (p:ℝ) ≤ x := by
  simp only [primes, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hp, hx⟩, hpr⟩
    have hx0 : 0 ≤ x := by
      by_contra! h
      rw [Nat.floor_of_nonpos h.le] at hx
      omega
    exact ⟨hpr, (Nat.le_floor_iff hx0).mp hx⟩
  · rintro ⟨hp, hx⟩
    exact ⟨⟨hp.two_le, (Nat.le_floor_iff (le_trans (Nat.cast_nonneg _) hx)).mpr hx⟩, hp⟩

lemma primes_mono {x y : ℝ} (h : x ≤ y) : primes x ⊆ primes y := by
  intro p hp
  rw [mem_primes] at hp ⊢
  exact ⟨hp.1, hp.2.trans h⟩

def recip (x : ℝ) : ℝ := ∑ p ∈ primes x, 1 / (p:ℝ)

theorem mertens : ∃ M C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |recip x - log (log x) - M| ≤ C / log x :=
  Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.1

lemma recip_window (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (y v : ℝ) (hy : 2 ≤ y) (hv : y ≤ v) :
    (∑ p ∈ P.filter (fun p : ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v), 1 / (p:ℝ)) ≤
      recip v - recip y + 1/y := by
  let A := P.filter fun p : ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v
  let E := primes v \ primes y
  have hy0 : 0 < y := by linarith
  have hdiff : recip v - recip y = ∑ p ∈ E, 1 / (p:ℝ) :=
    (sum_sdiff_eq_sub (f := fun p : ℕ => 1 / (p:ℝ)) (primes_mono hv)).symm
  rw [hdiff]
  by_cases hn : ⌊y⌋₊ ∈ A
  · have hm := (mem_filter.mp hn).2.1
    have he := le_antisymm (Nat.floor_le hy0.le) hm
    have hi : A.erase ⌊y⌋₊ ⊆ E := by
      intro p hp
      obtain ⟨hne, hp'⟩ := mem_erase.mp hp
      obtain ⟨hP', hy', hv'⟩ := mem_filter.mp hp'
      refine mem_sdiff.mpr ⟨mem_primes.mpr ⟨hP p hP',hv'⟩, ?_⟩
      intro hh
      have eq := le_antisymm (mem_primes.mp hh).2 hy'
      exact hne (by exact_mod_cast eq.trans he.symm)
    change (∑ p ∈ A, 1 / (p:ℝ)) ≤ _
    rw [← add_sum_erase _ _ hn, he, add_comm]
    exact add_le_add_left (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)) _
  · have hi : A ⊆ E := by
      intro p hp
      obtain ⟨hP', hy', hv'⟩ := mem_filter.mp hp
      refine mem_sdiff.mpr ⟨mem_primes.mpr ⟨hP p hP',hv'⟩, ?_⟩
      intro hh
      have eq := le_antisymm (mem_primes.mp hh).2 hy'
      have e : ⌊y⌋₊ = p := by rw [← eq, Nat.floor_natCast]
      exact hn (e.symm ▸ hp)
    exact le_trans (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity))
      (le_add_of_nonneg_right (by positivity))

lemma recip_dimension : ∃ A : ℝ, 0 ≤ A ∧ ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
    ∀ y v : ℝ, 2 ≤ y → y ≤ v →
      (∑ p ∈ P.filter (fun p : ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v), 1 / (p:ℝ)) ≤
      log (log v / log y) + A / log y := by
  obtain ⟨M,C,hC,h⟩ := mertens
  refine ⟨2*C+1, by positivity, fun P hP y v hy hv => ?_⟩
  have hy' : 1 < y := by linarith
  have hyl := log_pos hy'
  have hvl := log_pos (hy'.trans_le hv)
  have hvy : log y ≤ log v := log_le_log (by linarith) hv
  have h1 := (abs_le.mp (h y hy)).1
  have h2 := (abs_le.mp (h v (hy.trans hv))).2
  have h3 : C / log v ≤ C / log y := div_le_div_of_nonneg_left hC hyl hvy
  have h4 : 1 / y ≤ 1 / log y :=
    one_div_le_one_div_of_le hyl (by linarith [log_le_sub_one_of_pos (by linarith : 0 < y)])
  apply (recip_window P hP y v hy hv).trans
  rw [log_div hvl.ne' hyl.ne', add_div, mul_div_assoc]
  linarith

lemma density_control (N : ℕ) (R : Finset ℕ) {p : ℕ} (hp : 3 ≤ p) :
    0 ≤ density N R p ∧ density N R p < 1 ∧
      (1 - density N R p)⁻¹ ≤ exp (6 * (1/(p:ℝ))) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0:ℝ) < p := by linarith
  rw [density_eq]
  have h1 : (if p ∈ R ∧ ¬p ∣ N then (2:ℝ) else 1) ∈ Set.Icc (0:ℝ) 2 := by
    split <;> norm_num
  have hk := h1.2
  have h2 := h1.1
  have hu : (if p ∈ R ∧ ¬p ∣ N then (2:ℝ) else 1) / p ≤ 2 / (p:ℝ) :=
    div_le_div_of_nonneg_right hk h0.le
  have h3 : (2:ℝ)/p < 1 := by rw [div_lt_iff₀ h0]; linarith
  refine ⟨div_nonneg h2 h0.le, hu.trans_lt h3, ?_⟩
  rw [← one_div]
  apply le_trans (one_div_le_one_div_of_le (sub_pos.mpr h3) (sub_le_sub_left hu 1))
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (sub_pos.mpr h3)]
  field_simp
  nlinarith

lemma density_dimension :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (P : Finset ℕ) (N : ℕ) (R : Finset ℕ),
      (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) → ∀ y v : ℝ, 2 ≤ y → y ≤ v →
      (∏ p ∈ P.filter (fun p : ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v), (1-density N R p)⁻¹) ≤
      (log v / log y) ^ (6:ℝ) * exp (A / log y) := by
  obtain ⟨A,hA,h⟩ := recip_dimension
  refine ⟨6*A, by positivity, fun P N R hP y v hy hv => ?_⟩
  let Q := P.filter fun p : ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v
  have hq (p : ℕ) (hp : p ∈ Q) := density_control N R (hP p (mem_filter.mp hp).1).2
  have hyl : 0 < log y := log_pos (by linarith)
  have hvl : 0 < log v := log_pos (by linarith)
  have hc := h P (fun p hp => (hP p hp).1) y v hy hv
  refine le_trans (b := ∏ p ∈ Q, exp (6 * (1/(p:ℝ)))) ?_ ?_
  · refine prod_le_prod₀ ?_ (fun p hp => (hq p hp).2.2)
    exact fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (hq p hp).2.1.le)
  rw [← exp_sum, ← mul_sum, Real.rpow_def_of_pos (div_pos hvl hyl), ← exp_add, mul_div_assoc]
  exact exp_le_exp.mpr (by dsimp [Q]; linarith)

lemma prod_inj {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {D H : Finset ℕ}
    (hD : D ⊆ P) (hH : H ⊆ P) (he : D.prod id = H.prod id) : D = H := by
  have h1 : (D.prod id).primeFactors = D :=
    Nat.primeFactors_prod (fun p hp => hP p (hD hp))
  have h2 : (H.prod id).primeFactors = H :=
    Nat.primeFactors_prod (fun p hp => hP p (hH hp))
  exact h1.symm.trans ((congrArg Nat.primeFactors he).trans h2)

lemma small_card (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) {z : ℝ} (hz : 2 ≤ z) :
    ((P.powerset.filter (fun D : Finset ℕ => ((D.prod id : ℕ) : ℝ) ≤ z)).card:ℝ) ≤ z := by
  let A := P.powerset.filter (fun D : Finset ℕ => ((D.prod id : ℕ) : ℝ) ≤ z)
  have hA {D : Finset ℕ} (h : D ∈ A) : D ⊆ P := mem_powerset.mp (mem_filter.mp h).1
  have hi : Set.InjOn (fun D : Finset ℕ => D.prod id) (A : Set (Finset ℕ)) :=
    fun _ h1 _ h2 => prod_inj hP (hA h1) (hA h2)
  have hsub : A.image (fun D : Finset ℕ => D.prod id) ⊆ Icc 1 ⌊z⌋₊ := by
    intro n hn
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨prod_pos fun p hp => (hP p (hA hD hp)).pos,
      (Nat.le_floor_iff (by linarith : 0 ≤ z)).mpr (mem_filter.mp hD).2⟩
  have h := card_le_card hsub
  rw [card_image_of_injOn hi, Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by linarith))

def excluded (N d : ℕ) (R P : Finset ℕ) (x : ℕ) := P.filter (localHit N d R x)

def survivor (N d : ℕ) (R P : Finset ℕ) (x : ℕ) : ℝ :=
  if Disjoint P (excluded N d R P x) then 1 else 0

lemma local_remainder {P : Finset ℕ} {N d m : ℕ} {R D : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ¬p ∣ d) (hD : D ⊆ P) :
    |(∑ x : Fin m, if D ⊆ excluded N d R P x.val then (1:ℝ) else 0) -
      (m:ℝ) * ∏ p ∈ D, density N R p| ≤ (D.prod id : ℕ) := by
  have he (x : Fin m) : (if D ⊆ excluded N d R P x.val then (1:ℝ) else 0)
      = testVal N d R D x.val := by
    unfold testVal
    rw [prod_boole]
    have hi : (D ⊆ excluded N d R P x.val) ↔ ∀ p ∈ D, localHit N d R x p :=
      ⟨fun h _ hp => (mem_filter.mp (h hp)).2, fun h p hp => mem_filter.mpr ⟨hD hp,h p hp⟩⟩
    simp only [hi]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range]
  exact testVal_error N d R D (fun p hp => hP p (hD hp)) m

theorem brun :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d m : ℕ) (R P : Finset ℕ) (z : ℝ),
      2 ≤ z → (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ ¬p ∣ d ∧ (p:ℝ) ≤ z) →
      (∑ x ∈ range m, survivor N d R P x) ≤
        C * m * (∏ p ∈ P, (1 - density N R p)) + z^2 := by
  obtain ⟨A,hA,h_dim⟩ := density_dimension
  obtain ⟨C,hC,h⟩ := Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve
    6 A (by norm_num) hA
  refine ⟨C,hC,fun N d m R P z hz hP => ?_⟩
  specialize h (Fin m) P (fun x => excluded N d R P x.val) (fun _ => 1) m z
    (density N R) hz (by positivity) (fun _ => zero_le_one)
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2.2⟩)
    (fun p hp => by
      have hp' := density_control N R (hP p hp).2.1
      exact ⟨hp'.1, hp'.2.1⟩)
    (fun y v hy hv _ => h_dim P N R (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) y v hy hv)
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [one_mul] at h
  refine h.trans (add_le_add le_rfl ?_)
  apply le_trans (sum_le_sum (g := fun _ => z) ?_)
  · rw [sum_const, nsmul_eq_mul, sq]
    exact mul_le_mul_of_nonneg_right (small_card P (fun p hp => (hP p hp).1) hz) (by linarith)
  · intro D hD
    obtain ⟨h,hl⟩ := mem_filter.mp hD
    exact (local_remainder (N := N) (m := m) (R := R) (d := d)
      (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2.1⟩) (mem_powerset.mp h)).trans hl

end MV

end

noncomputable section
open Finset Real
namespace MV

def weight (N : ℕ) (T : ℝ) (P R : Finset ℕ) :=
  (∏ q ∈ R, (1 - V N T q)) * ∏ q ∈ P \ R, V N T q

lemma weight_nonneg (N : ℕ) (T : ℝ) (P R : Finset ℕ) : 0 ≤ weight N T P R :=
  mul_nonneg (prod_nonneg fun q _ => sub_nonneg.mpr (V_mem N T q).2)
    (prod_nonneg fun q _ => (V_mem N T q).1)

lemma weight_total (N : ℕ) (T : ℝ) (P : Finset ℕ) :
    ∑ R ∈ P.powerset, weight N T P R = 1 := by
  unfold weight
  rw [← prod_add]
  simp

lemma weight_prod (N : ℕ) (T : ℝ) (P : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ R ∈ P.powerset, weight N T P R * (∏ p ∈ P, if p ∈ R then f p else g p)) =
      ∏ p ∈ P, ((1 - V N T p)*f p + V N T p*g p) := by
  rw [prod_add]
  refine sum_congr rfl ?_
  intro R hR
  have h := mem_powerset.mp hR
  have he : (P.filter (fun p => p ∈ R)) = R := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp fun hp => h hp)
  have hn : (P.filter (fun p => p ∉ R)) = P \ R := by ext; simp
  unfold weight
  rw [prod_ite, he, hn, prod_mul_distrib, prod_mul_distrib, mul_mul_mul_comm]

def decay (N : ℕ) (T : ℝ) (p : ℕ) : ℝ :=
  1 - 1 / (p:ℝ) - (if p ∣ N then 0 else (1 - V N T p) / (p:ℝ))

lemma weight_density (N : ℕ) (T : ℝ) (P : Finset ℕ) :
    (∑ R ∈ P.powerset, weight N T P R * ∏ p ∈ P, (1-density N R p)) =
      ∏ p ∈ P, decay N T p := by
  let f := fun p : ℕ => (1:ℝ) - (if p ∣ N then (1:ℝ) else 2) / (p:ℝ)
  let g := fun p : ℕ => (1:ℝ) - 1 / (p:ℝ)
  refine Eq.trans ?_ ((weight_prod N T P f g).trans ?_)
  · apply sum_congr rfl
    intro R _
    congr 1
    apply prod_congr rfl
    intro p _
    rw [density_eq]
    by_cases hp : p ∈ R <;> by_cases hd : p ∣ N <;> simp [f,g,hp,hd]
  · apply prod_congr rfl
    intro p _
    unfold decay
    dsimp only [f,g]
    split <;> ring

def allowed (N d : ℕ) (T : ℝ) (P : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ R ∈ P.powerset, weight N T P R * survivor N d R P x

lemma allowed_nonneg (N d : ℕ) (T : ℝ) (P : Finset ℕ) (x : ℕ) :
    0 ≤ allowed N d T P x := by
  refine sum_nonneg fun R _ => mul_nonneg (weight_nonneg ..) ?_
  unfold survivor
  split <;> simp

lemma hit_iff {N d : ℕ} (R : Finset ℕ) (x : ℕ) {p : ℕ}
    (h : d*x < N) (hne : ¬p ∣ N-d*x) :
    localHit N d R x p ↔ p ∈ R ∧ p ∣ d*x := by
  have h1 : ((d*x:ℕ) : ZMod p) ≠ (N : ZMod p) := by
    rw [Ne, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h.le]
    exact hne
  unfold localHit roots
  split_ifs with hs
  · simp only [mem_insert, mem_singleton, hs.1, h1, ZMod.natCast_eq_zero_iff, or_false, true_and]
  · rw [mem_singleton]
    exact iff_of_false h1 fun hh => hs ⟨hh.1, fun hd => hne (Nat.dvd_sub hd hh.2)⟩

lemma survivor_prod {N d : ℕ} (P R : Finset ℕ) (x : ℕ)
    (h : d*x < N) (hne : ∀ p ∈ P, ¬p ∣ N-d*x) :
    survivor N d R P x = ∏ p ∈ P, if p ∈ R then
        (if p ∣ d*x then (0:ℝ) else 1) else 1 := by
  let f := fun p : ℕ => ¬ (p ∈ R ∧ p ∣ d*x)
  have he : Disjoint P (excluded N d R P x) ↔ ∀ p ∈ P, f p := by
    rw [Finset.disjoint_left]
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    simp only [excluded, mem_filter, hp, true_and, hit_iff R x h (hne p hp), f]
  have he' : survivor N d R P x = ∏ p ∈ P, if f p then (1:ℝ) else 0 := by
    unfold survivor
    rw [prod_boole]
    simp only [he]
  rw [he']
  exact prod_congr rfl fun p _ => by
    by_cases hr : p ∈ R <;> by_cases hd : p ∣ d*x <;> simp [hr,hd,f]

lemma Vprod_allowed {N d : ℕ} (T : ℝ) (P : Finset ℕ) (x : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (h0 : d*x ≠ 0)
    (h : d*x < N) (hne : ∀ p ∈ P, ¬p ∣ N-d*x) :
    Vprod N T (d*x) ≤ allowed N d T P x := by
  have hs : (P.filter fun p => p ∣ d*x) ⊆ (d*x).primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨hP p (mem_filter.mp hp).1,(mem_filter.mp hp).2,h0⟩
  unfold Vprod
  refine le_trans (prod_le_prod_of_subset_of_le_one₀ hs
    (fun p _ => (V_mem N T p).1) (fun p _ _ => (V_mem N T p).2)) ?_
  unfold allowed
  simp_rw [survivor_prod P _ x h hne]
  rw [weight_prod N T P (fun p : ℕ => if p ∣ d*x then (0:ℝ) else 1) (fun _ => 1), prod_filter]
  exact le_of_eq (prod_congr rfl fun p _ => by by_cases hd : p ∣ d*x <;> simp [hd])

lemma Vprod_le_one (N : ℕ) (T : ℝ) (n : ℕ) : Vprod N T n ≤ 1 := by
  simpa [Vprod] using (prod_le_prod₀ (s := n.primeFactors) (f := V N T) (g := fun _ => 1)
    (fun p _ => (V_mem N T p).1) (fun p _ => (V_mem N T p).2))

lemma sum_hits_le (N d : ℕ) (T : ℝ) (P : Finset ℕ) {z : ℝ}
    (hz : 2 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z) :
    (∑ n ∈ (hits N).filter (fun n : ℕ => d ∣ n), Vprod N T n) ≤
      (∑ x ∈ range (N/d + 1), allowed N d T P x) + z := by
  let H := (hits N).filter (fun n => d ∣ n)
  let big := fun n : ℕ => z < ((N-n : ℕ) : ℝ)
  have hh {n : ℕ} (hn : n ∈ H) : (2 ≤ n ∧ n < N) ∧ (N-n).Prime ∧ d ∣ n := by
    simpa only [H,hits,mem_filter,mem_Ico,and_assoc] using hn
  rw [← sum_filter_add_sum_filter_not H big]
  apply add_le_add
  · apply sum_le_sum_of_injOn (fun n => n/d)
    · intro n hn r hr he
      have h1 := (hh (mem_filter.mp hn).1).2.2
      have h2 := (hh (mem_filter.mp hr).1).2.2
      exact (Nat.mul_div_cancel' h1).symm.trans
        ((congrArg (fun m => d*m) he).trans (Nat.mul_div_cancel' h2))
    · intro a ha
      obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hh (mem_filter.mp hn).1).1.2.le))
    · intro n hn
      obtain ⟨h0,h1⟩ := mem_filter.mp hn
      obtain ⟨⟨hn2,hnN⟩,hp,hd⟩ := hh h0
      have hne (p : ℕ) (hhp : p ∈ P) : ¬p ∣ N-n := by
        intro h
        have he := (Nat.prime_dvd_prime_iff_eq (hP p hhp).1 hp).mp h
        exact (not_lt.mpr (hP p hhp).2) (by rw [he]; exact h1)
      have he := Nat.mul_div_cancel' hd
      have ha := Vprod_allowed (N:=N) (d:=d) T P (n/d) (fun p h => (hP p h).1)
        (by rw [he]; omega) (by rwa [he]) (by rwa [he])
      rwa [he] at ha
    · exact fun _ _ _ => allowed_nonneg ..
  · let A := H.filter (fun n => ¬big n)
    have hc : A.card ≤ (Icc 1 ⌊z⌋₊).card := by
      apply card_le_card_of_injOn (fun n => N-n)
      · intro n hn
        obtain ⟨h0,hl⟩ := mem_filter.mp hn
        exact mem_Icc.mpr ⟨(hh h0).2.1.pos,
          (Nat.le_floor_iff (by linarith : 0 ≤ z)).mpr (le_of_not_gt hl)⟩
      · intro n hn r hr he
        have h1 := (hh (mem_filter.mp hn).1).1.2
        have h2 := (hh (mem_filter.mp hr).1).1.2
        change N-n = N-r at he
        omega
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
    refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun n _ => Vprod_le_one N T n)) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))

theorem average_brun :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d : ℕ) (T : ℝ) (P : Finset ℕ) (z : ℝ),
      2 ≤ z → (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ ¬p ∣ d ∧ (p:ℝ) ≤ z) →
      (∑ n ∈ (hits N).filter (fun n : ℕ => d ∣ n), Vprod N T n) ≤
        C * ↑(N/d + 1 : ℕ) * (∏ p ∈ P, decay N T p) + z^2 + z := by
  obtain ⟨C,hC,h⟩ := brun
  refine ⟨C,hC,fun N d T P z hz hP => ?_⟩
  apply (sum_hits_le N d T P hz (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2.2⟩)).trans
  apply add_le_add_left
  unfold allowed
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine le_trans (sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
    (h N d (N/d + 1) R P z hz hP) (weight_nonneg N T P R))) ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, weight_total, one_mul]
  refine le_of_eq (congrArg (· + z^2) ?_)
  rw [← weight_density, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end MV

end

noncomputable section
open Finset Real
namespace MV

lemma recip_nonneg (x : ℝ) : 0 ≤ recip x := sum_nonneg fun _ _ => by positivity

lemma recip_mono {x y : ℝ} (h : x ≤ y) : recip x ≤ recip y :=
  sum_le_sum_of_subset_of_nonneg (primes_mono h) (fun _ _ _ => by positivity)

lemma recip_approx : ∃ A : ℝ, 0 ≤ A ∧
    (∀ x : ℝ, 1 < x → log (log x) ≤ recip x + A) ∧
    (∀ x : ℝ, 2 ≤ x → recip x ≤ log (log x) + A) := by
  obtain ⟨M,C,hC,h⟩ := mertens
  have h2 : 0 < log 2 := by positivity
  let A := C / log 2 + |M|
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hb {x : ℝ} (hx : 2 ≤ x) : |recip x - log (log x)| ≤ A := by
    have hu : C / log x ≤ C / log 2 := div_le_div_of_nonneg_left hC h2 (log_le_log (by norm_num) hx)
    calc
      _ = |recip x - log (log x) - M + M| := by ring_nf
      _ ≤ _ := (abs_add_le ..).trans (add_le_add_left ((h x hx).trans hu) _)
  refine ⟨A,ha,?_,?_⟩
  · intro x hx
    by_cases hx' : 2 ≤ x
    · linarith [(abs_le.mp (hb hx')).1]
    · apply le_trans (b := 0) _ (add_nonneg (recip_nonneg x) ha)
      exact log_nonpos (log_pos hx).le (by linarith [log_le_sub_one_of_pos (by linarith : 0 < x)])
  · intro x hx
    linarith [(abs_le.mp (hb hx)).2]

def hsum (x : ℝ) : ℝ := ∑ p ∈ primes x, √(log (p:ℝ)) / (p:ℝ)

lemma hsum_step {x y : ℝ} (h : y ≤ x) :
    hsum x ≤ hsum y + √(log x) * (recip x - recip y) := by
  have hs := primes_mono h
  unfold hsum recip
  rw [← sum_sdiff_eq_sub hs, ← sum_sdiff hs (f := fun p : ℕ => √(log p) / (p:ℝ)), add_comm, mul_sum]
  apply add_le_add_right
  apply sum_le_sum
  intro p hp
  obtain ⟨hpr,hl⟩ := mem_primes.mp (mem_sdiff.mp hp).1
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (sqrt_le_sqrt (log_le_log hp0 hl)) hp0.le

lemma hsum_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 < x →
    hsum x ≤ C * √(log x) := by
  obtain ⟨A,hA,hl,hu⟩ := recip_approx
  let C := recip 4 + 4*(2*A+1)
  have hr := recip_nonneg 4
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have h1 : recip 4 ≤ C := by dsimp [C]; linarith
  have h2 : 2*A+1 ≤ C/4 := by dsimp [C]; linarith
  have hh (n : ℕ) (x : ℝ) (hx : 1 < x) (hxn : ⌊x⌋₊ = n) : hsum x ≤ C * √(log x) := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      have hL := log_pos hx
      by_cases hx4 : x < 4
      · have hs : hsum 1 = 0 := by norm_num [hsum, primes]
        have hr1 : recip 1 = 0 := by norm_num [recip, primes]
        have hm := hsum_step hx.le
        rw [hs,zero_add,hr1,sub_zero,mul_comm] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right ((recip_mono hx4.le).trans h1) (by positivity))
      · have hx0 : 0 ≤ x := by linarith
        have hs : 2 ≤ √x := (Real.le_sqrt (by norm_num) hx0).mpr (by linarith)
        have hn : ⌊√x⌋₊ < n := by
          rw [← hxn, Nat.floor_lt (sqrt_nonneg _)]
          nlinarith [Nat.lt_floor_add_one x, Real.sq_sqrt hx0]
        have hrec : recip x - recip (√x) ≤ C/4 := by
          have hlow := hl (√x) (by linarith)
          rw [log_sqrt hx0, log_div hL.ne' (by norm_num)] at hlow
          linarith [hu x (by linarith),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
        have hsq : √(log (√x)) ≤ 3/4*√(log x) := by
          rw [log_sqrt hx0]
          apply Real.sqrt_le_iff.mpr
          exact ⟨by positivity, by nlinarith [Real.sq_sqrt hL.le]⟩
        apply (hsum_step (by nlinarith [Real.sq_sqrt hx0] : √x ≤ x)).trans
        have hst := (ih _ hn (√x) (by linarith) rfl).trans (mul_le_mul_of_nonneg_left hsq hc)
        linarith [mul_le_mul_of_nonneg_left hrec (sqrt_nonneg (log x))]
  exact ⟨C,hc,fun x hx => hh _ x hx rfl⟩

def level (N : ℕ) : ℝ := exp (log (N:ℝ)/32)
def vloss (N : ℕ) (T z : ℝ) : ℝ := ∑ p ∈ primes z, (1 - V N T p) / (p:ℝ)

lemma vloss_mono (N : ℕ) (T : ℝ) {x y : ℝ} (h : x ≤ y) :
    vloss N T x ≤ vloss N T y :=
  sum_le_sum_of_subset_of_nonneg (primes_mono h) fun p _ _ =>
    div_nonneg (sub_nonneg.mpr (V_mem N T p).2) (by positivity)

lemma vloss_small {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (hT : 1 ≤ T) :
    let x := exp (log (N:ℝ) / (32*T))
    recip x - hsum x / √(log x) ≤ vloss N T (level N) := by
  intro x
  have h0 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from by omega)
  have hL := log_pos h0
  have hT0 : 0 < T := by linarith
  have hx : log x = log (N:ℝ) / (32*T) := log_exp _
  have hx0 : 0 < log x := by rw [hx]; positivity
  have hz : x ≤ level N :=
    exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le (by norm_num) (by linarith))
  apply le_trans _ (vloss_mono N T hz)
  unfold recip hsum vloss
  rw [sum_div, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have hp1 := (mem_primes.mp hp).1.one_lt
  have hpl := log_pos (by exact_mod_cast hp1 : 1 < (p:ℝ))
  have hv : V N T p ≤ √(log (p:ℝ)) / √(log x) := by
    apply (min_le_right _ _).trans
    rw [← Real.sqrt_div hpl.le]
    apply Real.sqrt_le_sqrt
    rw [hx]
    field_simp
    nlinarith
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_primes.mp hp).1.pos
  rw [div_right_comm, ← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hv 1) hp0.le

theorem total_loss :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 3 ≤ N → ∀ T : ℝ, 1 ≤ T →
      2 * log (log (N:ℝ)) - log T - A ≤ recip (level N) + vloss N T (level N) := by
  obtain ⟨A,hA,hl,_⟩ := recip_approx
  obtain ⟨C,hC,hc⟩ := hsum_bound
  have h32 : 0 < log 32 := by positivity
  refine ⟨2*A+2*log 32+C,by positivity,fun N hN T hT => ?_⟩
  have h0 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from by omega)
  have hL := log_pos h0
  have hT0 : 0 < T := by linarith
  let x := exp (log (N:ℝ) / (32*T))
  have hx : 1 < x := one_lt_exp_iff.mpr (by positivity)
  have hz : 1 < level N := one_lt_exp_iff.mpr (by positivity)
  have hv : hsum x / √(log x) ≤ C :=
    (div_le_iff₀ (Real.sqrt_pos.mpr (log_pos hx))).mpr (hc x hx)
  have h1 := hl x hx
  have h2 := hl _ hz
  have ex : log (log x) = log (log N) - (log 32 + log T) := by
    unfold x
    rw [log_exp, log_div hL.ne' (by positivity), log_mul (by norm_num) hT0.ne']
  have ez : log (log (level N)) = log (log N) - log 32 := by
    unfold level
    rw [log_exp, log_div hL.ne' (by norm_num)]
  have hs : recip x - hsum x / √(log x) ≤ vloss N T (level N) := vloss_small hN hT
  linarith

end MV

end

noncomputable section
open Finset Real
namespace MV

lemma singular_log {N : ℕ} :
    (∑ p ∈ N.primeFactors.filter (fun p => 2 < p), 1 / (p:ℝ)) ≤ log (S N) := by
  unfold S
  have hh {p : ℕ} (hp : p ∈ N.primeFactors.filter (fun p => 2 < p)) :
      2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
  rw [log_prod (fun p hp => div_ne_zero (by linarith [hh hp]) (by linarith [hh hp]))]
  apply sum_le_sum
  intro p hp
  have h := hh hp
  have hp0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  have h2 : 0 < (p:ℝ) - 2 := by linarith
  have hu := log_le_sub_one_of_pos (div_pos h2 h1)
  rw [log_div h2.ne' h1.ne'] at hu
  rw [log_div h1.ne' h2.ne']
  have hv : (1:ℝ) / p ≤ 1 - ((p:ℝ)-2)/(p-1) := by
    field_simp
    linarith
  linarith

def penal (N : ℕ) (T : ℝ) (p : ℕ) : ℝ := 1 / (p:ℝ) + (1-V N T p)/p

def adjustments (N : ℕ) (D : Finset ℕ) (p : ℕ) : ℝ :=
    (if p ∈ N.primeFactors.filter (fun q => 2 < q) then 1/(p:ℝ) else 0) +
    (if p ∈ D then 2/(p:ℝ) else 0) + (if p = 2 then 1 else 0)

lemma adjustment_sum (N : ℕ) (D Q : Finset ℕ) :
    ∑ p ∈ Q, adjustments N D p ≤ log (S N) + log (cost D) + 1 := by
  have hc : log (cost D) = ∑ p ∈ D, 2/(p:ℝ) := by
    unfold cost
    rw [← exp_sum,log_exp]
  unfold adjustments
  rw [sum_add_distrib, sum_add_distrib, hc]
  apply add_le_add
  · apply add_le_add
    · rw [← sum_filter]
      exact (sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ => by positivity)).trans singular_log
    · rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ => by positivity)
  · rw [sum_ite_eq']
    split <;> simp

lemma local_exponential {N p : ℕ} (hN : 3 ≤ N) (hp : p.Prime) (T : ℝ) (D : Finset ℕ) :
    let f := if 3 ≤ p ∧ p ∉ D then decay N T p else 1
    0 ≤ f ∧ f ≤ exp (adjustments N D p - penal N T p) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hv := V_mem N T p
  have h1 : 0 ≤ (1 - V N T p)/(p:ℝ) := div_nonneg (by linarith [hv.2]) hp0.le
  have h2 : (1 - V N T p)/(p:ℝ) ≤ 1/p := div_le_div_of_nonneg_right (by linarith [hv.1]) hp0.le
  have h3 : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
  have h4 : (2:ℝ)/p = 1/p + 1/p := by ring
  have h5 : (0:ℝ) ≤ 1/p := by positivity
  have hsing : (p ∈ N.primeFactors.filter (fun q => 2 < q)) ↔ p ∣ N ∧ 2 < p := by
    simp only [mem_filter, Nat.mem_primeFactors, hp, true_and, Ne, show ¬ N=0 from by omega, not_false_eq_true, and_true]
  dsimp only
  refine ⟨?_, le_trans ?_ (add_one_le_exp _)⟩
  · unfold decay
    split_ifs <;> linarith
  · unfold adjustments penal decay
    have hpt := hp.two_le
    simp only [hsing]
    by_cases hb : p = 2
    · have hlt : ¬3 ≤ p := by omega
      have hle : ¬2 < p := by omega
      simp only [hb, show ¬ (3:ℕ) ≤ 2 from by decide, false_and, ↓reduceIte,
        lt_self_iff_false, and_false, Nat.cast_ofNat]
      have h20 : 0 ≤ V N T 2 := hb ▸ hv.1
      split <;> linarith
    · have h3p : 3 ≤ p := by omega
      have h2p : 2 < p := by omega
      by_cases hx : p ∈ D <;> by_cases hd : p ∣ N <;>
        simp only [hb,h3p,h2p,hx,hd,true_and,and_true,not_true_eq_false,
          not_false_eq_true,↓reduceIte] <;> linarith

def ps (N : ℕ) (D : Finset ℕ) := (primes (level N)).filter (fun p => 3 ≤ p ∧ p ∉ D)

lemma product_exp {N : ℕ} (hN : 3 ≤ N) (T : ℝ) (D : Finset ℕ) :
    (∏ p ∈ ps N D, decay N T p) ≤
       exp (log (S N) + log (cost D) + 1 - (recip (level N) + vloss N T (level N))) := by
  let Q := primes (level N)
  have h (p : ℕ) (hp : p ∈ Q) := local_exponential hN (mem_primes.mp hp).1 T D
  unfold ps
  rw [prod_filter]
  refine le_trans (prod_le_prod₀ (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)) ?_
  rw [← exp_sum,sum_sub_distrib]
  have he : (∑ p ∈ Q, penal N T p) = recip (level N) + vloss N T (level N) := by
    simp only [penal, Q, sum_add_distrib, recip, vloss]
  rw [he]
  exact exp_le_exp.mpr (sub_le_sub_right (adjustment_sum N D Q) _)

theorem product_bound : ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ), 3 ≤ N → ∀ (T : ℝ), 1 ≤ T →
    ∀ D : Finset ℕ, (∀ p ∈ D, Nat.Prime p ∧ p ≤ N) →
    (∏ p ∈ (primes (level N)).filter (fun p => 3 ≤ p ∧ p ∉ D), decay N T p) ≤
      A * S N * T * cost D / (Real.log N)^2 := by
  obtain ⟨A,_,h⟩ := total_loss
  refine ⟨exp (A+1),exp_pos _,fun N hN T hT D _ => ?_⟩
  have hL : 0 < log N := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hS : 0 < S N := zero_lt_one.trans_le (S_ge_one N)
  have hT0 : 0 < T := by linarith
  have hc : 0 < cost D := prod_pos fun _ _ => exp_pos _
  apply (product_exp hN T D).trans
  calc
    _ ≤ exp ((A+1)+log (S N)+log T+log (cost D) - (log (log N) + log (log N))) :=
      exp_le_exp.mpr (by linarith [h N hN T hT])
    _ = _ := by
      rw [exp_sub, exp_add, exp_add, exp_add, exp_add (log (log N)),
        exp_log hS, exp_log hT0, exp_log hc, exp_log hL, sq]

end MV

end

-- Final error absorption for the averaged Brun estimate, using the same
-- Mathlib logarithm versus power asymptotic as KT.finalBound (Codex).
noncomputable section
namespace MV
open Finset Real Filter
open scoped Topology

private lemma cap_eventual : ∀ᶠ N : ℕ in atTop,
    3 ≤ N ∧ 2 ≤ level N ∧ (level N ^ 2 + level N) * log (N:ℝ)^2 ≤ (N:ℝ)^(1/3:ℝ) := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp hn
  have hcut := hn.eventually ((isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : 0 < (1/6:ℝ))).def (show 0 < (1/2:ℝ) by norm_num))
  filter_upwards [eventually_ge_atTop (3:ℕ), hl.eventually_ge_atTop (32*log 2), hcut] with N hN hbig hcut
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : 0 < (N:ℝ) := by linarith
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (by omega : 1 < N))
  have hz : 2 ≤ level N := by
    unfold level
    rw [← exp_log (by norm_num : 0 < (2:ℝ)), exp_le_exp]
    linarith
  have hzpow : level N = (N:ℝ)^(1/32:ℝ) := by
    unfold level
    rw [rpow_def_of_pos hN0]
    congr 1
    ring
  have hz2 : level N^2 = (N:ℝ)^(1/16:ℝ) := by
    rw [hzpow, ← rpow_two, ← rpow_mul hN0.le]
    norm_num
  change ‖log (N:ℝ)^(2:ℝ)‖ ≤ (1/2:ℝ)*‖(N:ℝ)^(1/6:ℝ)‖ at hcut
  rw [rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (rpow_nonneg hN0.le _)] at hcut
  have hzu : level N^2 + level N ≤ 2*(N:ℝ)^(1/6:ℝ) := by
    rw [hz2,hzpow]
    linarith [rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1/16:ℝ) ≤ 1/6),
      rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1/32:ℝ) ≤ 1/6)]
  refine ⟨hN,hz,?_⟩
  calc
    _ ≤ (2*(N:ℝ)^(1/6:ℝ))*((1/2:ℝ)*(N:ℝ)^(1/6:ℝ)) :=
      mul_le_mul hzu hcut (sq_nonneg _) (by positivity)
    _ = _ := by rw [show 2*(N:ℝ)^(1/6:ℝ)*(1/2*(N:ℝ)^(1/6:ℝ)) =
      (N:ℝ)^(1/6:ℝ)*(N:ℝ)^(1/6:ℝ) by ring, ← rpow_add hN0]; norm_num

theorem finishFixed (h : ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ), 3 ≤ N → ∀ (T : ℝ), 1 ≤ T →
    ∀ D : Finset ℕ, (∀ p ∈ D, Nat.Prime p ∧ p ≤ N) →
    (∏ p ∈ (primes (level N)).filter (fun p => 3 ≤ p ∧ p ∉ D), decay N T p) ≤
      A * S N * T * cost D / (Real.log N)^2) : Fixed := by
  obtain ⟨A,hA,hprod⟩ := h
  obtain ⟨C,hC,hBrun⟩ := average_brun
  refine ⟨2*C*A+1, by positivity, ?_⟩
  filter_upwards [cap_eventual] with N hNall
  obtain ⟨hN,hz,herr⟩ := hNall
  intro T hT D hD hd
  let d := D.prod id
  let P := (primes (level N)).filter (fun p => 3 ≤ p ∧ p ∉ D)
  have hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p ∧ ¬p ∣ d ∧ (p:ℝ) ≤ level N := by
    intro p hp
    obtain ⟨hpz,hp3,hpD⟩ := mem_filter.mp hp
    have hpr := (mem_primes.mp hpz).1
    refine ⟨hpr,hp3,?_,(mem_primes.mp hpz).2⟩
    intro hpd
    have hd0 : d ≠ 0 := (prod_pos fun q hq => (hD q hq).1.pos).ne'
    have hmem := hpr.mem_primeFactors hpd hd0
    have heq : d.primeFactors = D := Nat.primeFactors_prod (fun q hq => (hD q hq).1)
    exact hpD (heq ▸ hmem)
  have hdpos : 0 < d := prod_pos fun q hq => (hD q hq).1.pos
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hdpos
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : 0 < (N:ℝ) := by linarith
  have hL : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL2 : 0 < log (N:ℝ)^2 := by positivity
  have hthird : (N:ℝ)^(1/3:ℝ) ≤ (N:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ hd0).mpr
    calc
      _ ≤ (N:ℝ)^(1/3:ℝ)*(N:ℝ)^(2/3:ℝ) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by rw [← rpow_add hN0]; norm_num
  have h1third : 1 ≤ (N:ℝ)^(1/3:ℝ) := by
    calc
      1 = (N:ℝ)^(0:ℝ) := (rpow_zero _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hone : 1 ≤ (N:ℝ)/(d:ℝ) := h1third.trans hthird
  have hcast : ((N/d+1:ℕ):ℝ) ≤ 2*(N:ℝ)/(d:ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (N:ℝ)/(d:ℝ)+1 := add_le_add (Nat.cast_div_le (m := N) (n := d)) le_rfl
      _ ≤ 2*((N:ℝ)/(d:ℝ)) := by linarith only [hone]
      _ = _ := by ring
  have hcost : 1 ≤ cost D := by
    unfold cost
    apply one_le_prod₀
    intro p hp
    exact one_le_exp_iff.mpr (by positivity)
  have hS := S_ge_one N
  have hST : 1 ≤ S N*T*cost D := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS hT) hcost
  have hprod' := hprod N hN T hT D hD
  have hBrun' := hBrun N d T P (level N) hz hP
  have hmain : C * ((N/d+1:ℕ):ℝ) * (∏ p ∈ P, decay N T p) ≤ 2*C*A*scale N*T*cost D/d := by
    calc
      _ ≤ C * ((N/d+1:ℕ):ℝ) * (A*S N*T*cost D/(log (N:ℝ))^2) :=
        mul_le_mul_of_nonneg_left hprod' (by positivity)
      _ ≤ C * (2*(N:ℝ)/(d:ℝ)) * (A*S N*T*cost D/(log (N:ℝ))^2) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hC.le)
        positivity
      _ = _ := by unfold scale; ring
  have herr' : level N^2 + level N ≤ scale N*T*cost D/d := by
    calc
      _ ≤ ((N:ℝ)/(d:ℝ))/(log (N:ℝ))^2 := (le_div_iff₀ hL2).mpr (herr.trans hthird)
      _ ≤ (S N*T*cost D)*(((N:ℝ)/(d:ℝ))/(log (N:ℝ))^2) :=
        le_mul_of_one_le_left (by positivity) hST
      _ = _ := by unfold scale; ring
  change (∑ n ∈ (hits N).filter (fun n : ℕ => d ∣ n), Vprod N T n) ≤ _
  calc
    _ ≤ C * ((N/d+1:ℕ):ℝ) * (∏ p ∈ P, decay N T p) + level N^2 + level N := hBrun'
    _ ≤ 2*C*A*scale N*T*cost D/d + scale N*T*cost D/d := by linarith only [hmain,herr']
    _ = _ := by change _ = (2*C*A+1)*scale N*T*cost D/d; ring

end MV

end

/- The integral representation used here is Mathlib's LSeries_eq_mul_integral'.
   Separating the floor from its argument gives a uniform error. -/
namespace MVEuler
open MeasureTheory Filter Asymptotics Finset
open scoped Topology

theorem zetaError {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s - s * (s - 1)⁻¹‖ ≤ ‖s‖ := by
  let F (t : ℝ) := (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s+1))
  let G (t : ℝ) := (t : ℂ) ^ (-s)
  have hO : (fun n : ℕ => ∑ _k ∈ Icc 1 n, ‖(1 : ℂ)‖) =O[atTop]
      (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    apply isBigO_of_le
    intro n
    simp [Nat.card_Icc]
  have hz : riemannZeta s = s * ∫ t in Set.Ioi (1 : ℝ), F t := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs hO]
    simp [F, Nat.card_Icc]
  have hi : IntegrableOn F (Set.Ioi (1 : ℝ)) := by
    by_contra hn
    rw [integral_undef hn, mul_zero] at hz
    exact riemannZeta_ne_zero_of_one_le_re hs.le hz
  have hg : (-s).re < -1 := by simpa
  have hG : IntegrableOn G (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt hg zero_lt_one
  have he : (∫ t in Set.Ioi (1 : ℝ), G t) = (s - 1)⁻¹ := by
    unfold G
    rw [integral_Ioi_cpow_of_lt hg zero_lt_one, Complex.ofReal_one,
      Complex.one_cpow, show -s+1 = -(s-1) by ring]
    rw [neg_div_neg_eq, one_div]
  rw [hz, ← he, ← mul_sub, ← integral_sub hi hG, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have ha : (-2 : ℝ) < -1 := by norm_num
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt ha zero_lt_one) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 := zero_lt_one.trans ht1
    have heq : G t = (t : ℂ) * (t : ℂ) ^ (-(s+1)) := by
      unfold G
      calc
        _ = (t : ℂ) ^ (1 + -(s+1)) := by congr 1; ring
        _ = _ := by rw [Complex.cpow_add _ _ (by exact_mod_cast ht0.ne'), Complex.cpow_one]
    dsimp only [F]
    rw [heq, ← sub_mul, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht0.le)),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    apply (mul_le_of_le_one_left (by positivity) (by linarith [Nat.lt_floor_add_one t])).trans
    apply Real.rpow_le_rpow_of_exponent_le ht1.le
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  · rw [integral_Ioi_rpow_of_lt ha zero_lt_one, Real.one_rpow]
    norm_num

end MVEuler

/- Uses Mathlib's exponential von Mangoldt series for the Riemann zeta function.
   Taking a difference on a vertical line makes every prime-power term nonnegative. -/
namespace MVEuler
open Real Finset ArithmeticFunction
noncomputable section

private def weight (n : ℕ) : ℝ := Λ n / Real.log n

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)

private lemma logSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (weight n : ℂ)) s := by
  have h := LSeriesSummable_one_iff.mpr hs
  rw [LSeriesSummable, ← summable_norm_iff] at h ⊢
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => LSeries.norm_term_le s ?_)
  simp only [Pi.one_apply, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg n)]
  by_cases hlog : Real.log n = 0
  · simp [weight, hlog]
  exact (div_le_one ((Real.log_natCast_nonneg n).lt_of_ne (Ne.symm hlog))).mpr
    vonMangoldt_le_log

private lemma realTerm (a t : ℝ) (n : ℕ) :
    (LSeries.term (fun m => (weight m : ℂ)) (a + Complex.I * t) n).re =
      weight n * Real.exp (-(a * Real.log n)) * Real.cos (t * Real.log n) := by
  by_cases hn : n = 0
  · simp [hn,weight]
  rw [LSeries.term_def₀ (by simp [weight]), Complex.cpow_def_of_ne_zero
    (by exact_mod_cast hn : (n : ℂ) ≠ 0), ← Complex.natCast_log]
  simp only [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add, add_zero, sub_zero,
    one_mul, mul_neg, Real.cos_neg]
  rw [mul_comm (Real.log n) a, mul_comm (Real.log n) t, mul_assoc]

private theorem logSeries {a : ℝ} (ha : 1 < a) (t : ℝ) :
    HasSum (fun n : ℕ => weight n * Real.exp (-(a * Real.log n)) * Real.cos (t * Real.log n))
      (Real.log ‖riemannZeta (a + Complex.I * t)‖) := by
  have hs : 1 < ((a : ℂ) + Complex.I * t).re := by simpa
  have hz : Complex.exp (LSeries (fun n => (weight n : ℂ)) (a + Complex.I * t)) =
      riemannZeta (a + Complex.I * t) := by
    simpa only [weight, Complex.ofReal_div] using riemannZeta_eq_exp_LSeries hs
  rw [← hz, Complex.norm_exp, Real.log_exp]
  simpa only [LSeries, realTerm] using Complex.hasSum_re (logSummable hs).hasSum

theorem primeEstimate {a : ℝ} (ha : 1 < a) (t : ℝ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ p ∈ P, Real.exp (-(a * Real.log p)) * (1 - Real.cos (t * Real.log p))) ≤
      Real.log ‖riemannZeta a‖ - Real.log ‖riemannZeta (a + Complex.I * t)‖ := by
  have hh := (logSeries ha 0).sub (logSeries ha t)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Real.cos_zero, mul_one,
    ← mul_one_sub] at hh
  rw [← hh.tsum_eq]
  refine le_trans (le_of_eq ?_) (hh.summable.sum_le_tsum P ?_)
  · apply sum_congr rfl
    intro p hp
    have hp' := hP p hp
    simp [weight, vonMangoldt_apply_prime hp', hp'.log_ne_zero]
  · intro n _
    exact mul_nonneg (mul_nonneg (weight_nonneg n) (Real.exp_pos _).le)
      (sub_nonneg.mpr (Real.cos_le_one _))

end
end MVEuler

/- Uses the three-cosine product inequality proved in Mathlib's
   NumberTheory.LSeries.Nonvanishing for the trivial character modulo one. -/
namespace MVEuler
open Real

private lemma zetaUpper {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + ‖s - 1‖⁻¹) := by
  have h := norm_le_norm_sub_add (riemannZeta s) (s * (s - 1)⁻¹)
  rw [norm_mul, norm_inv] at h
  rw [mul_add, mul_one]
  exact h.trans (add_le_add_left (zetaError hs) _)

private lemma zetaLower {s : ℂ} (hs : 1 < s.re) (hd : ‖s - 1‖ ≤ 1/2) :
    1 ≤ ‖riemannZeta s‖ * (2 * ‖s - 1‖) := by
  have h1 : s ≠ 1 := fun h => by simp [h] at hs
  have hd0 : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have h := norm_le_norm_sub_add (s * (s-1)⁻¹) (riemannZeta s)
  rw [norm_sub_rev, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hd0] at h
  have hn : 1 ≤ ‖s‖ := hs.le.trans (Complex.re_le_norm s)
  have h' := zetaError hs
  nlinarith only [hn, h, mul_le_mul_of_nonneg_right h' hd0.le,
    mul_le_mul_of_nonneg_left hd (norm_nonneg s)]

private lemma tripleLog {x : ℝ} (hx : 0 < x) (t : ℝ) :
    0 ≤ 3 * log ‖riemannZeta (1 + (x : ℂ))‖ +
      4 * log ‖riemannZeta (1 + (x : ℂ) + Complex.I * t)‖ +
        log ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * t)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one
    (1 : DirichletCharacter ℂ 1) hx t
  simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
    norm_mul, norm_pow] at h
  have h₀ : 0 < ‖riemannZeta (1 + (x : ℂ))‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp; exact hx.le))
  have h₁ : 0 < ‖riemannZeta (1 + (x : ℂ) + Complex.I * t)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp; exact hx.le))
  have h₂ : 0 < ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * t)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp; exact hx.le))
  have hh := log_nonneg h
  rw [log_mul (by positivity) h₂.ne', log_mul (by positivity) (by positivity),
    log_pow, log_pow] at hh
  norm_num at hh
  exact hh

private lemma largeHeight {x t : ℝ} (hx : 0 < x) (hx' : x ≤ 1/8)
    (ht : 1/4 ≤ |t|) :
    ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * t)‖ ≤ 30 * |t| := by
  let s := 1 + (x : ℂ) + 2 * Complex.I * t
  have hs : 1 < s.re := by simp [s, hx]
  have hd : 1/2 ≤ ‖s - 1‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    simp [s, abs_mul]
    linarith
  have hu : ‖s‖ ≤ 10 * |t| := by
    calc
      _ ≤ ‖1 + (x : ℂ)‖ + ‖2 * Complex.I * (t : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ)‖ + ‖2 * Complex.I * (t : ℂ)‖ :=
        (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by
        simp [abs_of_pos hx]
        linarith
  have hinv : ‖s - 1‖⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖s - 1‖)]
    linarith
  exact (zetaUpper hs).trans ((mul_le_mul hu (show 1 + ‖s - 1‖⁻¹ ≤ 3 by linarith)
    (by positivity) (by positivity)).trans_eq (by ring))

theorem ratioBound {x t r : ℝ} (hx : 0 < x) (hx' : x ≤ 1/8)
    (hr : 1 ≤ r) (ht : |t| ≤ 256 * x * r) :
    log ‖riemannZeta (1 + (x : ℂ))‖ -
      log ‖riemannZeta (1 + (x : ℂ) + Complex.I * t)‖ ≤
        7/4 * log r + 4 * log 8192 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hrl := log_nonneg hr
  have hK := log_nonneg (by norm_num : (1 : ℝ) ≤ 8192)
  have hs₀ : 1 < (1 + (x : ℂ)).re := by simp [hx]
  have hs₁ : 1 < (1 + (x : ℂ) + Complex.I * t).re := by simp [hx]
  have hp₀ : 0 < ‖riemannZeta (1 + (x : ℂ))‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re hs₀.le)
  have hz₀ : log ‖riemannZeta (1 + (x : ℂ))‖ + log x ≤ log 8192 := by
    rw [← log_mul hp₀.ne' hx.ne']
    apply log_le_log (by positivity)
    have hnorm : ‖1 + (x : ℂ)‖ ≤ 1 + x := by
      simpa [abs_of_pos hx] using norm_add_le (1 : ℂ) (x : ℂ)
    calc
      _ ≤ ‖1 + (x : ℂ)‖ * (1 + x⁻¹) * x := by
        simpa [abs_of_pos hx] using mul_le_mul_of_nonneg_right (zetaUpper hs₀) hx.le
      _ = ‖1 + (x : ℂ)‖ * (x + 1) := by rw [mul_assoc, add_mul, one_mul, inv_mul_cancel₀ hx.ne']
      _ ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  rcases le_total |t| (1/4) with hsmall | hlarge
  · let s := 1 + (x : ℂ) + Complex.I * t
    have hd : ‖s - 1‖ ≤ x + |t| := by
      rw [show s - 1 = x + Complex.I * (t : ℂ) by dsimp [s]; ring]
      simpa [abs_of_pos hx] using norm_add_le (x : ℂ) (Complex.I * t)
    have h : 1 ≤ ‖riemannZeta s‖ * (8192 * x * r) :=
      (zetaLower hs₁ (by change ‖s - 1‖ ≤ 1/2; linarith)).trans
        (mul_le_mul_of_nonneg_left (by
          change 2 * ‖s - 1‖ ≤ _
          nlinarith [le_mul_of_one_le_right hx.le hr]) (norm_nonneg _))
    have hp : 0 < ‖riemannZeta s‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re hs₁.le)
    have h' := log_nonneg h
    rw [log_mul hp.ne' (by positivity), log_mul (by positivity) hr0.ne',
      log_mul (by norm_num) hx.ne'] at h'
    dsimp [s] at h'
    linarith only [hz₀,h',hrl,hK]
  · have hxlog : 0 ≤ log 8192 + log x + log r := by
      rw [← log_mul (by norm_num) hx.ne', ← log_mul (by positivity) hr0.ne']
      apply log_nonneg
      linarith only [hlarge, ht]
    have hz₂ : log ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * t)‖ ≤
        log 8192 + log x + log r := by
      rw [← log_mul (by norm_num) hx.ne', ← log_mul (by positivity) hr0.ne']
      apply log_le_log (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp; exact hx.le)))
      apply (largeHeight hx hx' hlarge).trans
      linarith only [ht, abs_nonneg t]
    linarith only [tripleLog hx t, hz₀, hz₂, hxlog, hK]

end MVEuler

namespace MVEuler
open Real Finset

private theorem weightComparison {N p : ℕ} (hp : Nat.Prime p) (hpn : p ≤ N)
    {x : ℝ} (hx : 0 < x) (he : x * log N = 1/64)
    (t : ℝ) :
    (63/32 : ℝ) * (((1 - cos (t * log p)) / 2) / (p : ℝ)) ≤
      exp (-((1+x) * log p)) * (1 - cos (t * log p)) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hxp : x * log p ≤ 1/64 :=
    (mul_le_mul_of_nonneg_left (log_le_log hp0 (by exact_mod_cast hpn)) hx.le).trans_eq he
  have he' : 63/64 ≤ exp (-(x * log p)) := by
    linarith only [Real.add_one_le_exp (-(x * log p)), hxp]
  rw [show -((1+x) * log p) = -(x * log p) + -log p by ring,
    exp_add, exp_neg (log p), exp_log hp0]
  calc
    _ = 63/64 * (p : ℝ)⁻¹ * (1 - cos (t * log p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' (by positivity))
      (sub_nonneg.mpr (cos_le_one _))

theorem bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 3 ≤ N → ∀ (j : ℤ),
    ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ p ≤ N) →
    (∑ p ∈ P, ((1 - Real.cos ((j : ℝ) * Real.pi * Real.log p / Real.log N)) / 2) / (p : ℝ)) ≤
        (15/16 : ℝ) * Real.log (1 + |(j : ℝ)|) + C := by
  have hK := log_nonneg (by norm_num : (1 : ℝ) ≤ 8192)
  refine ⟨4 * log 8192, by positivity, ?_⟩
  intro N hN j P hP
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 1/2 ≤ log N := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hN0)
    rw [log_inv] at h
    have hn : (N : ℝ)⁻¹ ≤ 1/2 := by
      rw [inv_le_iff_one_le_mul₀ hN0]
      linarith
    linarith
  have hL0 : 0 < log N := by linarith
  let x := 1 / (64 * log N)
  let t := (j : ℝ) * π / log N
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1/8 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : x * log N = 1/64 := by unfold x; field_simp
  have ht : |t| ≤ 256 * x * (1 + |(j : ℝ)|) := by
    unfold t x
    rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hL0]
    field_simp
    nlinarith [Real.pi_lt_four, abs_nonneg (j : ℝ)]
  have hr : 1 ≤ 1 + |(j : ℝ)| := by simp
  have h := primeEstimate (show 1 < 1+x by linarith) t P (fun p hp => (hP p hp).1)
  rw [Complex.ofReal_add, Complex.ofReal_one] at h
  have hh := h.trans (ratioBound hx hx' hr ht)
  have hsum : (63/32 : ℝ) *
      (∑ p ∈ P, ((1 - cos ((j : ℝ) * π * log p / log N)) / 2) / (p : ℝ)) ≤
      7/4 * log (1 + |(j : ℝ)|) + 4 * log 8192 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) hh
    intro p hp
    rw [show (j : ℝ) * π * log p / log N = t * log p by dsimp [t]; ring]
    exact weightComparison (hP p hp).1 (hP p hp).2 hx he t
  linarith only [hsum, log_nonneg hr, hK]

end MVEuler

-- Weighted powerset expansion and the elementary Markov inequality for the logarithmic cost.
noncomputable section
open Finset
open scoped Real
namespace MV

def expandWeight (N : ℕ) (j : ℤ) (D : Finset ℕ) : ℝ := ∏ p ∈ D, B N j p

def expandGood (N : ℕ) (s : Finset ℕ) : Finset (Finset ℕ) :=
  s.powerset.filter fun D => ((D.prod id : ℕ) : ℝ) ≤ (N:ℝ)^(2/3:ℝ)

lemma expandWeight_nonneg (N : ℕ) (j : ℤ) (D : Finset ℕ) : 0 ≤ expandWeight N j D :=
  prod_nonneg fun p _ => (B_mem N j p).1

private lemma weighted_moment (s : Finset ℕ) (b c : ℕ → ℝ)
    (hb : ∀ p ∈ s, b p ∈ Set.Icc (0:ℝ) 1) (hc : ∀ p ∈ s, 0 ≤ c p) :
    2 * (∑ D ∈ s.powerset, (∏ p ∈ D, b p) * (∑ p ∈ D, c p)) ≤
      (∏ p ∈ s, (1+b p)) * (∑ p ∈ s, c p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hba := hb a (mem_insert_self _ _)
    have hca := hc a (mem_insert_self _ _)
    have hbs : ∀ p ∈ s, b p ∈ Set.Icc (0:ℝ) 1 := fun p hp => hb p (mem_insert_of_mem hp)
    have hcs : ∀ p ∈ s, 0 ≤ c p := fun p hp => hc p (mem_insert_of_mem hp)
    let E := ∑ D ∈ s.powerset, (∏ p ∈ D, b p) * (∑ p ∈ D, c p)
    let W := ∏ p ∈ s, (1+b p)
    have hW : 0 ≤ W := prod_nonneg fun p hp => by linarith [(hbs p hp).1]
    have hE : 2*E ≤ W * ∑ p ∈ s, c p := ih hbs hcs
    have hsum : (∑ D ∈ s.powerset, (∏ p ∈ insert a D, b p) * (∑ p ∈ insert a D, c p)) =
        b a * (c a * W + E) := by
      calc
        _ = ∑ D ∈ s.powerset, b a * (c a * (∏ p ∈ D, b p) + (∏ p ∈ D, b p) * (∑ p ∈ D, c p)) := by
          apply sum_congr rfl
          intro D hD
          have hna : a ∉ D := fun haD => ha (mem_powerset.mp hD haD)
          rw [prod_insert hna, sum_insert hna]
          ring
        _ = _ := by rw [← mul_sum, sum_add_distrib, ← mul_sum, ← prod_one_add]
    rw [sum_powerset_insert ha, hsum, prod_insert ha, sum_insert ha]
    change 2*(E + b a*(c a*W+E)) ≤ ((1+b a)*W)*(c a+∑ p ∈ s, c p)
    calc
      _ = (1+b a)*(2*E) + (2*b a)*(c a*W) := by ring
      _ ≤ (1+b a)*(W*∑ p ∈ s, c p) + (1+b a)*(c a*W) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hE (by linarith [hba.1]))
          (mul_le_mul_of_nonneg_right (by linarith [hba.2]) (mul_nonneg hca hW))
      _ = _ := by ring

lemma expand_log_prod (D : Finset ℕ) (hD : ∀ p ∈ D, Nat.Prime p) :
    Real.log ((D.prod id : ℕ):ℝ) = ∑ p ∈ D, Real.log p := by
  push_cast
  exact Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hD p hp).ne_zero)

lemma expand_prod_pos (D : Finset ℕ) (hD : ∀ p ∈ D, Nat.Prime p) : 0 < D.prod id :=
  prod_pos fun p hp => (hD p hp).pos

lemma expand_markov {N n : ℕ} (hN : 3 ≤ N) (hn : 2 ≤ n) (hnN : n < N) (j : ℤ) :
    (∏ p ∈ n.primeFactors, (1+B N j p)) ≤ 4 * ∑ D ∈ expandGood N n.primeFactors, expandWeight N j D := by
  let s := n.primeFactors
  let W := ∏ p ∈ s, (1+B N j p)
  let bad := s.powerset.filter fun D => ¬ ((D.prod id : ℕ):ℝ) ≤ (N:ℝ)^(2/3:ℝ)
  let E := ∑ D ∈ s.powerset, expandWeight N j D * (∑ p ∈ D, Real.log p)
  let J := ∑ D ∈ bad, expandWeight N j D
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hW : 0 ≤ W := prod_nonneg fun p _ => by linarith [(B_mem N j p).1]
  have hlog (p : ℕ) (hp : p ∈ s) : 0 ≤ Real.log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have hsumlog : (∑ p ∈ s, Real.log p) ≤ Real.log (N:ℝ) := by
    rw [← expand_log_prod s (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    apply Real.log_le_log
    · exact_mod_cast expand_prod_pos s (fun p hp => Nat.prime_of_mem_primeFactors hp)
    · exact_mod_cast (Nat.le_of_dvd (by omega : 0 < n) (Nat.prod_primeFactors_dvd n)).trans hnN.le
  have hE : 2*E ≤ W * Real.log (N:ℝ) :=
    (weighted_moment s (B N j) (fun p => Real.log p) (fun p _ => B_mem N j p) hlog).trans
      (mul_le_mul_of_nonneg_left hsumlog hW)
  have hbad : (2/3 * Real.log (N:ℝ))*J ≤ E := by
    dsimp only [J,E]
    rw [mul_sum]
    calc
      _ ≤ ∑ D ∈ bad, expandWeight N j D * (∑ p ∈ D, Real.log p) := by
        apply sum_le_sum
        intro D hD
        have hDsub : D ⊆ s := mem_powerset.mp (mem_filter.mp hD).1
        have hprime : ∀ p ∈ D, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hDsub hp)
        have hle : (2/3:ℝ)*Real.log N ≤ ∑ p ∈ D, Real.log p := by
          rw [← Real.log_rpow hN0, ← expand_log_prod D hprime]
          exact Real.log_le_log (Real.rpow_pos_of_pos hN0 _) (le_of_lt (lt_of_not_ge (mem_filter.mp hD).2))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hle (expandWeight_nonneg N j D)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro D hD _
        exact mul_nonneg (expandWeight_nonneg N j D) (sum_nonneg fun p hp => hlog p (mem_powerset.mp hD hp))
  have hJ : (4/3:ℝ)*J ≤ W := by
    apply (mul_le_mul_iff_of_pos_right hL).mp
    linarith only [hE,hbad]
  have hsplit : (∑ D ∈ expandGood N s, expandWeight N j D) + J = W := by
    unfold expandGood J bad W
    rw [sum_filter_add_sum_filter_not]
    exact (prod_one_add s).symm
  change W ≤ _
  linarith only [hsplit,hJ]

end MV

end

-- Combines the weighted Markov truncation with MVEuler.bound (Ptolemy/Astra,
-- this proof bundle) and the fixed-modulus estimate from FixedBase.
noncomputable section
open Finset Filter
open scoped Real Topology
namespace MV

def expandPrimes (N : ℕ) : Finset ℕ := (range (N+1)).filter Nat.Prime

def expandFactor (N : ℕ) (j : ℤ) (p : ℕ) : ℝ := B N j p * Real.exp (2/(p:ℝ)) / (p:ℝ)

lemma expandPrimes_spec {N p : ℕ} (hp : p ∈ expandPrimes N) : Nat.Prime p ∧ p ≤ N := by
  have h := mem_filter.mp hp
  exact ⟨h.2, Nat.lt_succ_iff.mp (mem_range.mp h.1)⟩

lemma expandGood_subset {N : ℕ} {s t : Finset ℕ} (h : s ⊆ t) : expandGood N s ⊆ expandGood N t := by
  intro D hD
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp hD).1).trans h), (mem_filter.mp hD).2⟩

lemma expand_Vprod_nonneg (N : ℕ) (T : ℝ) (n : ℕ) : 0 ≤ Vprod N T n :=
  prod_nonneg fun p _ => (V_mem N T p).1

lemma expandFactor_nonneg (N : ℕ) (j : ℤ) (p : ℕ) : 0 ≤ expandFactor N j p := by
  unfold expandFactor
  positivity [(B_mem N j p).1]

lemma expand_factor_product (N : ℕ) (j : ℤ) (D : Finset ℕ) :
    (∏ p ∈ D, expandFactor N j p) = expandWeight N j D * cost D / (D.prod id : ℕ) := by
  unfold expandFactor expandWeight cost
  rw [prod_div_distrib, prod_mul_distrib]
  push_cast
  rfl

lemma expand_factor_bound (N : ℕ) (j : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    expandFactor N j p ≤ B N j p / p + 4 / (p:ℝ)^2 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hB := B_mem N j p
  have hv : 0 ≤ 2 / (p:ℝ) := by positivity
  have hv1 : 2 / (p:ℝ) ≤ 1 := (div_le_one hp0).mpr hp2
  have he := Real.abs_exp_sub_one_le (x := 2 / (p:ℝ)) (by rwa [abs_of_nonneg hv])
  rw [abs_of_nonneg hv] at he
  have he' : Real.exp (2 / (p:ℝ)) ≤ 1 + 4/(p:ℝ) := by
    calc
      _ ≤ 1 + 2*(2/(p:ℝ)) := by linarith only [le_abs_self (Real.exp (2/(p:ℝ))-1), he]
      _ = _ := by ring
  unfold expandFactor
  calc
    _ ≤ B N j p * (1+4/(p:ℝ)) / (p:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he' hB.1) hp0.le
    _ = B N j p / p + (B N j p) * (4/(p:ℝ)^2) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (by positivity : 0 ≤ 4/(p:ℝ)^2) hB.2)

lemma expand_euler_bound : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 3 ≤ N → ∀ j : ℤ,
    (∏ p ∈ expandPrimes N, (1 + expandFactor N j p)) ≤ C * freq j^(15/16:ℝ) := by
  obtain ⟨C, hC, hEuler⟩ := MVEuler.bound
  let H := ∑' n : ℕ, 1/(n:ℝ)^2
  refine ⟨Real.exp (C+4*H), Real.exp_pos _, ?_⟩
  intro N hN j
  have hF : 0 < freq j := by linarith [freq_ge_one j]
  have hS : (∑ p ∈ expandPrimes N, 1/(p:ℝ)^2) ≤ H :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).sum_le_tsum _ (fun _ _ => by positivity)
  have hE : (∑ p ∈ expandPrimes N, B N j p / (p:ℝ)) ≤ (15/16:ℝ)*Real.log (freq j)+C :=
    hEuler N hN j _ (fun p hp => expandPrimes_spec hp)
  have hsum : (∑ p ∈ expandPrimes N, expandFactor N j p) ≤ (15/16:ℝ)*Real.log (freq j)+C+4*H := by
    calc
      _ ≤ ∑ p ∈ expandPrimes N, (B N j p / p + 4/(p:ℝ)^2) :=
        sum_le_sum fun p hp => expand_factor_bound N j (expandPrimes_spec hp).1
      _ = (∑ p ∈ expandPrimes N, B N j p / p) + 4*(∑ p ∈ expandPrimes N, 1/(p:ℝ)^2) := by
        rw [sum_add_distrib, mul_sum]
        congr 1
        apply sum_congr rfl
        intro p hp
        ring
      _ ≤ _ := by linarith only [hS,hE]
  calc
    _ ≤ ∏ p ∈ expandPrimes N, Real.exp (expandFactor N j p) := by
      apply Finset.prod_le_prod₀
      · intro p hp; linarith [expandFactor_nonneg N j p]
      · intro p hp; simpa [add_comm] using Real.add_one_le_exp (expandFactor N j p)
    _ = Real.exp (∑ p ∈ expandPrimes N, expandFactor N j p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((15/16:ℝ)*Real.log (freq j)+C+4*H) := Real.exp_le_exp.mpr hsum
    _ = _ := by rw [Real.rpow_def_of_pos hF, ← Real.exp_add]; congr 1; ring

lemma expand_hit_info {N n : ℕ} (hn : n ∈ hits N) : 2 ≤ n ∧ n < N :=
  mem_Ico.mp (mem_filter.mp hn).1

lemma expand_inner {N n : ℕ} (hN : 3 ≤ N) (hn : n ∈ hits N) (j : ℤ) (T : ℝ) :
    major N j T n ≤ 4 * (∑ D ∈ expandGood N (expandPrimes N),
      if D.prod id ∣ n then expandWeight N j D * Vprod N T n else 0) := by
  have hi := expand_hit_info hn
  have hprime : n.primeFactors ⊆ expandPrimes N := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have h := Nat.le_of_mem_primeFactors hp; omega), Nat.prime_of_mem_primeFactors hp⟩
  have hDsub := expandGood_subset (N := N) hprime
  have hdvd (D : Finset ℕ) (hD : D ∈ expandGood N n.primeFactors) : D.prod id ∣ n :=
    (prod_dvd_prod_of_subset _ _ id (mem_powerset.mp (mem_filter.mp hD).1)).trans (Nat.prod_primeFactors_dvd n)
  have hV := expand_Vprod_nonneg N T n
  calc
    _ = Vprod N T n * (∏ p ∈ n.primeFactors, (1+B N j p)) := by rw [major, Vprod, prod_mul_distrib]
    _ ≤ Vprod N T n * (4 * ∑ D ∈ expandGood N n.primeFactors, expandWeight N j D) :=
      mul_le_mul_of_nonneg_left (expand_markov hN hi.1 hi.2 j) hV
    _ = 4 * (∑ D ∈ expandGood N n.primeFactors, if D.prod id ∣ n then expandWeight N j D * Vprod N T n else 0) := by
      rw [← mul_assoc, mul_comm (Vprod N T n) 4, mul_assoc, mul_sum]
      congr 1
      apply sum_congr rfl
      intro D hD
      rw [ite_eq_left (hdvd D hD), mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg hDsub
      intro D _ _
      split_ifs
      · exact mul_nonneg (expandWeight_nonneg N j D) hV
      · rfl

lemma expand_sum_bound {N : ℕ} (hN : 3 ≤ N) {C : ℝ} (hC : 0 < C)
    (hs : ∀ T : ℝ, 1 ≤ T → ∀ (D : Finset ℕ), (∀ p ∈ D, Nat.Prime p ∧ p ≤ N) →
      ((D.prod id : ℕ):ℝ) ≤ (N:ℝ)^(2/3:ℝ) →
      (∑ n ∈ (hits N).filter (fun n : ℕ => D.prod id ∣ n), Vprod N T n) ≤ C*scale N*T*cost D/(D.prod id : ℕ))
    (j : ℤ) (T : ℝ) (hT : 1 ≤ T) :
    (∑ n ∈ hits N, major N j T n) ≤ (4*C*scale N*T) * ∏ p ∈ expandPrimes N, (1+expandFactor N j p) := by
  let Q := expandPrimes N
  let R := expandGood N Q
  have hbase : 0 ≤ 4*C*scale N*T := by have := scale_pos hN; positivity
  have hD (D : Finset ℕ) (hD : D ∈ R) : (∀ p ∈ D, Nat.Prime p ∧ p ≤ N) :=
    fun p hp => expandPrimes_spec (mem_powerset.mp (mem_filter.mp hD).1 hp)
  calc
    _ ≤ ∑ n ∈ hits N, 4 * (∑ D ∈ R, if D.prod id ∣ n then expandWeight N j D * Vprod N T n else 0) :=
      sum_le_sum fun n hn => expand_inner hN hn j T
    _ = 4 * (∑ D ∈ R, expandWeight N j D * ∑ n ∈ (hits N).filter (fun n : ℕ => D.prod id ∣ n), Vprod N T n) := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro D hD'
      rw [mul_sum, sum_filter]
    _ ≤ 4 * (∑ D ∈ R, expandWeight N j D * (C * scale N * T * cost D / (D.prod id : ℕ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro D hD'
      exact mul_le_mul_of_nonneg_left (hs T hT D (hD D hD') (mem_filter.mp hD').2) (expandWeight_nonneg N j D)
    _ = (4*C*scale N*T) * (∑ D ∈ R, ∏ p ∈ D, expandFactor N j p) := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro D hD'
      rw [expand_factor_product]
      ring
    _ ≤ (4*C*scale N*T) * (∑ D ∈ Q.powerset, ∏ p ∈ D, expandFactor N j p) := by
      apply mul_le_mul_of_nonneg_left _ hbase
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun D _ _ => prod_nonneg fun p _ => expandFactor_nonneg N j p)
    _ = _ := by rw [← prod_one_add]

theorem sieve (h : Fixed) : Sieve := by
  obtain ⟨C, hC, hFixed⟩ := h
  obtain ⟨K, hK, hEuler⟩ := expand_euler_bound
  refine ⟨4*C*K, by positivity, ?_⟩
  filter_upwards [hFixed, eventually_ge_atTop (3:ℕ)] with N hNfixed hN
  intro j T hT
  have hbase : 0 ≤ 4*C*scale N*T := by have := scale_pos hN; positivity
  calc
    _ ≤ (4*C*scale N*T) * ∏ p ∈ expandPrimes N, (1+expandFactor N j p) :=
      expand_sum_bound hN hC hNfixed j T hT
    _ ≤ (4*C*scale N*T) * (K * freq j^(15/16:ℝ)) :=
      mul_le_mul_of_nonneg_left (hEuler N hN j) hbase
    _ = _ := by ring

end MV

end

noncomputable section
open Complex Set
open scoped Real
namespace MVFour

private def B (t : ℝ) : ℝ := t^3 - 3*t^2/2 + t/2

private lemma bernThree (t : ℝ) : bernoulliFun 3 t = B t := by
  have h : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, h, B]
  ring

private lemma bEval (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    periodizedBernoulli 3 (t : UnitAddCircle) = B t := by
  rw [← bernThree]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [AddCircle.coe_period, bernoulliFun_endpoints_eq_of_ne_one (by decide : (3:ℕ) ≠ 1)]
    change periodizedBernoulli 3 ((0 : ℝ) : UnitAddCircle) = _
    apply AddCircle.liftIco_coe_apply
    norm_num
  · apply AddCircle.liftIco_coe_apply
    simpa using (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1, hlt⟩)

private lemma shape (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (max (1-2*x) 0)^2 = 1/2 + (16/3) *
      (periodizedBernoulli 3 ((x/2-1/4 : ℝ) : UnitAddCircle) -
      3*periodizedBernoulli 3 ((x/2 : ℝ) : UnitAddCircle) +
      3*periodizedBernoulli 3 ((x/2+1/4 : ℝ) : UnitAddCircle) -
      periodizedBernoulli 3 ((x/2+1/2 : ℝ) : UnitAddCircle)) := by
  have h0 := hx.1
  have h1 := hx.2
  rw [bEval (x/2) (by constructor <;> linarith),
      bEval (x/2+1/4) (by constructor <;> linarith),
      bEval (x/2+1/2) (by constructor <;> linarith)]
  by_cases h : x ≤ 1/2
  · rw [max_eq_left (by linarith)]
    have heq : ((x/2-1/4 : ℝ) : UnitAddCircle) = ((x/2+3/4 : ℝ) : UnitAddCircle) := by
      rw [show x/2+3/4 = x/2-1/4+1 by ring]
      exact (AddCircle.coe_add_period _ _).symm
    rw [heq, bEval _ (by constructor <;> linarith)]
    unfold B
    ring
  · rw [max_eq_right (by linarith), bEval _ (by constructor <;> linarith)]
    unfold B
    ring

private def bc (j : ℤ) : ℂ := -6 / (2 * (π : ℂ) * I * j)^3

private lemma bsum (v : UnitAddCircle) :
    HasSum (fun j : ℤ => bc j * fourier j v) (periodizedBernoulli 3 v : ℂ) := by
  let f : C(UnitAddCircle, ℂ) := ⟨fun v => periodizedBernoulli 3 v,
    continuous_ofReal.comp (periodizedBernoulli.continuous (by decide))⟩
  have heq (j : ℤ) : fourierCoeff f j = bc j := by
    change fourierCoeff ((↑) ∘ periodizedBernoulli 3 : UnitAddCircle → ℂ) j = bc j
    rw [fourierCoeff_bernoulli_eq (by decide : (3:ℕ) ≠ 0)]
    norm_num [bc, Nat.factorial]
  have hs : Summable (fourierCoeff f) := by
    have hb : Summable bc := by
      unfold bc
      simpa [Nat.factorial] using (summable_bernoulli_fourier (k := 3) (by decide))
    exact hb.congr (fun j => (heq j).symm)
  have hv := has_pointwise_sum_fourier_series_of_summable hs v
  simp_rw [heq, smul_eq_mul] at hv
  exact hv

private lemma fadd (j : ℤ) (v w : UnitAddCircle) :
    fourier j (v+w) = fourier j v * fourier j w := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

def coef (j : ℤ) : ℂ := (if j = 0 then 1/2 else 0) + (16/3)*bc j*
  (fourier j ((-1/4 : ℝ) : UnitAddCircle) - 3 +
   3*fourier j ((1/4 : ℝ) : UnitAddCircle) - fourier j ((1/2 : ℝ) : UnitAddCircle))

lemma expansion (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun j : ℤ => coef j * Complex.exp (2 * (π : ℂ) * I * j * x / 2))
      ((max (1-2*x) 0)^2 : ℝ) := by
  let u := ((x/2 : ℝ) : UnitAddCircle)
  have h1 := bsum (u + ((-1/4 : ℝ) : UnitAddCircle))
  have h2 := (bsum u).mul_left 3
  have h3 := (bsum (u + ((1/4 : ℝ) : UnitAddCircle))).mul_left 3
  have h4 := bsum (u + ((1/2 : ℝ) : UnitAddCircle))
  have h := (((h1.sub h2).add h3).sub h4).mul_left (16/3 : ℂ)
  have hz : HasSum (fun j : ℤ => if j = 0 then (1/2 : ℂ) else 0) (1/2 : ℂ) := by
    simpa using (hasSum_single (f := fun j : ℤ => if j = 0 then (1/2 : ℂ) else 0) 0
      (fun b hb => by simp [hb]) (SummationFilter.unconditional ℤ))
  have hf := hz.add h
  convert hf using 1
  · funext j
    have he : Complex.exp (2 * (π : ℂ) * I * j * x / 2) = fourier j u := by
      change _ = fourier j ((x/2 : ℝ) : UnitAddCircle)
      rw [fourier_coe_apply]
      push_cast
      congr 1
      ring
    rw [he]
    simp only [coef, fadd]
    by_cases hj : j = 0
    · subst j; simp [bc]
    · simp [hj]
      ring
  · dsimp only [u]
    rw [← AddCircle.coe_add, ← AddCircle.coe_add, ← AddCircle.coe_add]
    rw [show x/2 + -1/4 = x/2-1/4 by ring]
    have hshape := congrArg (fun r : ℝ => (r : ℂ)) (shape x hx)
    push_cast at hshape ⊢
    exact hshape

private lemma fnorm (j : ℤ) (v : UnitAddCircle) : ‖fourier j v‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

lemma coef_bound (j : ℤ) : ‖coef j‖ ≤ 256 / (1 + |(j : ℝ)|)^3 := by
  by_cases hj : j = 0
  · subst j
    norm_num [coef, bc, norm_div]
  have ha : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hpos : 0 < |(j : ℝ)| := by linarith
  have hπ := Real.pi_gt_three
  have hden : (1 + |(j : ℝ)|)^3 ≤ (2 * π * |(j : ℝ)|)^3 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ π - 1 by linarith) (abs_nonneg (j : ℝ))]
  have hbr : ‖fourier j ((-1/4 : ℝ) : UnitAddCircle) - 3 +
      3*fourier j ((1/4 : ℝ) : UnitAddCircle) - fourier j ((1/2 : ℝ) : UnitAddCircle)‖ ≤ 8 := by
    calc
      _ ≤ ‖fourier j ((-1/4 : ℝ) : UnitAddCircle) - 3 +
          3*fourier j ((1/4 : ℝ) : UnitAddCircle)‖ + ‖fourier j ((1/2 : ℝ) : UnitAddCircle)‖ := norm_sub_le _ _
      _ ≤ (‖fourier j ((-1/4 : ℝ) : UnitAddCircle) - 3‖ +
          ‖3*fourier j ((1/4 : ℝ) : UnitAddCircle)‖) + ‖fourier j ((1/2 : ℝ) : UnitAddCircle)‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ (‖fourier j ((-1/4 : ℝ) : UnitAddCircle)‖ + ‖(3:ℂ)‖ +
          ‖3*fourier j ((1/4 : ℝ) : UnitAddCircle)‖) + ‖fourier j ((1/2 : ℝ) : UnitAddCircle)‖ := by
            gcongr; exact norm_sub_le _ _
      _ = 8 := by rw [norm_mul, fnorm, fnorm, fnorm]; norm_num
  have hb : ‖bc j‖ = 6 / (2 * π * |(j : ℝ)|)^3 := by
    simp [bc, norm_pow, Complex.norm_intCast, abs_of_nonneg Real.pi_pos.le]
  unfold coef
  rw [ite_eq_right hj, zero_add, norm_mul, norm_mul, hb]
  have hconst : ‖(16/3 : ℂ)‖ = 16/3 := by norm_num [norm_div]
  rw [hconst]
  calc
    _ ≤ (16/3) * (6 / (2 * π * |(j : ℝ)|)^3) * 8 := by gcongr
    _ = 256 / (2 * π * |(j : ℝ)|)^3 := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

end MVFour

end

-- Uses the Bernoulli Fourier helper MVFour (Codex, this proof bundle),
-- and Mathlib's ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub.
noncomputable section
open Finset Filter
open scoped Real Topology
namespace MV

def angle (N : ℕ) (j : ℤ) (p : ℕ) : ℝ := (j : ℝ) * Real.pi * Real.log p / Real.log N

def phase (N : ℕ) (j : ℤ) (p : ℕ) : ℂ := Complex.exp (Complex.I * (angle N j p : ℂ))

def phaseAF (N : ℕ) (j : ℤ) : ArithmeticFunction ℂ :=
  ⟨fun p => if p = 0 then 0 else phase N j p, by simp⟩

lemma phaseAF_eq (N : ℕ) (j : ℤ) {p : ℕ} (hp : p ≠ 0) : phaseAF N j p = phase N j p := by
  change (if p = 0 then 0 else phase N j p) = _
  simp [hp]

lemma phaseAF_mult (N : ℕ) (j : ℤ) : (phaseAF N j).IsMultiplicative := by
  constructor
  · rw [phaseAF_eq N j (by decide : (1:ℕ) ≠ 0)]
    simp [phase, angle]
  · intro m n _
    by_cases hm : m = 0
    · subst m; simp
    by_cases hn : n = 0
    · subst n; simp
    rw [phaseAF_eq N j (mul_ne_zero hm hn), phaseAF_eq N j hm, phaseAF_eq N j hn]
    unfold phase angle
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn), ← Complex.exp_add]
    push_cast
    congr 1
    ring

lemma phase_prod (N : ℕ) (j : ℤ) {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * phase N j d) =
      ∏ p ∈ n.primeFactors, (1 - phase N j p) := by
  have h := (phaseAF_mult N j).prodPrimeFactors_one_sub (phaseAF N j) hn
  symm
  calc
    _ = ∏ p ∈ n.primeFactors, (1 - phaseAF N j p) := by
      apply prod_congr rfl
      intro p hp
      rw [phaseAF_eq N j (Nat.prime_of_mem_primeFactors hp).ne_zero]
    _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * phaseAF N j d := h
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [phaseAF_eq N j (Nat.pos_of_mem_divisors hd).ne']

lemma F_expansion {N n : ℕ} (hN : 3 ≤ N) (hn : 2 ≤ n) (hnN : n < N) :
    HasSum (fun j : ℤ => MVFour.coef j * ∏ p ∈ n.primeFactors, (1 - phase N j p))
      (F N n : ℂ) := by
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hd (d : ℕ) (hd : d ∈ n.divisors) :
      HasSum (fun j : ℤ => (ArithmeticFunction.moebius d : ℂ) * (MVFour.coef j * phase N j d))
        ((ArithmeticFunction.moebius d : ℂ) * (K N d : ℂ)) := by
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdle := Nat.le_of_dvd (by omega : 0 < n) (Nat.dvd_of_mem_divisors hd)
    have hx : Real.log (d:ℝ) / Real.log (N:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hdpos)) hlog.le
      · rw [div_le_one hlog]
        exact Real.log_le_log (by exact_mod_cast hdpos) (by exact_mod_cast (hdle.trans hnN.le))
    have h := (MVFour.expansion _ hx).mul_left (ArithmeticFunction.moebius d : ℂ)
    convert h using 1
    · funext j
      congr 2
      unfold phase angle
      push_cast
      congr 1
      ring
    · rfl
  have h := hasSum_sum hd
  convert h using 1
  · funext j
    rw [← phase_prod N j (by omega : n ≠ 0), mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  · unfold F
    push_cast
    rfl

lemma small_local_sq (N : ℕ) (j : ℤ) (p : ℕ) : ‖1 - phase N j p‖^2 = 4 * B N j p := by
  rw [norm_sub_rev, phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  unfold B
  change (2 * Real.sin (angle N j p / 2))^2 = 4*((1-Real.cos (angle N j p))/2)
  rw [← show 2*(angle N j p / 2) = angle N j p by ring, Real.cos_two_mul_eq_one_sub]
  ring

lemma small_local_linear {N p : ℕ} (hN : 3 ≤ N) (hp : 1 ≤ p) (j : ℤ) :
    ‖1 - phase N j p‖ ≤ 4 * freq j * Real.log p / Real.log N := by
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  calc
    _ = ‖phase N j p - 1‖ := norm_sub_rev _ _
    _ ≤ ‖angle N j p‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |(j:ℝ)| * Real.pi * Real.log p / Real.log N := by
      unfold angle
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg Real.pi_pos.le,
        abs_of_nonneg hlogp, abs_of_nonneg hlogN.le]
    _ ≤ _ := by
      have h : |(j:ℝ)| * Real.pi ≤ 4 * freq j := by
        unfold freq
        nlinarith [mul_nonneg (abs_nonneg (j:ℝ)) (show 0 ≤ 4 - Real.pi from sub_nonneg.mpr Real.pi_lt_four.le)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hlogp) hlogN.le

lemma small_local_quad (N : ℕ) (j : ℤ) (p : ℕ) : ‖1 - phase N j p‖ ≤ 1 + B N j p := by
  have hB := (B_mem N j p).1
  have hsq := small_local_sq N j p
  have hnon := norm_nonneg (1 - phase N j p)
  nlinarith [sq_nonneg (1 - B N j p), mul_nonneg (show 0 ≤ 1+B N j p by linarith) hnon]

lemma small_local_bound {N p : ℕ} (hN : 3 ≤ N) (hp : 1 ≤ p) (j : ℤ) :
    ‖1 - phase N j p‖ ≤ V N (4*freq j) p * (1+B N j p) := by
  let x := 4*freq j*Real.log p/Real.log N
  have hl := small_local_linear hN hp j
  have hq := small_local_quad N j p
  have hB := (B_mem N j p).1
  change ‖1 - phase N j p‖ ≤ min 1 (Real.sqrt x) * (1+B N j p)
  have hx : 0 ≤ x := (norm_nonneg _).trans hl
  have hxs := Real.sq_sqrt hx
  have hs := Real.sqrt_nonneg x
  by_cases h : x ≤ 1
  · rw [min_eq_right ((Real.sqrt_le_one).2 h)]
    have hle : x ≤ Real.sqrt x := by nlinarith [mul_nonneg hs (show 0 ≤ 1-Real.sqrt x by linarith [(Real.sqrt_le_one).2 h])]
    exact hl.trans (hle.trans (by nlinarith [mul_nonneg hs hB]))
  · rw [min_eq_left ((Real.one_le_sqrt).2 (by linarith)), one_mul]
    exact hq

lemma small_local_gain {N p : ℕ} {η : ℝ} (hN : 3 ≤ N) (hp : 1 ≤ p)
    (hη : 0 ≤ η) (hsmall : (p:ℝ) < (N:ℝ)^η) (j : ℤ) :
    ‖1 - phase N j p‖ ≤ min 1 (Real.sqrt (4*freq j*η)) *
      (V N (4*freq j) p * (1+B N j p)) := by
  let x := 4*freq j*Real.log p/Real.log N
  let y := 4*freq j*η
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hxy : x ≤ y := by
    have h := Real.log_le_log hp' hsmall.le
    rw [Real.log_rpow hNpos] at h
    dsimp [x,y]
    rw [div_le_iff₀ hlog]
    calc
      _ ≤ (4*freq j)*(η*Real.log (N:ℝ)) := by exact mul_le_mul_of_nonneg_left h (by linarith [freq_ge_one j])
      _ = _ := by ring
  have hl := small_local_linear hN hp j
  have hb := small_local_bound hN hp j
  have hB := (B_mem N j p).1
  have hx : 0 ≤ x := (norm_nonneg _).trans hl
  have hs := Real.sqrt_nonneg x
  have hsy := Real.sqrt_nonneg y
  change ‖1 - phase N j p‖ ≤ min 1 (Real.sqrt y) * (min 1 (Real.sqrt x) * (1+B N j p))
  by_cases hy : 1 ≤ y
  · rw [min_eq_left (Real.one_le_sqrt.mpr hy), one_mul]
    exact hb
  · have hx1 : x ≤ 1 := by linarith
    rw [min_eq_right (Real.sqrt_le_one.mpr (by linarith)), min_eq_right (Real.sqrt_le_one.mpr hx1)]
    have hss := Real.sqrt_le_sqrt hxy
    have hsq := Real.sq_sqrt hx
    exact hl.trans (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hss), mul_nonneg (mul_nonneg hs hsy) hB])

lemma small_prod_gain {N n : ℕ} {η : ℝ} (hN : 3 ≤ N) (hn : 2 ≤ n)
    (hη : 0 ≤ η) (hs : (n.minFac:ℝ) < (N:ℝ)^η) (j : ℤ) :
    ‖∏ p ∈ n.primeFactors, (1 - phase N j p)‖ ≤
      min 1 (Real.sqrt (4*freq j*η)) * major N j (4*freq j) n := by
  let p := n.minFac
  have hpprime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpmem : p ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero (by omega : n ≠ 0)).2 ⟨hpprime, Nat.minFac_dvd n⟩
  rw [norm_prod, major, ← prod_erase_mul _ _ hpmem, ← prod_erase_mul _ _ hpmem]
  have hother : (∏ q ∈ n.primeFactors.erase p, ‖1 - phase N j q‖) ≤
      ∏ q ∈ n.primeFactors.erase p, V N (4*freq j) q * (1+B N j q) := by
    apply Finset.prod_le_prod₀ (fun q _ => norm_nonneg _)
    intro q hq
    exact small_local_bound hN (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).one_lt.le j
  have hgain := small_local_gain hN hpprime.one_lt.le hη hs j
  calc
    _ ≤ (∏ q ∈ n.primeFactors.erase p, V N (4*freq j) q * (1+B N j q)) *
      (min 1 (Real.sqrt (4*freq j*η)) * (V N (4*freq j) p * (1+B N j p))) :=
        mul_le_mul hother hgain (norm_nonneg _) (prod_nonneg fun q _ => mul_nonneg (V_mem _ _ _).1 (by linarith [(B_mem N j q).1]))
    _ = _ := by ring

end MV

end

-- Uses the verified Fourier helper and the prime-factor estimate from SmallCore.
-- The integer frequency sum uses Mathlib's Tannery dominated convergence theorem.
noncomputable section
open Finset Filter
open scoped Real Topology
namespace MV

def smallFreq (j : ℤ) : ℝ := freq j ^ (-(17/16):ℝ)

def smallGain (η : ℝ) (j : ℤ) : ℝ := min 1 (Real.sqrt (4*freq j*η))

def smallWeight (η : ℝ) (j : ℤ) : ℝ := smallGain η j * smallFreq j

lemma smallFreq_pos (j : ℤ) : 0 < smallFreq j :=
  Real.rpow_pos_of_pos (by linarith [freq_ge_one j]) _

lemma smallFreq_summable : Summable smallFreq := by
  have h : Summable (fun n : ℕ => (n:ℝ) ^ (-(17/16):ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  have h' : Summable (fun n : ℕ => ((n+1:ℕ):ℝ) ^ (-(17/16):ℝ)) := (summable_nat_add_iff 1).2 h
  apply Summable.of_nat_of_neg
  · convert h' using 1
    funext n
    unfold smallFreq freq
    simp [abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)), add_comm]
  · convert h' using 1
    funext n
    unfold smallFreq freq
    simp [abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)), add_comm]

lemma smallGain_nonneg (η : ℝ) (j : ℤ) : 0 ≤ smallGain η j :=
  le_min zero_le_one (Real.sqrt_nonneg _)

lemma smallWeight_nonneg (η : ℝ) (j : ℤ) : 0 ≤ smallWeight η j :=
  mul_nonneg (smallGain_nonneg η j) (smallFreq_pos j).le

lemma smallWeight_le (η : ℝ) (j : ℤ) : smallWeight η j ≤ smallFreq j := by
  unfold smallWeight smallGain
  exact mul_le_of_le_one_left (smallFreq_pos j).le (min_le_left _ _)

lemma smallWeight_summable (η : ℝ) : Summable (smallWeight η) :=
  smallFreq_summable.of_nonneg_of_le (smallWeight_nonneg η) (smallWeight_le η)

lemma smallWeight_tendsto : Tendsto (fun η : ℝ => ∑' j : ℤ, smallWeight η j) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun η : ℝ => ∑' j : ℤ, smallWeight η j) (𝓝 0) (𝓝 (∑' _ : ℤ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence smallFreq_summable
    · intro j
      have hc : Continuous (fun η : ℝ => smallWeight η j) := by
        unfold smallWeight smallGain
        fun_prop
      simpa [smallWeight, smallGain] using (hc.continuousAt (x := (0:ℝ))).tendsto
    · exact Eventually.of_forall (fun η j => by rw [Real.norm_eq_abs, abs_of_nonneg (smallWeight_nonneg η j)]; exact smallWeight_le η j)
  simpa using ht

lemma smallFreq_algebra (j : ℤ) :
    (256 / freq j^3) * (4*freq j) * freq j^(15/16:ℝ) = 1024 * smallFreq j := by
  have hp : 0 < freq j := by linarith [freq_ge_one j]
  have hm : freq j^(-3:ℝ) = (freq j^3)⁻¹ := by
    rw [Real.rpow_neg hp.le]
    norm_num [Real.rpow_natCast]
  calc
    _ = 1024 * (freq j^(-3:ℝ) * freq j^(1:ℝ) * freq j^(15/16:ℝ)) := by
      rw [hm, Real.rpow_one]
      ring
    _ = _ := by
      unfold smallFreq
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num

def smallTerm (N n : ℕ) (j : ℤ) : ℝ := ‖MVFour.coef j * ∏ p ∈ n.primeFactors, (1 - phase N j p)‖

lemma small_hit_info {N n : ℕ} {η : ℝ} (hn : n ∈ small N η) :
    n ∈ hits N ∧ 2 ≤ n ∧ n < N ∧ (n.minFac:ℝ) < (N:ℝ)^η := by
  have h := mem_filter.mp hn
  have hi := mem_Ico.mp (mem_filter.mp h.1).1
  exact ⟨h.1, hi.1, hi.2, h.2⟩

lemma smallTerm_summable {N n : ℕ} {η : ℝ} (hN : 3 ≤ N) (hn : n ∈ small N η) :
    Summable (smallTerm N n) :=
  (F_expansion hN (small_hit_info hn).2.1 (small_hit_info hn).2.2.1).summable.norm

lemma small_F_le {N n : ℕ} {η : ℝ} (hN : 3 ≤ N) (hn : n ∈ small N η) :
    |F N n| ≤ ∑' j, smallTerm N n j := by
  have h := F_expansion hN (small_hit_info hn).2.1 (small_hit_info hn).2.2.1
  calc
    _ = ‖(F N n : ℂ)‖ := by simp [Real.norm_eq_abs]
    _ = ‖∑' j, MVFour.coef j * ∏ p ∈ n.primeFactors, (1 - phase N j p)‖ := by rw [h.tsum_eq]
    _ ≤ _ := norm_tsum_le_tsum_norm h.summable.norm

lemma smallTerm_bound {N : ℕ} (hN : 3 ≤ N) {η C : ℝ} (hη : 0 ≤ η) (hC : 0 < C)
    (hs : ∀ (j : ℤ) (T : ℝ), 1 ≤ T → (∑ n ∈ hits N, major N j T n) ≤ C * scale N * T * freq j^(15/16:ℝ))
    (j : ℤ) : (∑ n ∈ small N η, smallTerm N n j) ≤ (1024*C*scale N)*smallWeight η j := by
  have hT : 1 ≤ 4*freq j := by linarith [freq_ge_one j]
  have hs' := hs j (4*freq j) hT
  have hscale := (scale_pos hN).le
  have hg := smallGain_nonneg η j
  have hc : ‖MVFour.coef j‖ ≤ 256 / freq j^3 := MVFour.coef_bound j
  have hcoeff : 0 ≤ 256 / freq j^3 := le_trans (norm_nonneg _) hc
  have hsmall : small N η ⊆ hits N := fun n hn => (small_hit_info hn).1
  calc
    _ = ‖MVFour.coef j‖ * (∑ n ∈ small N η, ‖∏ p ∈ n.primeFactors, (1 - phase N j p)‖) := by
      simp only [smallTerm, norm_mul, mul_sum]
    _ ≤ ‖MVFour.coef j‖ * (smallGain η j * ∑ n ∈ small N η, major N j (4*freq j) n) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      have hi := small_hit_info hn
      exact small_prod_gain hN hi.2.1 hη hi.2.2.2 j
    _ ≤ ‖MVFour.coef j‖ * (smallGain η j * ∑ n ∈ hits N, major N j (4*freq j) n) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hg
      exact sum_le_sum_of_subset_of_nonneg hsmall (fun n hn _ => major_nonneg N j (4*freq j) n)
    _ ≤ ‖MVFour.coef j‖ * (smallGain η j * (C * scale N * (4*freq j) * freq j^(15/16:ℝ))) := by
      gcongr
    _ ≤ (256 / freq j^3) * (smallGain η j * (C * scale N * (4*freq j) * freq j^(15/16:ℝ))) := by
      apply mul_le_mul_of_nonneg_right hc
      have hfreq : 0 < freq j := by linarith [freq_ge_one j]
      positivity
    _ = C * scale N * smallGain η j * ((256/freq j^3)*(4*freq j)*freq j^(15/16:ℝ)) := by ring
    _ = _ := by rw [smallFreq_algebra]; unfold smallWeight; ring

lemma small_bound_at {N : ℕ} (hN : 3 ≤ N) {η C : ℝ} (hη : 0 ≤ η) (hC : 0 < C)
    (hs : ∀ (j : ℤ) (T : ℝ), 1 ≤ T → (∑ n ∈ hits N, major N j T n) ≤ C * scale N * T * freq j^(15/16:ℝ)) :
    (∑ n ∈ small N η, |F N n|) ≤ (1024*C*scale N) * ∑' j, smallWeight η j := by
  have hsum : ∀ n ∈ small N η, Summable (smallTerm N n) := fun n hn => smallTerm_summable hN hn
  calc
    _ ≤ ∑ n ∈ small N η, ∑' j, smallTerm N n j := sum_le_sum (fun _ hn => small_F_le hN hn)
    _ = ∑' j, ∑ n ∈ small N η, smallTerm N n j := (Summable.tsum_finsetSum hsum).symm
    _ ≤ ∑' j, (1024*C*scale N)*smallWeight η j := by
      exact (hasSum_sum (fun n hn => (hsum n hn).hasSum)).summable.tsum_le_tsum (smallTerm_bound hN hη hC hs) ((smallWeight_summable η).mul_left _)
    _ = _ := tsum_mul_left

theorem smallEstimate (hs : Sieve) : SmallEstimate := by
  obtain ⟨C,hC,hS⟩ := hs
  intro ε hε
  have hδ : 0 < ε/(1024*C) := by positivity
  have hev : ∀ᶠ η : ℝ in 𝓝 0, ∑' j, smallWeight η j < ε/(1024*C) :=
    smallWeight_tendsto.eventually_lt_const hδ
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp hev
  let η : ℝ := min (r/2) 0.01
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 0.01 := min_le_right _ _
  have hηr : dist η 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hW := hR hηr
  have hW' : (1024*C)*(∑' j, smallWeight η j) ≤ ε := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 1024*C)).mp hW
    linarith
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [hS, eventually_ge_atTop (3:ℕ)] with N hSN hN
  have hsc := (scale_pos hN).le
  calc
    _ ≤ (1024*C*scale N) * ∑' j, smallWeight η j := small_bound_at hN hη.le hC hSN
    _ = ((1024*C)*∑' j, smallWeight η j)*scale N := by ring
    _ ≤ ε*scale N := mul_le_mul_of_nonneg_right hW' hsc

end MV

end

noncomputable section
open Finset Filter
namespace MV

theorem countFromSieve (hs : Sieve) : CountEstimate := by
  obtain ⟨C,hC,h⟩ := hs
  intro η hη
  let T := max 1 (1 / η)
  have hT : 1 ≤ T := le_max_left _ _
  have hT0 := zero_lt_one.trans_le hT
  refine ⟨C * T, mul_pos hC hT0, ?_⟩
  filter_upwards [h, eventually_ge_atTop 3] with N hN h3
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hl := Real.log_pos hn
  have hmajor (n : ℕ) (hmem : n ∈ rough N η) : major N 0 T n = 1 := by
    refine prod_eq_one ?_
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have hmn : n.minFac ≤ p := Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
    have hpN : (N:ℝ)^η ≤ p := (mem_filter.mp hmem).2.trans (by exact_mod_cast hmn)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _) hpN
    rw [Real.log_rpow (zero_lt_one.trans hn)] at hlog
    have hV : V N T p = 1 := by
      apply min_eq_left
      apply Real.one_le_sqrt.mpr
      rw [le_div_iff₀ hl, one_mul]
      calc
        _ = (1 / η) * (η * Real.log N) := by field_simp
        _ ≤ T * Real.log p := mul_le_mul (le_max_right _ _) hlog (by positivity) hT0.le
    simp [hV,B]
  calc
    _ = ∑ n ∈ rough N η, major N 0 T n := by
      rw [sum_congr rfl hmajor]
      simp
    _ ≤ ∑ n ∈ hits N, major N 0 T n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ => major_nonneg ..)
    _ ≤ _ := (hN 0 T hT).trans_eq (by simp [freq]; ring)

lemma tailDivisorCard {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  let L := n.primeFactorsList.sublists.map List.prod
  have hsub : n.divisors ⊆ L.toFinset := by
    intro d hd
    have hdiv := (Nat.mem_divisors.mp hd).1
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨d.primeFactorsList, List.mem_sublists.mpr (Nat.primeFactorsList_sublist_of_dvd hdiv hn),
        Nat.prod_primeFactorsList (Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hn)).ne'⟩)
  exact (card_le_card hsub).trans (L.toFinset_card_le.trans_eq (by simp [L]))

lemma tailMinPower {n : ℕ} (hn : n ≠ 0) :
    n.minFac ^ n.primeFactorsList.length ≤ n := by
  have h (l : List ℕ) (hl : ∀ p ∈ l, n.minFac ≤ p) :
      n.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (List.mem_cons_of_mem _ hp))
  exact (h n.primeFactorsList (fun p hp => Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactorsList hp).two_le (Nat.dvd_of_mem_primeFactorsList hp))).trans_eq
      (Nat.prod_primeFactorsList hn)

def tailCost (η : ℝ) : ℝ := (2:ℝ)^⌈1/η⌉₊

lemma roughDivisorBound {N n : ℕ} {η : ℝ} (hη : 0 < η) (hn : n ∈ rough N η) :
    (n.divisors.card : ℝ) ≤ tailCost η := by
  obtain ⟨hh,hmin⟩ := mem_filter.mp hn
  obtain ⟨hn2,hnN⟩ := mem_Ico.mp (mem_filter.mp hh).1
  have hn0 : n ≠ 0 := by omega
  have hN : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hpow : (N:ℝ)^(η * (n.primeFactorsList.length:ℝ)) ≤ (N:ℝ)^ (1:ℝ) := by
    rw [Real.rpow_mul (Nat.cast_nonneg N), Real.rpow_natCast, Real.rpow_one]
    exact (pow_le_pow_left₀ (by positivity) hmin _).trans
      (by exact_mod_cast (tailMinPower hn0).trans hnN.le)
  have hlen : n.primeFactorsList.length ≤ ⌈1/η⌉₊ := by
    have hreal := (Real.rpow_le_rpow_left_iff hN).mp hpow
    have hr : (n.primeFactorsList.length:ℝ) ≤ 1/η :=
      (le_div_iff₀ hη).mpr (by rwa [mul_comm])
    exact_mod_cast hr.trans (Nat.le_ceil (1/η))
  unfold tailCost
  exact_mod_cast (tailDivisorCard hn0).trans (Nat.pow_le_pow_right (by decide) hlen)

end MV

end

noncomputable section
open Finset Filter Real
namespace MV

lemma tailCost_pos (η : ℝ) : 0 < tailCost η := by
  unfold tailCost
  positivity

lemma tailHits {N n : ℕ} (hn : n ∈ hits N) : 2 ≤ n ∧ n < N ∧ (N-n).Prime := by
  simpa only [hits, mem_filter, mem_Ico, and_assoc] using hn

lemma tailKept {N n : ℕ} {η : ℝ} (hn : n ∈ kept N η) :
    n ∈ rough N η ∧ good N n η := by
  classical
  obtain ⟨hm,hg⟩ := mem_filter.mp hn
  exact ⟨mem_filter.mpr ⟨hm,hg.2.2.2.2⟩,hg⟩

lemma tailMobius (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

lemma tailRatio {N d : ℕ} :
    0 ≤ max (1 - 2 * (log d / log N)) 0 ∧ max (1 - 2 * (log d / log N)) 0 ≤ 1 := by
  have hld := log_natCast_nonneg d
  have hlN := log_natCast_nonneg N
  exact ⟨le_max_right ..,max_le (sub_le_self _ (by positivity)) zero_le_one⟩

lemma tailRoughBound {N n : ℕ} {η : ℝ} (hη : 0 < η) (hn : n ∈ rough N η) :
    |F N n| ≤ tailCost η := by

  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ n.divisors, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [abs_mul, abs_of_nonneg (show 0 ≤ K N d by unfold K; positivity)]
      have hK : K N d ≤ 1 := pow_le_one₀ (tailRatio (d := d) (N := N)).1
        tailRatio.2
      exact (mul_le_of_le_one_left (by unfold K; positivity) (tailMobius d)).trans hK
    _ ≤ _ := by simpa using roughDivisorBound hη hn

private lemma tailRatioDiff {N n d : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (hd : d ≤ n)
    {δ : ℝ} (hgap : log N - log n ≤ δ * log N) :
    |log d / log n - log d / log N| ≤ δ := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hln := log_pos hn'
  have hle := log_le_log (zero_lt_one.trans hn') (show (n : ℝ) ≤ N by exact_mod_cast hnN)
  have hlN := hln.trans_le hle
  have hd' : log d ≤ log n := by
    by_cases h0 : d = 0
    · simpa [h0] using hln.le
    exact log_le_log (by positivity) (by exact_mod_cast hd)
  have hdn := log_natCast_nonneg d
  rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left hdn hln hle))]
  calc
    _ = log d / log n * ((log N - log n) / log N) := by field_simp
    _ ≤ (log N - log n) / log N := mul_le_of_le_one_left
      (div_nonneg (sub_nonneg.mpr hle) hlN.le) ((div_le_one hln).mpr hd')
    _ ≤ δ := (div_le_iff₀ hlN).mpr hgap

private lemma tailKDiff {N n d : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (hd : d ≤ n)
    {δ : ℝ} (hgap : log N - log n ≤ δ * log N) :
    |K N d - K n d| ≤ 4 * δ := by
  let a := max (1 - 2 * (log d / log N)) 0
  let b := max (1 - 2 * (log d / log n)) 0
  have ha : 0 ≤ a ∧ a ≤ 1 := tailRatio
  have hb : 0 ≤ b ∧ b ≤ 1 := tailRatio
  have hab : |a - b| ≤ 2 * δ := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (tailRatioDiff hn hnN hd hgap) (by norm_num)
  change |a^2 - b^2| ≤ _
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha.1 hb.1)]
  nlinarith [abs_nonneg (a-b), mul_le_mul_of_nonneg_right
    (add_le_add ha.2 hb.2) (abs_nonneg (a-b))]

lemma tailKeptBound {N n : ℕ} {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hcut : (log N)^3 ≤ (N : ℝ)^δ) (hn : n ∈ kept N η) :
    |F N n - F n n| ≤ tailCost η * (4 * δ) := by
  obtain ⟨hr,hg⟩ := tailKept hn
  obtain ⟨hn2,hnN,_⟩ := tailHits (mem_filter.mp hr).1
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hgap : log N - log n ≤ δ * log N := by
    have h := log_le_log hN0 (hg.2.2.1.trans (mul_le_mul_of_nonneg_left hcut hn0.le))
    rw [log_mul hn0.ne' (by positivity), log_rpow hN0] at h
    linarith
  unfold F
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ n.divisors, 4 * δ := by
      apply sum_le_sum
      intro d hd
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (tailMobius d)).trans
        (tailKDiff hn2 hnN.le (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1) hgap)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (roughDivisorBound hη hr) (by positivity)

end MV

end

noncomputable section
open Finset Filter Real
namespace MV

private def tailBox (R : ℝ) : Finset ℕ := Icc 1 ⌊R⌋₊

private lemma tailBox_card {R : ℝ} (h : 0 ≤ R) : ((tailBox R).card : ℝ) ≤ R := by
  simpa [tailBox,Nat.card_Icc] using Nat.floor_le h

private lemma tailBox_mem {k : ℕ} {R : ℝ} (hk : 0 < k) (hle : (k:ℝ) ≤ R) :
    k ∈ tailBox R :=
  mem_Icc.mpr ⟨hk, Nat.le_floor hle⟩

private lemma tailBox_quot {n d : ℕ} {X : ℝ} (hn : 0 < n) (hd : d ∣ n)
    (hX : 0 < X) (hle : X ≤ d) : n / d ∈ tailBox (n / X) := by
  have he := Nat.div_mul_cancel hd
  have hpos : 0 < n / d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
    omega
  refine tailBox_mem hpos ((le_div_iff₀ hX).mpr ?_)
  calc
    _ ≤ ((n / d : ℕ):ℝ) * d := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = n := by exact_mod_cast he

private def tailSquares (N : ℕ) (X : ℝ) : Finset ℕ :=
  (Ico ⌈X⌉₊ (N+1)).biUnion fun p =>
    (tailBox (N / (p:ℝ)^2)).image fun k => k * (p*p)

private lemma tailSquares_mem {N n : ℕ} {X : ℝ} (hn : 2 ≤ n) (hnN : n < N)
    (hmin : X ≤ n.minFac) (hsq : ¬ Squarefree n) : n ∈ tailSquares N X := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p,hp,hdiv⟩ := hsq
  have hd : p ∣ n := dvd_trans (dvd_mul_right p p) hdiv
  have hpN := (Nat.le_of_dvd (by omega) hd).trans hnN.le
  have hXp : X ≤ p := hmin.trans (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hd)
  refine mem_biUnion.mpr ⟨p,mem_Ico.mpr ⟨Nat.ceil_le.mpr hXp,by omega⟩,
    mem_image.mpr ⟨n / (p*p),?_,Nat.div_mul_cancel hdiv⟩⟩
  have hp0 := hp.pos
  have h := tailBox_quot (d := p*p) (show 0 < n by omega) hdiv
    (show (0:ℝ) < (p:ℝ)^2 by positivity) (by push_cast; exact (sq _).le)
  exact Icc_subset_Icc_right (Nat.floor_mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hnN.le) (sq_nonneg (p:ℝ)))) h

private lemma tailSquares_card {N : ℕ} {X : ℝ} (hX : 0 < X) (hle : X ≤ N) :
    ((tailSquares N X).card : ℝ) ≤ 2 * (N / X) := by
  let f := fun i : ℕ => -(2 * (N:ℝ) / i)
  have hlow : ⌈X⌉₊ ≤ N := Nat.ceil_le.mpr hle
  have hceil := hX.trans_le (Nat.le_ceil X)
  unfold tailSquares
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ p ∈ Ico ⌈X⌉₊ (N+1), (f (p+1) - f p) := by
      refine sum_le_sum fun p hp => ?_
      have hpos : 0 < (p:ℝ) := hceil.trans_le (by exact_mod_cast (mem_Ico.mp hp).1)
      have h1 : (1:ℝ) ≤ p := by
        have h0 : 0 < p := by exact_mod_cast hpos
        exact_mod_cast h0
      refine (Nat.cast_le.mpr card_image_le).trans
        ((tailBox_card (by positivity)).trans ?_)
      dsimp [f]
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ _ := by
      rw [sum_Ico_sub f (by omega)]
      have ht : f (N+1) ≤ 0 := neg_nonpos.mpr (by positivity)
      calc
        _ ≤ 2 * (N:ℝ) / ⌈X⌉₊ := by dsimp [f] at *; linarith
        _ ≤ 2 * (N:ℝ) / X := div_le_div_of_nonneg_left (by positivity) hX (Nat.le_ceil X)
        _ = _ := by ring

private lemma tailCardUnion {s t : Finset ℕ} {x y : ℝ}
    (hs : (s.card:ℝ) ≤ x) (ht : (t.card:ℝ) ≤ y) :
    ((s ∪ t).card:ℝ) ≤ x + y := by
  refine (Nat.cast_le.mpr (card_union_le s t)).trans ?_
  rw [Nat.cast_add]
  exact add_le_add hs ht

private lemma tailBox_image (f : ℕ → ℕ) {R : ℝ} (h : 0 ≤ R) :
    (((tailBox R).image f).card : ℝ) ≤ R :=
  (Nat.cast_le.mpr card_image_le).trans (tailBox_card h)

/-- The two endpoint ranges and the common prime divisor each cost at most N/X.
Square divisors cost at most 2N/X by telescoping over all possible large bases. -/
lemma tailBadCard {N : ℕ} {η : ℝ}
    (hX : 0 < (log N)^3) (hle : (log N)^3 ≤ (N:ℝ)) (hmin : (log N)^3 ≤ (N:ℝ)^η) :
    ((rough N η \ kept N η).card : ℝ) ≤ 5 * (N / (log N)^3) := by
  classical
  let X := (log N)^3
  let R := (N:ℝ) / X
  have hR : 0 ≤ R := div_nonneg (Nat.cast_nonneg _) hX.le
  have hc := tailCardUnion (tailCardUnion (tailBox_card hR)
    (tailBox_image (fun k => N-k) hR)) (tailCardUnion
    (tailBox_image (fun k => N-N/k) hR) (tailSquares_card hX hle))
  change _ ≤ 5 * R
  refine le_trans ?_ (hc.trans (by change R + R + (R + 2*R) ≤ _; linarith))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hr,hnot⟩ := mem_sdiff.mp hn
  obtain ⟨hh,hfac⟩ := mem_filter.mp hr
  obtain ⟨hn2,hnN,hp⟩ := tailHits hh
  have hm := hmin.trans hfac
  rw [mem_union,mem_union,mem_union]
  by_cases hleft : (N:ℝ) ≤ (n:ℝ)*X
  case neg =>
    exact Or.inl (Or.inl (tailBox_mem (by omega) ((le_div_iff₀ hX).mpr (le_of_not_ge hleft))))
  by_cases hright : (N:ℝ) ≤ ((N-n:ℕ):ℝ)*X
  case neg =>
    exact Or.inl (Or.inr (mem_image.mpr ⟨N-n,
      tailBox_mem (by omega) ((le_div_iff₀ hX).mpr (le_of_not_ge hright)),by omega⟩))
  by_cases hsq : Squarefree n
  case neg => exact Or.inr (Or.inr (tailSquares_mem hn2 hnN hm hsq))
  have hd : N-n ∣ n := by
    by_contra h
    have hcop := (Nat.coprime_sub_self_right hnN.le).mp (hp.coprime_iff_not_dvd.mpr h).symm
    exact hnot (mem_filter.mpr ⟨hh,hsq,hcop,hleft,hright,hfac⟩)
  have hdiv : N-n ∣ N := by
    simpa only [Nat.sub_add_cancel hnN.le] using dvd_add (dvd_refl (N-n)) hd
  have hpX : X ≤ ((N-n:ℕ):ℝ) := hm.trans (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hd)
  refine Or.inr (Or.inl (mem_image.mpr ⟨N/(N-n),
    tailBox_quot (by omega) hdiv hX hpX,?_⟩))
  rw [Nat.div_div_self hdiv (by omega)]
  omega

end MV

end

/- The positivity argument is adapted from the reciprocal-totient model
   proof KM.c₂_pos by the Goldbach Proofs contributors (Apache-2.0). -/
noncomputable section
open Finset Filter
namespace MV
def tailConstant : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1

theorem tailConstant_pos : 0 < tailConstant := by
  let f (p : ℕ) := if p.Prime ∧ 2 < p then -(1/((p:ℝ)-1)^2) else 0
  have he : tailConstant = ∏' p, (1+f p) := by
    unfold tailConstant
    apply tprod_congr
    intro p
    by_cases h : p.Prime ∧ 2 < p <;> simp [f,h,sub_eq_add_neg]
  have hp (p : ℕ) : 0 < 1+f p := by
    unfold f; split
    · rename_i h
      have h' : (2:ℝ) < p := by exact_mod_cast h.2
      have hs : 1 < ((p:ℝ)-1)^2 := by nlinarith
      linarith [(div_lt_one (by linarith : 0 < ((p:ℝ)-1)^2)).mpr hs]
    · norm_num
  have hs : Summable (fun p => ‖f p‖) := by
    apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left 4)
    intro p
    unfold f; split
    · rename_i h
      have h' : (2:ℝ) < p := by exact_mod_cast h.2
      rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_div_assoc,
        div_le_div_iff₀ (by apply sq_pos_of_ne_zero;linarith) (by positivity)]
      nlinarith
    · rw [norm_zero]; positivity
  rw [he]
  exact lt_of_le_of_ne (tprod_nonneg fun p => (hp p).le)
    (tprod_one_add_ne_zero_of_summable (fun p => (hp p).ne') hs).symm


lemma tailSwap (N : ℕ) (U : Finset ℕ) (hU : U ⊆ hits N) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ Ico 1 N, ∑ n ∈ U.filter (fun n => d ∣ n), f n d) =
      ∑ n ∈ U, ∑ d ∈ n.divisors, f n d := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hn2,hnN⟩ := mem_Ico.mp (mem_filter.mp (hU hn)).1
  have hh : (Ico 1 N).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    rw [mem_filter, mem_Ico, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2, by omega⟩
    · intro h
      have h1 := Nat.pos_of_dvd_of_pos h.1 (show 0 < n by omega)
      have h2 := Nat.le_of_dvd (show 0 < n by omega) h.1
      exact ⟨⟨h1, h2.trans_lt hnN⟩,h.1⟩
  rw [← sum_filter, hh]

lemma tailAP (N : ℕ) :
    (∑ d ∈ Ico 1 N, (ArithmeticFunction.moebius d : ℝ) * K N d *
      (((hits N).filter (fun n => d ∣ n)).card : ℝ)) = ∑ n ∈ hits N, F N n := by
  unfold F
  rw [← tailSwap N (hits N) (Subset.refl _) (fun _ d => (ArithmeticFunction.moebius d : ℝ) * K N d)]
  apply sum_congr rfl
  intro d _
  rw [sum_const, nsmul_eq_mul, mul_comm]

lemma tailKZero {n d : ℕ} (hn : 2 ≤ n) (hd : n ≤ d^2) : K n d = 0 := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_le_log (zero_lt_one.trans hn1)
    (show (n : ℝ) ≤ (d : ℝ)^2 by exact_mod_cast hd)
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have h : 1 ≤ 2 * (Real.log d / Real.log n) := by
    rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos hn1), one_mul]
    exact hl
  unfold K
  rw [max_eq_right (sub_nonpos.mpr h)]
  norm_num

lemma tailD (N : ℕ) (η : ℝ) :
    (∑ d ∈ Ico 1 N, (ArithmeticFunction.moebius d : ℝ) *
      ∑ n ∈ (kept N η).filter (fun n => d ∣ n ∧ d^2 < n),
        (max (1 - 2 * Real.log (d:ℝ) / Real.log (n:ℝ)) 0)^2) =
      ∑ n ∈ kept N η, F n n := by
  classical
  unfold F
  rw [← tailSwap N (kept N η) (filter_subset ..)
    (fun n d => (ArithmeticFunction.moebius d : ℝ) * K n d)]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  have hs : (kept N η).filter (fun n => d ∣ n ∧ d^2 < n) ⊆
      (kept N η).filter (fun n => d ∣ n) := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
  rw [← sum_subset hs (f := fun n => (ArithmeticFunction.moebius d : ℝ) * K n d) (by
    intro n hn hno
    obtain ⟨hn',hd⟩ := mem_filter.mp hn
    have hn2 := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hn').1).1).1
    have hd' : n ≤ d^2 := le_of_not_gt fun h => hno (mem_filter.mpr ⟨hn',hd,h⟩)
    rw [tailKZero hn2 hd', mul_zero])]
  simp only [K, mul_div_assoc]

end MV

end

noncomputable section
open Finset Filter Real
namespace MV

private lemma tailSplit {N : ℕ} {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hcut : (log N)^3 ≤ (N:ℝ)^δ) :
    (∑ n ∈ hits N, F N n) - (∑ n ∈ kept N η, F n n) ≤
      (∑ n ∈ small N η, |F N n|) +
      ((rough N η \ kept N η).card:ℝ) * tailCost η +
      ((rough N η).card:ℝ) * (tailCost η * (4 * δ)) := by
  have hparts : (∑ n ∈ small N η, F N n) + (∑ n ∈ rough N η, F N n) =
      ∑ n ∈ hits N, F N n := by
    simpa only [small,rough,not_lt] using sum_filter_add_sum_filter_not
      (hits N) (fun n => (n.minFac:ℝ) < (N:ℝ)^η) (F N)
  have hsub : kept N η ⊆ rough N η := fun _ hn => (tailKept hn).1
  have hb : (∑ n ∈ rough N η \ kept N η, F N n) ≤
      ((rough N η \ kept N η).card:ℝ) * tailCost η := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun n hn =>
      (le_abs_self _).trans (tailRoughBound hη (mem_sdiff.mp hn).1)
  have hk : (∑ n ∈ kept N η, (F N n - F n n)) ≤
      ((rough N η).card:ℝ) * (tailCost η * (4 * δ)) := by
    have hcost := tailCost_pos η
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card hsub)) (by positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun n hn =>
      (le_abs_self _).trans (tailKeptBound hη hδ hcut hn)
  rw [sum_sub_distrib] at hk
  rw [← hparts, ← sum_sdiff hsub, ← add_assoc, add_sub_assoc]
  exact add_le_add (add_le_add (sum_le_sum fun _ _ => le_abs_self _) hb) hk

private lemma tailLogCut {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (log N)^3 ≤ (N:ℝ)^δ := by
  have h := (isLittleO_log_rpow_rpow_atTop (3:ℝ) hδ).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  have hl := log_natCast_nonneg N
  simpa only [Real.norm_eq_abs, one_mul, Real.rpow_ofNat, abs_of_nonneg (pow_nonneg hl 3),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) δ)] using hN

private lemma tailBadEstimate {N : ℕ} {η ε : ℝ} (hε : 0 < ε) (hl : 0 < log N)
    (hlarge : 10 * tailCost η / ε ≤ log N)
    (hle : (log N)^3 ≤ (N:ℝ)) (hmin : (log N)^3 ≤ (N:ℝ)^η) :
    ((rough N η \ kept N η).card : ℝ) * tailCost η ≤ ε / 2 * scale N := by
  have hcost := tailCost_pos η
  refine (mul_le_mul_of_nonneg_right (tailBadCard (by positivity) hle hmin) hcost.le).trans ?_
  calc
    _ ≤ ε / 2 * ((N:ℝ) / (log N)^2) := by
      have hm := (div_le_iff₀ hε).mp hlarge
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) (S_ge_one N))
        (sq_nonneg _)) (by positivity)

theorem tailEstimate (hcount : CountEstimate) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hsmall : ∀ᶠ N : ℕ in atTop, (∑ n ∈ small N η, |F N n|) ≤ ε * scale N) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ hits N, F N n) - (∑ n ∈ kept N η, F n n) ≤
      2 * ε * scale N := by
  obtain ⟨C,hC,hc⟩ := hcount η hη
  have hcost := tailCost_pos η
  let δ := ε / (8 * tailCost η * C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsmall,hc,tailLogCut hη,tailLogCut hδ,tailLogCut zero_lt_one,
    hlog.eventually (eventually_ge_atTop (10 * tailCost η / ε))]
    with N hs hr hmin hcut hle hlarge
  rw [Real.rpow_one] at hle
  have hl : 0 < log N := lt_of_lt_of_le (by positivity) hlarge
  have hb := tailBadEstimate hε hl hlarge hle hmin
  refine (tailSplit hη hδ hcut).trans ?_
  refine (add_le_add (add_le_add hs hb)
    (mul_le_mul_of_nonneg_right hr (show 0 ≤ tailCost η * (4 * δ) by positivity))).trans ?_
  exact le_of_eq (by unfold δ; field_simp; ring)

end MV

end

namespace MV

theorem finish (hs : Sieve) (hsmall : SmallEstimate) : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let K := fun j t : ℝ => (max (1-j*t) 0)^2
    let AP := fun (j : ℝ) (N : ℕ) =>
      ∑ d ∈ Finset.Ico 1 N, μ d * K j (u N d) * (((I N).filter (fun n => d ∣ n)).card:ℝ)
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let E := fun (η : ℝ) (N : ℕ) => (I N).filter (fun n => good N n η)
    let W := fun n d : ℕ => (max (1 - 2 * Real.log (d:ℝ) / Real.log (n:ℝ)) 0)^2
    let D := fun (η : ℝ) (N : ℕ) =>
      ∑ d ∈ Finset.Ico 1 N, μ d *
        ∑ n ∈ (E η N).filter (fun n => d ∣ n ∧ d^2 < n), W n d
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 0.01 ∧
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → AP 2 N - D η N ≤ ε * Y N) := by
  classical
  refine fun ε hε => ?_
  obtain ⟨η,hη,hmax,he⟩ := hsmall (ε * tailConstant) (mul_pos hε tailConstant_pos)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1
    (tailEstimate (countFromSieve hs) (mul_pos hε tailConstant_pos) hη he)
  refine ⟨η,hη,hmax,M,?_⟩
  intro N hN _
  have h := hM N hN
  rw [← tailAP, ← tailD] at h
  have hscale : 2 * (ε * tailConstant) * scale N =
      ε * (2 * tailConstant * S N * N / (Real.log N)^2) := by
    unfold scale
    ring
  rw [hscale] at h
  convert h using 1
  · unfold K hits kept good
    congr! 12
  · unfold tailConstant S
    congr! 12

end MV

theorem Conjectures.Goldbach.RoughCommonMovingFloorLoss : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let K := fun j t : ℝ => (max (1-j*t) 0)^2
    let AP := fun (j : ℝ) (N : ℕ) =>
      ∑ d ∈ Finset.Ico 1 N, μ d * K j (u N d) * (((I N).filter (fun n => d ∣ n)).card:ℝ)
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let E := fun (η : ℝ) (N : ℕ) => (I N).filter (fun n => good N n η)
    let W := fun n d : ℕ => (max (1 - 2 * Real.log (d:ℝ) / Real.log (n:ℝ)) 0)^2
    let D := fun (η : ℝ) (N : ℕ) =>
      ∑ d ∈ Finset.Ico 1 N, μ d *
        ∑ n ∈ (E η N).filter (fun n => d ∣ n ∧ d^2 < n), W n d
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ 0.01 ∧
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → AP 2 N - D η N ≤ ε * Y N) := by
  have hs := MV.sieve (MV.finishFixed MV.product_bound)
  exact MV.finish hs (MV.smallEstimate hs)
