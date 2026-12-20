import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Simultaneous translations with a common vector of residues.

All bounds concern finite sums over the rationals. For each prime and
each candidate the forbidden set can be different. The candidates and
their weights are fixed before the common vector is chosen.

The argument uses an expansion of the exact two-point probability
with nonnegative terms. Stop a product of primes on first exceeding T,
so that a single period costs at most T*Z in the interval average.
-/

namespace GN06.Translate
open Finset
open scoped Classical
noncomputable section

variable {P D : Finset ℕ} {p v u N T Z : ℕ} {H : ℚ}

section
/-- One independent residue for each of the chosen primes. -/
abbrev Choice (P : Finset ℕ) := ∀ p : ℕ, p ∈ P → ℕ

def space (P : Finset ℕ) : Finset (Choice P) := P.pi (β := fun _ => ℕ) range

def modulus (D : Finset ℕ) : ℕ := ∏ p ∈ D, p

theorem choices_card (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    (P.pi (β := fun _ => ℕ) F).card = ∏ p ∈ P, (F p).card :=
  Multiset.card_pi (β := fun _ => ℕ) P.val (fun p => (F p).val)

theorem space_card (P : Finset ℕ) : (space P).card = modulus P := by
  rw [space, choices_card, modulus]
  simp

theorem modulus_pos (hp : ∀ p ∈ P, p.Prime) : 0 < modulus P :=
  prod_pos (fun p h => (hp p h).pos)

theorem crt (hp : ∀ p ∈ D, p.Prime) (h : ∀ p ∈ D, u ≡ v [MOD p]) :
    u ≡ v [MOD modulus D] := by
  induction D using Finset.induction_on with
  | empty => simp [modulus, Nat.ModEq, Nat.mod_one]
  | @insert p D hi ih =>
    have hq (q : ℕ) (hq : q ∈ D) := hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (modulus D) := by
      apply Nat.Coprime.prod_right
      intro q hq'
      exact (Nat.coprime_primes (hp p (mem_insert_self p D)) (hq q hq')).mpr
        (by rintro rfl; exact hi hq')
    rw [show modulus (insert p D) = p * modulus D from prod_insert hi,
      ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h _ (mem_insert_self _ _), ih hq (fun q hq => h q (mem_insert_of_mem hq))⟩

def coords (P : Finset ℕ) (v : ℕ) : Choice P := fun p _ => v % p

theorem coords_mem (hp : ∀ p ∈ D, p.Prime) (v : ℕ) : coords D v ∈ space D :=
  mem_pi.mpr fun p h => mem_range.mpr (Nat.mod_lt _ (hp p h).pos)

/-- A fiber of the residue vector contains at most one index per quotient. -/
theorem fiber_bound (hp : ∀ p ∈ D, p.Prime) (N : ℕ) (θ : Choice D) :
    (((range N).filter fun v => coords D v = θ).card : ℚ)
      ≤ ((N:ℚ) + modulus D) / modulus D := by
  let d := modulus D
  have hd : 0 < d := modulus_pos hp
  have hh : ((range N).filter fun v => coords D v = θ).card ≤ N / d + 1 := by
    rw [← card_range (N/d+1)]
    apply card_le_card_of_injOn (fun v => v/d)
    · intro v hv
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hv).1).le))
    · intro v hv u hu he
      have h1 := (mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm
      have h2 : v % d = u % d := crt hp (fun p h => congrFun (congrFun h1 p) h)
      change v / d = u / d at he
      exact (Nat.mod_add_div v d).symm.trans (by rw [h2, he, Nat.mod_add_div])
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
  have h3 := Nat.mul_le_mul_right d hh
  rw [Nat.add_mul, Nat.one_mul] at h3
  exact_mod_cast h3.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

/-- For a nonnegative model on D the interval average costs at most
one extra period. CRT is only used for the injectivity bound. -/
theorem interval_product (hp : ∀ p ∈ D, p.Prime) (N : ℕ) (F : ℕ → ℕ → ℚ)
    (hn : ∀ p ∈ D, ∀ v, 0 ≤ F p v) :
    (∑ v ∈ range N, ∏ p ∈ D, F p (v % p)) ≤
      ((N:ℚ) + modulus D) * ∏ p ∈ D, (∑ t ∈ range p, F p t) / (p:ℚ) := by
  let f (θ : Choice D) := ∏ p ∈ D.attach, F p.val (θ p.val p.property)
  have hf (θ : Choice D) : 0 ≤ f θ := prod_nonneg fun p _ => hn _ p.property _
  have hv (v : ℕ) : (∏ p ∈ D, F p (v % p)) = f (coords D v) :=
    (prod_attach D (fun p => F p (v % p))).symm
  have hp' : (∏ p ∈ D, ∑ t ∈ range p, F p t) = ∑ θ ∈ space D, f θ :=
    prod_sum D (κ := fun _ => ℕ) range F
  have hm : (∏ p ∈ D, (p:ℚ)) = (modulus D:ℚ) := by rw [modulus, Nat.cast_prod]
  simp_rw [hv]
  rw [← sum_fiberwise_of_maps_to (s := range N) (fun v _ => coords_mem hp v),
    prod_div_distrib, hp', hm, ← mul_div_assoc, mul_div_right_comm, mul_sum]
  apply sum_le_sum
  intro θ _
  calc
    _ = ∑ _ ∈ (range N).filter (fun v => coords D v = θ), f θ :=
      sum_congr rfl fun v h => by rw [(mem_filter.mp h).2]
    _ = (((range N).filter fun v => coords D v = θ).card : ℚ) * f θ := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (fiber_bound hp N θ) (hf θ)
end

section
def low (P : Finset ℕ) (T : ℕ) := P.powerset.filter (fun D => modulus D ≤ T)
def high (P : Finset ℕ) (T : ℕ) := P.powerset.filter (fun D => ¬modulus D ≤ T)
def middle (P : Finset ℕ) (T Z : ℕ) :=
  P.powerset.filter fun D => T < modulus D ∧ modulus D ≤ T * Z

def expansion (J : Finset (Finset ℕ)) (f : ℕ → ℚ) : ℚ :=
  ∑ D ∈ J, ∏ p ∈ D, f p

def full (P : Finset ℕ) (f : ℕ → ℚ) : ℚ := ∏ p ∈ P, (1 + f p)

theorem full_eq (P : Finset ℕ) (f : ℕ → ℚ) :
    full P f = expansion P.powerset f := prod_one_add _

theorem expansion_nonneg {J : Finset (Finset ℕ)} {f : ℕ → ℚ}
    (hs : J ⊆ P.powerset) (hf : ∀ p ∈ P, 0 ≤ f p) :
    0 ≤ expansion J f :=
  sum_nonneg fun _ h => prod_nonneg fun _ hp => hf _ ((mem_powerset.mp (hs h)) hp)

theorem expansion_le_full {J : Finset (Finset ℕ)} {f : ℕ → ℚ}
    (hs : J ⊆ P.powerset) (hf : ∀ p ∈ P, 0 ≤ f p) :
    expansion J f ≤ full P f := by
  rw [full_eq]
  exact sum_le_sum_of_subset_of_nonneg hs fun _ h _ =>
    prod_nonneg fun _ hp => hf _ ((mem_powerset.mp h) hp)

/-- Select the first product that exceeds T. The order is immaterial. -/
theorem extract (ht : 1 ≤ T) (hz : ∀ p ∈ P, p ≤ Z)
    (hD : D ∈ high P T) : ∃ A ∈ middle P T Z, A ⊆ D := by
  induction D using Finset.induction_on with
  | empty =>
    have h := (mem_filter.mp hD).2
    exact (h (by simpa [modulus] using ht)).elim
  | @insert p D hi ih =>
    obtain ⟨hs,hl⟩ := mem_filter.mp hD
    have hs' := mem_powerset.mp hs
    by_cases hd : modulus D ≤ T
    · have hh : modulus (insert p D) ≤ T*Z := by
        rw [show modulus (insert p D) = p * modulus D from prod_insert hi, mul_comm]
        exact Nat.mul_le_mul hd (hz p (hs' (mem_insert_self _ _)))
      exact ⟨insert p D, mem_filter.mpr ⟨hs, Nat.lt_of_not_ge hl, hh⟩, Subset.refl _⟩
    · obtain ⟨A,hA,hsub⟩ := ih (mem_filter.mpr
        ⟨mem_powerset.mpr ((subset_insert p D).trans hs'), hd⟩)
      exact ⟨A,hA,hsub.trans (subset_insert p D)⟩

/-- Each high monomial is sent injectively to its residual part and
one selected middle monomial, preserving its exact coefficient. -/
theorem high_le {f : ℕ → ℚ} (ht : 1 ≤ T) (hz : ∀ p ∈ P, p ≤ Z)
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    expansion (high P T) f ≤ full P f * expansion (middle P T Z) f := by
  let pick (D : Finset ℕ) := if h : D ∈ high P T then (extract ht hz h).choose else ∅
  have pick_spec (D : Finset ℕ) (h : D ∈ high P T) : pick D ∈ middle P T Z ∧ pick D ⊆ D := by
    simp only [pick, dite_eq_left h]
    exact (extract ht hz h).choose_spec
  let g (D : Finset ℕ) := (D \ pick D, pick D)
  let w (z : Finset ℕ × Finset ℕ) := (∏ p ∈ z.1, f p) * ∏ p ∈ z.2, f p
  have hg : Set.InjOn g ↑(high P T) := by
    intro A hA B hB he
    have hu := congrArg (fun z => z.1 ∪ z.2) he
    change A \ pick A ∪ pick A = B \ pick B ∪ pick B at hu
    rwa [sdiff_union_of_subset (pick_spec _ hA).2, sdiff_union_of_subset (pick_spec _ hB).2] at hu
  have hs : (high P T).image g ⊆ P.powerset ×ˢ middle P T Z := by
    intro z hz'
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hz'
    exact mem_product.mpr ⟨mem_powerset.mpr (Subset.trans sdiff_subset
      (mem_powerset.mp (mem_filter.mp hD).1)), (pick_spec D hD).1⟩
  calc
    _ = ∑ z ∈ (high P T).image g, w z := by
      rw [sum_image hg]
      exact sum_congr rfl fun D h => (prod_sdiff (f := f) (pick_spec _ h).2).symm
    _ ≤ ∑ z ∈ P.powerset ×ˢ middle P T Z, w z := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro z h _
      have ⟨h1,h2⟩ := mem_product.mp h
      exact mul_nonneg (prod_nonneg fun _ hp => hf _ (mem_powerset.mp h1 hp))
        (prod_nonneg fun _ hp => hf _ (mem_powerset.mp (mem_filter.mp h2).1 hp))
    _ = _ := by rw [full_eq, expansion, expansion, sum_mul_sum, sum_product]

/-- Multiplicative weights may be chosen directly over the rationals. -/
structure Cut (P : Finset ℕ) (T Z : ℕ) (b : ℕ → ℚ) (H : ℚ) : Prop where
  threshold : 1 ≤ T
  ceiling : 1 ≤ Z
  primes : ∀ p ∈ P, p ≤ Z
  nonneg : ∀ p ∈ P, 0 ≤ b p
  pos : 0 < H
  weight : ∀ D ∈ middle P T Z, H ≤ ∏ p ∈ D, b p

theorem Cut.rankin {b a : ℕ → ℚ} (hc : Cut P T Z b H) (ha : ∀ p ∈ P, 0 ≤ a p) :
    expansion (middle P T Z) a ≤ full P (fun p => b p * a p) / H := by
  apply (le_div_iff₀ hc.pos).mpr
  rw [expansion, sum_mul]
  apply le_trans _ (expansion_le_full (J := middle P T Z) (P := P) (filter_subset ..)
    (fun p hp => mul_nonneg (hc.nonneg p hp) (ha p hp)))
  apply sum_le_sum
  intro D hD
  rw [prod_mul_distrib, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc.weight _ hD)
    (prod_nonneg fun _ hp => ha _ (mem_powerset.mp (mem_filter.mp hD).1 hp))
end

section
variable {F : ℕ → ℕ → ℚ} {b a : ℕ → ℚ} {C δ : ℚ}

/-- The local mean is the average over a full period, even when
the number of trial translations is shorter than the period. -/
structure Model (P : Finset ℕ) (F : ℕ → ℕ → ℚ) (a : ℕ → ℚ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  nonneg : ∀ p ∈ P, ∀ t, 0 ≤ F p t
  periodic : ∀ p ∈ P, ∀ v, F p (v % p) = F p v
  mean : ∀ p ∈ P, (∑ t ∈ range p, F p t) / (p:ℚ) = a p

theorem Model.nn (hm : Model P F a) (p : ℕ) (hp : p ∈ P) : 0 ≤ a p := by
  rw [← hm.mean p hp]
  exact div_nonneg (sum_nonneg fun t _ => hm.nonneg p hp t) (Nat.cast_nonneg _)

theorem Model.expansion_le {J : Finset (Finset ℕ)} {K : ℕ} (hm : Model P F a)
    (hs : J ⊆ P.powerset) (hK : ∀ D ∈ J, modulus D ≤ K) (N : ℕ) :
    (∑ v ∈ range N, expansion J (fun p => F p v)) ≤
      ((N:ℚ)+K) * expansion J a := by
  unfold expansion
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro D hD
  have hh := mem_powerset.mp (hs hD)
  calc
    _ = ∑ v ∈ range N, ∏ p ∈ D, F p (v % p) := by
      exact sum_congr rfl fun v _ => prod_congr rfl fun p hp => (hm.periodic _ (hh hp) v).symm
    _ ≤ ((N:ℚ)+modulus D) * ∏ p ∈ D, (∑ t ∈ range p, F p t) / (p:ℚ) :=
      interval_product (fun p h => hm.prime p (hh h)) N F (fun _ h => hm.nonneg _ (hh h))
    _ = ((N:ℚ)+modulus D) * ∏ p ∈ D, a p :=
      congrArg _ (prod_congr rfl fun p hp => hm.mean p (hh hp))
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (Nat.cast_le.mpr (hK D hD))) (prod_nonneg fun p hp => hm.nn _ (hh hp))

def excess (P : Finset ℕ) (b a : ℕ → ℚ) (H δ : ℚ) :=
  full P (fun p => b p * a p) / (H * δ)

/-- Combine the low terms and just one selected initial segment of every high term. -/
theorem Cut.average (hc : Cut P T Z b H) (hm : Model P F a)
    (hδ : 0 < δ) (hC : 0 ≤ C) (h0 : C * full P a = 1)
    (hl : ∀ v, C * full P (fun p => F p v) ≤ δ⁻¹) (N : ℕ) :
    (∑ v ∈ range N, C * full P (fun p => F p v)) ≤
      ((N:ℚ) + ↑(T*Z)) * (1 + excess P b a H δ) := by
  let K := T*Z
  have hlow : (∑ v ∈ range N, C * expansion (low P T) (fun p => F p v)) ≤ (N:ℚ) + K := by
    rw [← mul_sum]
    have hs : low P T ⊆ P.powerset := filter_subset ..
    have hk (D : Finset ℕ) (h : D ∈ low P T) : modulus D ≤ K :=
      le_trans (mem_filter.mp h).2 (Nat.le_mul_of_pos_right _ hc.ceiling)
    calc
      _ ≤ C * (((N:ℚ)+K) * expansion (low P T) a) :=
        mul_le_mul_of_nonneg_left (hm.expansion_le hs hk N) hC
      _ ≤ C * (((N:ℚ)+K) * full P a) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (expansion_le_full hs hm.nn) (by positivity)) hC
      _ = _ := by rw [mul_left_comm, h0, mul_one]
  have hhigh :
      (∑ v ∈ range N, C * expansion (high P T) (fun p => F p v)) ≤
        ((N:ℚ)+K) * excess P b a H δ := by
    have hs : middle P T Z ⊆ P.powerset := filter_subset ..
    have hk (D : Finset ℕ) (h : D ∈ middle P T Z) : modulus D ≤ K := (mem_filter.mp h).2.2
    calc
      _ ≤ ∑ v ∈ range N, δ⁻¹ * expansion (middle P T Z) (fun p => F p v) := by
        apply sum_le_sum
        intro v _
        have hn := fun p h => hm.nonneg p h v
        apply le_trans (mul_le_mul_of_nonneg_left (high_le hc.threshold hc.primes hn) hC)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hl v) (expansion_nonneg hs hn)
      _ ≤ δ⁻¹ * (((N:ℚ)+K) * expansion (middle P T Z) a) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hm.expansion_le hs hk N) (by positivity)
      _ ≤ δ⁻¹ * (((N:ℚ)+K) * (full P (fun p => b p*a p)/H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc.rankin hm.nn)
          (by positivity)) (by positivity)
      _ = _ := by rw [excess, div_mul_eq_div_div, div_eq_inv_mul _ δ, mul_left_comm]
  have split (f : ℕ → ℚ) : full P f = expansion (low P T) f + expansion (high P T) f :=
    (full_eq P f).trans (sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [split, mul_add]
  rw [sum_add_distrib, mul_one]
  exact add_le_add hlow hhigh
end

section
/-- A single candidate may use any balanced periodic family of forbidden sets.
The order of arguments of blocked is prime, then translation index. -/
structure Trial where
  N : ℕ
  nu : ℕ → ℕ
  blocked : ℕ → ℕ → Finset ℕ

namespace Trial
variable {S : Trial}

structure Regular (S : Trial) (P : Finset ℕ) : Prop where
  count_pos : 0 < S.N
  prime : ∀ p ∈ P, p.Prime
  sparse : ∀ p ∈ P, 2 * S.nu p < p
  subset : ∀ p ∈ P, ∀ v, S.blocked p v ⊆ range p
  count : ∀ p ∈ P, ∀ v, (S.blocked p v).card = S.nu p
  periodic : ∀ p ∈ P, ∀ v, S.blocked p (v % p) = S.blocked p v
  balanced : ∀ p ∈ P, ∀ x ∈ range p,
    ((range p).filter fun v => x ∈ S.blocked p v).card = S.nu p

def passAt (S : Trial) (θ : Choice P) (v : ℕ) : Prop :=
  ∀ p, ∀ h : p ∈ P, θ p h ∉ S.blocked p v

def mark (S : Trial) (θ : Choice P) (v : ℕ) : ℚ := if S.passAt θ v then 1 else 0

def passed (S : Trial) (θ : Choice P) := (range S.N).filter (S.passAt θ)

def total (S : Trial) (θ : Choice P) : ℚ := ∑ v ∈ range S.N, S.mark θ v

theorem total_eq_card (S : Trial) (θ : Choice P) :
    S.total θ = ((S.passed θ).card : ℚ) := by rw [total, passed]; exact sum_boole _ _

def overlap (S : Trial) (p u v : ℕ) := (S.blocked p u ∩ S.blocked p v).card

theorem Regular.overlap_le (hs : S.Regular P) (hp : p ∈ P) (u v : ℕ) :
    S.overlap p u v ≤ S.nu p :=
  (card_le_card inter_subset_left).trans_eq (hs.count p hp u)

theorem Regular.overlap_sum (hs : S.Regular P) (hp : p ∈ P) (u : ℕ) :
    (∑ v ∈ range p, (S.overlap p u v : ℚ)) = (S.nu p:ℚ)^2 := by
  have hh (v : ℕ) : (S.overlap p u v:ℚ) =
      ∑ x ∈ S.blocked p u, if x ∈ S.blocked p v then (1:ℚ) else 0 := by
    rw [sum_boole, overlap]
    congr 2

  simp_rw [hh]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ S.blocked p u, (S.nu p:ℚ) := by
      apply sum_congr rfl
      intro x hx
      rw [sum_boole, hs.balanced p hp x (hs.subset p hp u hx)]
    _ = _ := by rw [sum_const, nsmul_eq_mul, hs.count p hp u, sq]

/-- The probability of passing one prime and the correction for two indices. -/
def single (S : Trial) (p : ℕ) : ℚ := ((p:ℚ) - S.nu p)/p

def constant (S : Trial) (p : ℕ) : ℚ :=
  ((p:ℚ) - 2*S.nu p) * p / ((p:ℚ)-S.nu p)^2

def pair (S : Trial) (u p v : ℕ) : ℚ :=
  (S.overlap p u v:ℚ) / ((p:ℚ) - 2*S.nu p)

def mean (S : Trial) (p : ℕ) : ℚ :=
  (S.nu p:ℚ)^2 / ((p:ℚ) * ((p:ℚ) - 2*S.nu p))

def density (S : Trial) (P : Finset ℕ) : ℚ := ∏ p ∈ P, S.single p

def scale (S : Trial) (P : Finset ℕ) : ℚ := ∏ p ∈ P, S.constant p

def ratio (S : Trial) (P : Finset ℕ) (u v : ℕ) : ℚ :=
  S.scale P * full P (fun p => S.pair u p v)

theorem Regular.pos_q (hs : S.Regular P) (hp : p ∈ P) : (0:ℚ) < p :=
  Nat.cast_pos.mpr (hs.prime p hp).pos

theorem Regular.pos_diff (hs : S.Regular P) (hp : p ∈ P) :
    (0:ℚ) < (p:ℚ) - S.nu p := by
  apply sub_pos.mpr
  have h := hs.sparse p hp
  exact Nat.cast_lt.mpr (by omega)

theorem Regular.pos_twice (hs : S.Regular P) (hp : p ∈ P) :
    (0:ℚ) < (p:ℚ) - 2*S.nu p := by
  apply sub_pos.mpr
  exact_mod_cast hs.sparse p hp

theorem Regular.single_pos (hs : S.Regular P) (hp : p ∈ P) : 0 < S.single p :=
  div_pos (hs.pos_diff hp) (hs.pos_q hp)

theorem Regular.constant_pos (hs : S.Regular P) (hp : p ∈ P) : 0 < S.constant p :=
  div_pos (mul_pos (hs.pos_twice hp) (hs.pos_q hp)) (pow_pos (hs.pos_diff hp) _)

theorem Regular.density_pos (hs : S.Regular P) : 0 < S.density P :=
  prod_pos fun _ hp => hs.single_pos hp

theorem Regular.scale_pos (hs : S.Regular P) : 0 < S.scale P :=
  prod_pos fun _ hp => hs.constant_pos hp

theorem Regular.asModel (hs : S.Regular P) (u : ℕ) : Model P (S.pair u) S.mean := by
  refine ⟨hs.prime, fun p hp _ => div_nonneg (Nat.cast_nonneg _) (hs.pos_twice hp).le,
    ?_, ?_⟩
  · intro p hp v
    rw [pair, pair, overlap, overlap, hs.periodic p hp v]
  · intro p hp
    unfold pair mean
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, hs.overlap_sum hp, mul_inv_rev]
    ring

theorem Regular.normalized (hs : S.Regular P) : S.scale P * full P S.mean = 1 := by
  rw [scale, full, ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have h0 := hs.pos_q hp
  have h1 := hs.pos_diff hp
  have h2 := hs.pos_twice hp
  unfold constant mean
  field_simp
  ring

end Trial
end

section
namespace Trial
variable {S : Trial}

def window (S : Trial) (u v p : ℕ) :=
  range p \ (S.blocked p u ∪ S.blocked p v)

theorem two_count (S : Trial) (P : Finset ℕ) (u v : ℕ) :
    (∑ θ ∈ space P, S.mark θ u * S.mark θ v) =
      ∏ p ∈ P, ((S.window u v p).card:ℚ) := by
  have he : (space P).filter (fun θ => S.passAt θ u ∧ S.passAt θ v) =
      P.pi (β := fun _ => ℕ) (S.window u v) := by
    ext θ
    rw [Finset.mem_filter]
    simp only [space, mem_pi, window, mem_sdiff, mem_union, passAt]
    constructor
    · rintro ⟨hs, hu, hv⟩ p hp
      exact ⟨hs p hp, not_or.mpr ⟨hu p hp, hv p hp⟩⟩
    · intro h
      exact ⟨fun p hp => (h p hp).1, fun p hp => (not_or.mp (h p hp).2).1,
        fun p hp => (not_or.mp (h p hp).2).2⟩
  have hm (θ : Choice P) : S.mark θ u * S.mark θ v =
      if S.passAt θ u ∧ S.passAt θ v then (1:ℚ) else 0 := by
    unfold mark
    split_ifs <;> simp_all only [one_mul, zero_mul, and_false, and_true, not_true_eq_false]
  simp_rw [hm]
  rw [sum_boole, he, choices_card, Nat.cast_prod]

theorem Regular.window_same (hs : S.Regular P) (hp : p ∈ P) (u : ℕ) :
    ((S.window u u p).card:ℚ) = (p:ℚ) * S.single p := by
  have hN := hs.sparse p hp
  rw [window, union_idempotent, card_sdiff_of_subset (hs.subset p hp u),
    card_range, hs.count p hp u, Nat.cast_sub (by omega), single,
    mul_div_cancel₀ _ (hs.pos_q hp).ne']

theorem Regular.window_pair (hs : S.Regular P) (hp : p ∈ P) (u v : ℕ) :
    ((S.window u v p).card:ℚ) =
      (p:ℚ) * (S.single p)^2 * (S.constant p * (1+S.pair u p v)) := by
  have hsub := union_subset (hs.subset p hp u) (hs.subset p hp v)
  have hcard := card_union_add_card_inter (S.blocked p u) (S.blocked p v)
  have hle := card_le_card hsub
  rw [card_range] at hle
  rw [hs.count p hp u, hs.count p hp v] at hcard
  have hnat : (S.window u v p).card + 2*S.nu p = p + S.overlap p u v := by
    rw [window, card_sdiff_of_subset hsub, card_range, overlap]
    omega
  have he : ((S.window u v p).card:ℚ) + 2*S.nu p = (p:ℚ) + S.overlap p u v := by
    exact_mod_cast hnat
  have h0 := hs.pos_q hp
  have h1 := hs.pos_diff hp
  have h2 := hs.pos_twice hp
  rw [eq_sub_of_add_eq he]
  unfold single constant pair
  field_simp
  ring

theorem Regular.one_count (hs : S.Regular P) (u : ℕ) :
    (∑ θ ∈ space P, S.mark θ u) = ((space P).card:ℚ) * S.density P := by
  rw [space_card, modulus, Nat.cast_prod, density, ← prod_mul_distrib]
  calc
    _ = ∑ θ ∈ space P, S.mark θ u * S.mark θ u := by
      apply sum_congr rfl
      intro θ _
      unfold mark
      split <;> simp
    _ = _ := (S.two_count P u u).trans (prod_congr rfl fun p hp => hs.window_same hp u)

theorem Regular.pair_count (hs : S.Regular P) (u v : ℕ) :
    (∑ θ ∈ space P, S.mark θ u * S.mark θ v) =
      ((space P).card:ℚ) * (S.density P)^2 * S.ratio P u v := by
  rw [two_count, space_card, modulus, Nat.cast_prod, density, ← prod_pow, ratio, scale,
    full, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun p hp => hs.window_pair hp u v

theorem Regular.ratio_le (hs : S.Regular P) (u v : ℕ) :
    S.ratio P u v ≤ (S.density P)⁻¹ := by
  have h : (∑ θ ∈ space P, S.mark θ u * S.mark θ v) ≤ ∑ θ ∈ space P, S.mark θ u := by
    apply sum_le_sum
    intro θ _
    unfold mark
    split_ifs <;> simp
  rw [hs.pair_count, hs.one_count, sq, ← mul_assoc, mul_assoc _ (S.density P)] at h
  have hpos : (0:ℚ) < (space P).card := by
    rw [space_card]
    exact Nat.cast_pos.mpr (modulus_pos hs.prime)
  have hh := le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (mul_pos hpos hs.density_pos)
  rw [← one_div, le_div_iff₀ hs.density_pos, mul_comm]
  exact hh

end Trial
end

section
namespace Trial
variable {S : Trial} {b : ℕ → ℚ}

def expected (S : Trial) (P : Finset ℕ) : ℚ := S.N * S.density P

def varianceBound (S : Trial) (P : Finset ℕ) (T Z : ℕ) (b : ℕ → ℚ) (H : ℚ) : ℚ :=
  (1 + (↑(T*Z):ℚ)/S.N) * (1 + excess P b S.mean H (S.density P)) - 1

def weak (S : Trial) (θ : Choice P) : ℚ :=
  if 2*S.total θ < S.expected P then 1 else 0

theorem weak_nonneg (S : Trial) (θ : Choice P) : 0 ≤ S.weak θ := by
  unfold weak
  split <;> simp

theorem Regular.expected_pos (hs : S.Regular P) : 0 < S.expected P :=
  mul_pos (Nat.cast_pos.mpr hs.count_pos) hs.density_pos

theorem Regular.first_moment (hs : S.Regular P) :
    (∑ θ ∈ space P, S.total θ) = (space P).card * S.expected P := by
  unfold total expected
  rw [sum_comm]
  simp_rw [hs.one_count]
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

theorem Regular.second_moment (hs : S.Regular P) (hc : Cut P T Z b H) :
    (∑ θ ∈ space P, (S.total θ)^2) ≤
      (space P).card * (S.expected P)^2 * (1+S.varianceBound P T Z b H) := by
  let f := (↑(space P).card:ℚ) * (S.density P)^2
  have hf : 0 ≤ f := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hN : (0:ℚ) < S.N := Nat.cast_pos.mpr hs.count_pos
  have ha (u : ℕ) : (∑ v ∈ range S.N, S.ratio P u v) ≤
      ((S.N:ℚ)+↑(T*Z)) * (1 + excess P b S.mean H (S.density P)) :=
    hc.average (hs.asModel u) hs.density_pos hs.scale_pos.le hs.normalized (hs.ratio_le u) _
  have hsum (θ : Choice P) : (S.total θ)^2 =
      ∑ u ∈ range S.N, ∑ v ∈ range S.N, S.mark θ u * S.mark θ v := by
    rw [total, sq, sum_mul_sum]
  simp_rw [hsum]
  rw [sum_comm]
  calc
    _ = ∑ u ∈ range S.N, f * (∑ v ∈ range S.N, S.ratio P u v) := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun v _ => hs.pair_count u v
    _ ≤ ∑ _ ∈ range S.N,
        f * (((S.N:ℚ)+↑(T*Z)) * (1 + excess P b S.mean H (S.density P))) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ha u) hf
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, expected, varianceBound, add_sub_cancel]
      unfold f
      field_simp

theorem Regular.variance (hs : S.Regular P) (hc : Cut P T Z b H) :
    (∑ θ ∈ space P, (S.total θ - S.expected P)^2) ≤
      (space P).card * (S.expected P)^2 * S.varianceBound P T Z b H := by
  simp_rw [sub_sq]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hs.first_moment,
    sum_const, nsmul_eq_mul]
  linarith only [hs.second_moment hc]

theorem Regular.chebyshev (hs : S.Regular P) (θ : Choice P) :
    (S.expected P)^2 * S.weak θ ≤ 4 * (S.total θ - S.expected P)^2 := by
  unfold weak
  split
  · rename_i h
    have he := hs.expected_pos
    nlinarith
  · rw [mul_zero]
    positivity

theorem Regular.fraction (hs : S.Regular P) (hc : Cut P T Z b H) :
    (∑ θ ∈ space P, S.weak θ) ≤ (space P).card * (4 * S.varianceBound P T Z b H) := by
  apply le_of_mul_le_mul_left _ (pow_pos hs.expected_pos 2)
  have ht := sum_le_sum (s := space P) (fun θ _ => hs.chebyshev θ)
  rw [← mul_sum, ← mul_sum] at ht
  exact (ht.trans (mul_le_mul_of_nonneg_left (hs.variance hc)
    (by decide : (0:ℚ) ≤ 4))).trans_eq (by ring)

theorem Regular.bad_card (hs : S.Regular P) (hc : Cut P T Z b H) :
    (((space P).filter fun θ => 2*((S.passed θ).card:ℚ) < S.expected P).card:ℚ) ≤
      (space P).card * (4 * S.varianceBound P T Z b H) := by
  have hh := hs.fraction hc
  simp_rw [weak, total_eq_card] at hh
  rwa [sum_boole] at hh

end Trial
end

section
/-- A fixed population of grids, each with its own weighted list of candidates.
Every candidate will see precisely the same vector of residues. -/
structure Batch (ι κ : Type*) where
  grids : Finset ι
  pool : ι → Finset κ
  weight : ι → κ → ℚ
  trial : ι → κ → Trial

namespace Batch

variable {ι κ : Type*} {A : Batch ι κ} {ε : ℚ}
variable {i : ι} {E : Finset (Choice P)}

structure Ready (A : Batch ι κ) (P : Finset ℕ) (ε : ℚ) : Prop where
  nonneg : ∀ i ∈ A.grids, ∀ j ∈ A.pool i, 0 ≤ A.weight i j
  norm : ∀ i ∈ A.grids, (∑ j ∈ A.pool i, A.weight i j) = 1
  fail : ∀ i ∈ A.grids, ∀ j ∈ A.pool i,
    (∑ θ ∈ space P, (A.trial i j).weak θ) ≤ (space P).card * ε

theorem ready_of_cut
    (hn : ∀ i ∈ A.grids, ∀ j ∈ A.pool i, 0 ≤ A.weight i j)
    (hw : ∀ i ∈ A.grids, (∑ j ∈ A.pool i, A.weight i j) = 1)
    (hr : ∀ i ∈ A.grids, ∀ j ∈ A.pool i, (A.trial i j).Regular P)
    (hc : ∀ i ∈ A.grids, ∀ j ∈ A.pool i, ∃ T Z b H, Cut P T Z b H ∧
      4 * (A.trial i j).varianceBound P T Z b H ≤ ε) : A.Ready P ε := by
  refine ⟨hn,hw,?_⟩
  intro i hi j hj
  obtain ⟨T,Z,b,H,h,h'⟩ := hc i hi j hj
  exact ((hr i hi j hj).fraction h).trans (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _))

def loss (A : Batch ι κ) (i : ι) (θ : Choice P) : ℚ :=
  ∑ j ∈ A.pool i, A.weight i j * (A.trial i j).weak θ

def saved (A : Batch ι κ) (i : ι) (θ : Choice P) : Finset κ :=
  (A.pool i).filter fun j => (A.trial i j).expected P ≤ 2*((A.trial i j).passed θ).card

def spoiled (A : Batch ι κ) (θ : Choice P) : Finset ι :=
  A.grids.filter fun i => 1 < 2*A.loss i θ

theorem Ready.loss_nonneg (ha : A.Ready P ε) (hi : i ∈ A.grids) (θ : Choice P) :
    0 ≤ A.loss i θ :=
  sum_nonneg fun j hj => mul_nonneg (ha.nonneg i hi j hj) (Trial.weak_nonneg _ _)

theorem Ready.saved_weight (ha : A.Ready P ε) {θ : Choice P}
    (hi : i ∈ A.grids) (h : i ∉ A.spoiled θ) :
    1 ≤ 2 * (∑ j ∈ A.saved i θ, A.weight i j) := by
  have h1 : 2*A.loss i θ ≤ 1 :=
    le_of_not_gt (fun hh => h (mem_filter.mpr ⟨hi, hh⟩))
  have hs : A.loss i θ + (∑ j ∈ A.saved i θ, A.weight i j) = 1 := by
    rw [loss, saved, sum_filter, ← sum_add_distrib, ← ha.norm i hi]
    apply sum_congr rfl
    intro j _
    rw [Trial.weak, Trial.total_eq_card]
    split
    · rename_i h'
      rw [ite_eq_right (not_le.mpr h'), mul_one, add_zero]
    · rename_i h'
      rw [ite_eq_left (le_of_not_gt h'), mul_zero, zero_add]
  linarith

theorem saved_pass {θ : Choice P} {j : κ} (h : j ∈ A.saved i θ) :
    j ∈ A.pool i ∧ (A.trial i j).expected P ≤ 2*((A.trial i j).passed θ).card :=
  mem_filter.mp h

theorem Ready.loss_sum (ha : A.Ready P ε) (hi : i ∈ A.grids) :
    (∑ θ ∈ space P, A.loss i θ) ≤ (space P).card * ε := by
  unfold loss
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ A.pool i, A.weight i j * ((space P).card * ε) := by
      apply sum_le_sum
      intro j hj
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ha.fail i hi j hj) (ha.nonneg i hi j hj)
    _ = _ := by rw [← sum_mul, ha.norm i hi, one_mul]

theorem Ready.spoiled_sum (ha : A.Ready P ε) :
    (∑ θ ∈ space P, ((A.spoiled θ).card:ℚ)) ≤
      (space P).card * (2 * ε) * A.grids.card := by
  calc
    _ ≤ ∑ θ ∈ space P, ∑ i ∈ A.grids, 2 * A.loss i θ := by
      apply sum_le_sum
      intro θ _
      rw [spoiled, ← sum_boole]
      apply sum_le_sum
      intro i hi
      split
      · exact le_of_lt (by assumption)
      · exact mul_nonneg (by decide) (ha.loss_nonneg hi θ)
    _ ≤ ∑ _ ∈ A.grids, (2:ℚ) * ((space P).card * ε) := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ha.loss_sum hi) (by decide)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- Conditioning on any prescribed nonempty event costs exactly the inverse
of its density. Independence between candidates is never used. -/
theorem Ready.common (ha : A.Ready P ε) (hs : E ⊆ space P) (hn : E.Nonempty) :
    ∃ θ ∈ E, (E.card:ℚ) * (A.spoiled θ).card ≤
      (space P).card * (2 * ε) * A.grids.card := by
  obtain ⟨θ,hθ,hmin⟩ := exists_min_image E (fun θ => ((A.spoiled θ).card:ℚ)) hn
  refine ⟨θ,hθ,?_⟩
  calc
    _ = ∑ _ ∈ E, ((A.spoiled θ).card:ℚ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ ψ ∈ E, ((A.spoiled ψ).card:ℚ) := sum_le_sum hmin
    _ ≤ ∑ ψ ∈ space P, ((A.spoiled ψ).card:ℚ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := ha.spoiled_sum

theorem Ready.unconditional (ha : A.Ready P ε) (hp : ∀ p ∈ P, p.Prime) :
    ∃ θ ∈ space P, ((A.spoiled θ).card:ℚ) ≤ 2 * ε * A.grids.card := by
  have h : 0 < (space P).card := by rw [space_card]; exact modulus_pos hp
  obtain ⟨θ,hθ,hc⟩ := ha.common (Subset.refl _) (card_pos.mp h)
  rw [mul_assoc] at hc
  exact ⟨θ,hθ,le_of_mul_le_mul_left hc (Nat.cast_pos.mpr h)⟩

end Batch
end

section
/-- Pulling a forbidden set back by any permutation preserves its size. -/
theorem permutation_card {f : ℕ → ℕ} {F : Finset ℕ}
    (hs : F ⊆ range p) (hm : ∀ x ∈ range p, f x ∈ range p)
    (hi : Set.InjOn f ↑(range p)) :
    ((range p).filter fun x => f x ∈ F).card = F.card := by
  have he : (range p).image f = range p := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact hm x hx
    · rw [card_image_iff.mpr hi]
  apply card_bij (fun x _ => f x)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ h _ k => hi (mem_filter.mp h).1 (mem_filter.mp k).1
  · intro y hy
    have him : y ∈ (range p).image f := he.symm ▸ hs hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp him
    exact ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩

def residue (p : ℕ) (z : ℤ) : ℕ := (z % (p:ℤ)).toNat

theorem residue_mem (hp : p.Prime) (z : ℤ) : residue p z ∈ range p := by
  have hh : (0:ℤ) < p := by exact_mod_cast hp.pos
  exact mem_range.mpr ((Int.toNat_lt (Int.emod_nonneg z hh.ne')).mpr (Int.emod_lt_of_pos z hh))

theorem residue_eq (hp : p.Prime) {y z : ℤ} :
    residue p y = residue p z ↔ y ≡ z [ZMOD p] := by
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [residue, residue, ← Int.natCast_inj, Int.toNat_of_nonneg (Int.emod_nonneg _ hn),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn)]
  rfl

theorem cancel_mod {u v : ℕ} (hu : u ∈ range p) (hv : v ∈ range p)
    (h : (u:ℤ) ≡ (v:ℤ) [ZMOD p]) : u = v := by
  have he : u ≡ v [MOD p] :=
    Int.natCast_inj.mp (by rw [Int.natCast_mod, Int.natCast_mod]; exact h)
  exact he.eq_of_lt_of_lt (mem_range.mp hu) (mem_range.mp hv)

theorem cancel_step (hp : p.Prime) {m : ℤ} (hm : ¬ (p:ℤ) ∣ m)
    {u v : ℕ} (hu : u ∈ range p) (hv : v ∈ range p)
    (h : m*u ≡ m*v [ZMOD p]) : u = v := by
  apply cancel_mod hu hv
  rw [Int.modEq_iff_dvd, ← mul_sub, Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul] at h
  rw [Int.modEq_iff_dvd, Int.natCast_dvd]
  exact h.resolve_left (fun hd => hm (Int.natCast_dvd.mpr hd))

/-- Signed steps and arbitrary fixed phases absorb the direction,
initial point of the interval and candidate-dependent constant shifts. -/
def affine (N : ℕ) (m : ℤ) (z : ℕ → ℤ) (F : ℕ → Finset ℕ) : Trial where
  N := N
  nu := fun p => (F p).card
  blocked := fun p v =>
    (range p).filter fun θ => residue p ((θ:ℤ) + z p + m*v) ∈ F p

variable {m : ℤ} {z : ℕ → ℤ} {F : ℕ → Finset ℕ}

theorem affine_regular (hN : 0 < N) (hp : ∀ p ∈ P, p.Prime)
    (hm : ∀ p ∈ P, ¬ (p:ℤ) ∣ m) (hf : ∀ p ∈ P, F p ⊆ range p)
    (hn : ∀ p ∈ P, 2*(F p).card < p) :
    (affine N m z F).Regular P := by
  refine ⟨hN,hp,hn,fun _ _ _ => filter_subset ..,?_,?_,?_⟩
  · intro p h v
    apply permutation_card (hf p h) (fun _ _ => residue_mem (hp p h) _)
    intro x hx y hy he
    have he' := (residue_eq (hp p h)).mp he
    exact cancel_mod hx hy (Int.ModEq.add_right_cancel (Int.ModEq.refl _)
      (Int.ModEq.add_right_cancel (Int.ModEq.refl _) he'))
  · intro p h v
    ext x
    have he : ((v % p:ℕ):ℤ) ≡ (v:ℤ) [ZMOD p] := by
      rw [Int.natCast_mod]
      exact Int.mod_modEq _ _
    have he' := (residue_eq (hp p h)).mpr ((he.mul_left m).add_left ((x:ℤ)+z p))
    simp only [affine, mem_filter, he']
  · intro p h x hx
    simp only [affine, mem_filter, hx, true_and]
    apply permutation_card (hf p h) (fun _ _ => residue_mem (hp p h) _)
    intro v hv u hu he
    have he' := (residue_eq (hp p h)).mp he
    exact cancel_step (hp p h) (hm p h) hv hu
      (Int.ModEq.add_left_cancel (Int.ModEq.refl _) he')

theorem affine_pass {θ : Choice P} (hθ : θ ∈ space P) :
    v ∈ (affine N m z F).passed θ ↔ v < N ∧
      ∀ p, ∀ h : p ∈ P, residue p ((θ p h:ℤ)+z p+m*v) ∉ F p := by
  rw [Trial.passed, mem_filter]
  simp only [Trial.passAt, affine, mem_range, mem_filter]
  constructor
  · rintro ⟨hv,hh⟩
    exact ⟨hv,fun p h he => hh p h ⟨mem_range.mp (mem_pi.mp hθ p h),he⟩⟩
  · rintro ⟨hv,hh⟩
    exact ⟨hv,fun p h he => hh p h he.2⟩
end

section
/-- The final bound only depends on an upper bound on the local counts. -/
def price (p n : ℕ) (b : ℚ) : ℚ :=
  (1 + b * ((n:ℚ)^2 / ((p:ℚ) * ((p:ℚ) - 2*n)))) / (((p:ℚ)-n)/p)

def bill (P : Finset ℕ) (V : ℕ → ℕ) (b : ℕ → ℚ) : ℚ :=
  ∏ p ∈ P, price p (V p) (b p)

def risk (P : Finset ℕ) (V : ℕ → ℕ) (N T Z : ℕ) (b : ℕ → ℚ) (H : ℚ) : ℚ :=
  4 * ((1 + (↑(T*Z):ℚ)/N) * (1 + bill P V b / H) - 1)

variable {b : ℕ → ℚ} {V : ℕ → ℕ} {S : Trial}

theorem price_mono {n r : ℕ} {w : ℚ} (hn : n ≤ r) (hr : 2*r < p) (hw : 0 ≤ w) :
    0 ≤ price p n w ∧ price p n w ≤ price p r w := by
  have hp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hd : (0:ℚ) < (p:ℚ) - 2*r := sub_pos.mpr (by exact_mod_cast hr)
  have hr' : (0:ℚ) < (p:ℚ) - r := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hnr : (n:ℚ) ≤ r := Nat.cast_le.mpr hn
  have hn' : (0:ℚ) < (p:ℚ) - n := by linarith
  have hd' : (0:ℚ) < (p:ℚ) - 2*n := by linarith
  unfold price
  refine ⟨by positivity,div_le_div₀ (by positivity) ?_ (by positivity)
    (div_le_div_of_nonneg_right (by linarith) hp.le)⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hw
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hnr _)
    (mul_pos hp hd) (mul_le_mul_of_nonneg_left (by linarith) hp.le)

theorem bill_mono {U : ℕ → ℕ} (hu : ∀ p ∈ P, U p ≤ V p)
    (hv : ∀ p ∈ P, 2 * V p < p) (hw : ∀ p ∈ P, 0 ≤ b p) :
    0 ≤ bill P U b ∧ bill P U b ≤ bill P V b := by
  have h p (hp : p ∈ P) := price_mono (hu p hp) (hv p hp) (hw p hp)
  exact ⟨prod_nonneg fun p hp => (h p hp).1, prod_le_prod₀
    (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)⟩

theorem Trial.risk_eq (S : Trial) (P : Finset ℕ) (T Z : ℕ) (b : ℕ → ℚ) (H : ℚ) :
    4*S.varianceBound P T Z b H = risk P S.nu S.N T Z b H := by
  have he : bill P S.nu b = full P (fun p => b p * S.mean p) / S.density P :=
    prod_div_distrib (fun p => 1 + b p * S.mean p) S.single
  rw [risk, he, Trial.varianceBound, excess, ← div_mul_eq_div_div, mul_comm _ H]

theorem risk_mono {U : ℕ → ℕ} {M : ℕ} (hc : Cut P T Z b H)
    (hn : 0 < N) (hm : N ≤ M) (hu : ∀ p ∈ P, U p ≤ V p)
    (hv : ∀ p ∈ P, 2 * V p < p) :
    risk P U M T Z b H ≤ risk P V N T Z b H := by
  obtain ⟨hu',hv'⟩ := bill_mono hu hv hc.nonneg
  have hh := hc.pos
  unfold risk
  apply mul_le_mul_of_nonneg_left _ (by decide)
  apply sub_le_sub _ le_rfl
  exact mul_le_mul (add_le_add le_rfl (div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hm)))
    (add_le_add le_rfl (div_le_div_of_nonneg_right hv' hh.le)) (by positivity) (by positivity)

theorem Trial.Regular.uniform (hs : S.Regular P) (hc : Cut P T Z b H)
    (hn : 0 < N) (hm : N ≤ S.N) (hu : ∀ p ∈ P, S.nu p ≤ V p)
    (hv : ∀ p ∈ P, 2 * V p < p) :
    (∑ θ ∈ space P, S.weak θ) ≤ (space P).card * risk P V N T Z b H := by
  have h := hs.fraction hc
  rw [Trial.risk_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (risk_mono hc hn hm hu hv) (Nat.cast_nonneg _))

theorem Batch.ready_uniform {ι κ : Type*} {A : Batch ι κ}
    (hn : ∀ i ∈ A.grids, ∀ j ∈ A.pool i, 0 ≤ A.weight i j)
    (hw : ∀ i ∈ A.grids, (∑ j ∈ A.pool i, A.weight i j) = 1)
    (hr : ∀ i ∈ A.grids, ∀ j ∈ A.pool i, (A.trial i j).Regular P)
    (hc : Cut P T Z b H) (hN : 0 < N)
    (hm : ∀ i ∈ A.grids, ∀ j ∈ A.pool i, N ≤ (A.trial i j).N)
    (hu : ∀ i ∈ A.grids, ∀ j ∈ A.pool i, ∀ p ∈ P, (A.trial i j).nu p ≤ V p)
    (hv : ∀ p ∈ P, 2 * V p < p) : A.Ready P (risk P V N T Z b H) :=
  ⟨hn,hw,fun i hi j hj => (hr i hi j hj).uniform hc hN (hm i hi j hj) (hu i hi j hj) hv⟩
end

section
/-- Parameters for one affine trial. The fixed term may include a
translation of the original interval before indexing it from zero. -/
structure Line where
  N : ℕ
  step : ℤ
  phase : ℕ → ℤ
  forbidden : ℕ → Finset ℕ

def Line.trial (L : Line) : Trial := affine L.N L.step L.phase L.forbidden

def Line.Fits (L : Line) (P : Finset ℕ) (N : ℕ) (V : ℕ → ℕ) : Prop :=
  N ≤ L.N ∧ ∀ p ∈ P, ¬ (p:ℤ) ∣ L.step ∧ L.forbidden p ⊆ range p ∧ (L.forbidden p).card ≤ V p

theorem Line.Fits.regular {L : Line} {V : ℕ → ℕ} (h : L.Fits P N V)
    (hN : 0 < N) (hp : ∀ p ∈ P, p.Prime) (hv : ∀ p ∈ P, 2 * V p < p) :
    L.trial.Regular P :=
  affine_regular (hN.trans_le h.1) hp (fun p hs => (h.2 p hs).1)
    (fun p hs => (h.2 p hs).2.1) fun p hs =>
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (h.2 p hs).2.2) (hv p hs)

variable {ι κ : Type*} {A : Batch ι κ} {ε : ℚ}

def lines (I : Finset ι) (J : ι → Finset κ) (w : ι → κ → ℚ) (L : ι → κ → Line) :
    Batch ι κ := ⟨I, J, w, fun i j => (L i j).trial⟩

theorem lines_ready {I : Finset ι} {J : ι → Finset κ} {w : ι → κ → ℚ}
    {L : ι → κ → Line} {b : ℕ → ℚ} {V : ℕ → ℕ}
    (hn : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ w i j)
    (hw : ∀ i ∈ I, (∑ j ∈ J i, w i j) = 1)
    (hc : Cut P T Z b H) (hN : 0 < N) (hp : ∀ p ∈ P, p.Prime)
    (hv : ∀ p ∈ P, 2 * V p < p)
    (hL : ∀ i ∈ I, ∀ j ∈ J i, (L i j).Fits P N V) :
    (lines I J w L).Ready P (risk P V N T Z b H) :=
  Batch.ready_uniform hn hw (fun i hi j hj => (hL i hi j hj).regular hN hp hv)
    hc hN (fun i hi j hj => (hL i hi j hj).1)
    (fun i hi j hj p h => ((hL i hi j hj).2 p h).2.2) hv

/-- In particular one may reserve further fixed residues, such as
the four starting offsets, for the common vector itself. -/
theorem Batch.Ready.reserve (ha : A.Ready P ε) (R : ℕ → Finset ℕ)
    (hs : ∀ p ∈ P, R p ⊆ range p) (hr : ∀ p ∈ P, (R p).card < p) :
    ∃ θ ∈ space P, (∀ p, ∀ h : p ∈ P, θ p h ∉ R p) ∧
      (∏ p ∈ P, ((p-(R p).card:ℕ):ℚ)) * (A.spoiled θ).card ≤
        (space P).card * (2 * ε) * A.grids.card := by
  let E : Finset (Choice P) := P.pi (β := fun _ => ℕ) (fun p => range p \ R p)
  have he : E.card = ∏ p ∈ P, (p-(R p).card) := by
    rw [show E.card = _ from choices_card P (fun p => range p \ R p)]
    apply prod_congr rfl
    intro p hp
    rw [card_sdiff_of_subset (hs p hp), card_range]
  have hm : E ⊆ space P := fun θ h => mem_pi.mpr (fun p hp => (mem_sdiff.mp (mem_pi.mp h p hp)).1)
  have hn : E.Nonempty := card_pos.mp (he.symm ▸ prod_pos
    (fun p hp => Nat.sub_pos_of_lt (hr p hp)))
  obtain ⟨θ,hθ,h⟩ := ha.common hm hn
  rw [he, Nat.cast_prod] at h
  exact ⟨θ,hm hθ,fun p hp => (mem_sdiff.mp (mem_pi.mp hθ p hp)).2,h⟩
end

end
end GN06.Translate
