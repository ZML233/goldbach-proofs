import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Terminal
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
Grouped finite inclusion-exclusion for the terminal sieve.
The model and the entire rounding bound are rational numbers.
Each subset of primes uses all of its forbidden residue choices,
so repeated constraints need not be counted more than once.
-/

namespace GN06.Segments
open GN06.Centers GN06.Obstruction
variable {b k k₀ C a p q r ρ Q M ell u W : ℕ} {S : Segment} {T U : Tree}


namespace GroupSieve
open Finset

variable {I J : Finset ℕ} {B : ℕ → Finset ℕ} {d v : ℕ}

def atom (B : ℕ → Finset ℕ) (I : Finset ℕ) (u : ℕ) : ℚ :=
  if ∀ p ∈ I, u % p ∈ B p then 1 else 0

def density (B : ℕ → Finset ℕ) (I : Finset ℕ) : ℚ := ∏ p ∈ I, ((B p).card : ℚ) / p

def weight (B : ℕ → Finset ℕ) (I : Finset ℕ) : ℚ := ∏ p ∈ I, ((B p).card : ℚ)

def interval (ell : ℕ) : Finset ℕ := Ico ell (2 * ell)

theorem interval_error (ell v : ℕ) (hd : 0 < d) :
    |(((interval ell).filter (fun i => i ≡ v [MOD d])).card : ℚ) - (ell : ℚ) / d| ≤ 1 := by
  let a := ((ell : ℚ) - v) / d
  let b := (((2*ell : ℕ) : ℚ) - v) / d
  have hab : a ≤ b := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sub_le_sub (Nat.cast_le.mpr (by omega)) le_rfl
  have hc : 0 ≤ ⌈b⌉ - ⌈a⌉ := sub_nonneg.mpr (Int.ceil_mono hab)
  have he : (((interval ell).filter (fun i => i ≡ v [MOD d])).card : ℤ) = ⌈b⌉ - ⌈a⌉ :=
    (Nat.Ico_filter_modEq_card ell (2*ell) hd v).trans (max_eq_left hc)
  have hm : b - a = (ell : ℚ) / d := by
    simp only [a, b, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [← Int.cast_natCast, he, Int.cast_sub, ← hm, abs_le]
  constructor
  · linarith [Int.le_ceil b, Int.ceil_lt_add_one a]
  · linarith [Int.le_ceil a, Int.ceil_lt_add_one b]

theorem mod_product_iff (hp : ∀ p ∈ I, Nat.Prime p) :
    u ≡ v [MOD modulus I] ↔ ∀ p ∈ I, u ≡ v [MOD p] := by
  induction I using Finset.induction_on with
  | empty => simp [modulus, Nat.ModEq, Nat.mod_one]
  | @insert p I hi ih =>
    have hq (q : ℕ) (hq : q ∈ I) := hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (modulus I) := by
      apply Nat.Coprime.prod_right
      intro q hq'
      exact (Nat.coprime_primes (hp p (mem_insert_self p I)) (hq q hq')).mpr
        (by rintro rfl; exact hi hq')
    rw [show modulus (insert p I) = p * modulus I from prod_insert hi,
      ← Nat.modEq_and_modEq_iff_modEq_mul hc, ih hq, Finset.forall_mem_insert]

theorem card_choices (I : Finset ℕ) (B : ℕ → Finset ℕ) :
    (I.pi (β := fun _ => ℕ) B).card = ∏ p ∈ I, (B p).card :=
  Multiset.card_pi (β := fun _ => ℕ) I.val (fun p => (B p).val)

theorem atom_error (ell : ℕ) (hp : ∀ p ∈ I, Nat.Prime p)
    (hr : ∀ p ∈ I, B p ⊆ range p) :
    |(∑ u ∈ interval ell, atom B I u) - ell * density B I| ≤ weight B I := by
  classical
  let J := I.pi (β := fun _ => ℕ) B
  let all (f : ∀ p, p ∈ I → ℕ) (p : ℕ) := if h : p ∈ I then f p h else 0
  let res (f : ∀ p, p ∈ I → ℕ) := (crt_residue hp (all f)).choose
  have hspec (f : ∀ p, p ∈ I → ℕ) (hf : f ∈ J) (p : ℕ) (hi : p ∈ I) :
      res f % p = f p hi := by
    have hs := (crt_residue hp (all f)).choose_spec.2 p hi
    have hlt : f p hi < p := mem_range.mp (hr p hi (mem_pi.mp hf p hi))
    simpa [res, all, hi, Nat.mod_eq_of_lt hlt] using hs
  have hsplit (u : ℕ) : atom B I u = ∑ f ∈ J, if u ≡ res f [MOD modulus I] then (1 : ℚ) else 0 := by
    unfold atom
    split
    · rename_i h
      let g (p : ℕ) (_ : p ∈ I) := u % p
      have hg : g ∈ J := mem_pi.mpr h
      rw [sum_eq_single_of_mem g hg]
      · exact (ite_eq_left ((mod_product_iff hp).mpr
          (fun p hi => (hspec g hg p hi).symm))).symm
      · intro f hf he
        apply ite_eq_right
        intro hmod
        apply he
        funext p hi
        exact (hspec f hf p hi).symm.trans (((mod_product_iff hp).mp hmod p hi).symm)
    · rename_i h
      symm
      apply sum_eq_zero
      intro f hf
      apply ite_eq_right
      intro hmod
      apply h
      intro p hi
      have he : u % p = f p hi := Eq.trans ((mod_product_iff hp).mp hmod p hi) (hspec f hf p hi)
      rw [he]
      exact mem_pi.mp hf p hi
  have hweight : weight B I = (J.card : ℚ) := by
    rw [weight, show J.card = _ from card_choices I B, Nat.cast_prod]
  have hdensity : density B I = (J.card : ℚ) / modulus I := by
    rw [density, prod_div_distrib, ← hweight, weight, modulus, Nat.cast_prod]
  have hsum : (ell : ℚ) * density B I = ∑ _f ∈ J, (ell : ℚ) / modulus I := by
    rw [hdensity, sum_const, nsmul_eq_mul]
    ring
  have hpos : 0 < modulus I := Finset.prod_pos (fun p hi => (hp p hi).pos)
  simp_rw [hsplit]
  rw [sum_comm, hsum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _f ∈ J, (1 : ℚ) := by
      apply sum_le_sum
      intro f _
      rw [sum_boole]
      exact interval_error ell (res f) hpos
    _ = _ := by simp [hweight]

end GroupSieve


namespace GroupSieve

open Finset

variable {I G P : Finset ℕ} {B : ℕ → Finset ℕ} {f : ℕ → ℚ} {m e : ℚ}

theorem atom_union (I G : Finset ℕ) (B : ℕ → Finset ℕ) (u : ℕ) :
    atom B (I ∪ G) u = atom B I u * atom B G u := by
  simp only [atom, forall_mem_union]
  split_ifs <;> simp_all

theorem density_union (h : Disjoint I G) :
    density B (I ∪ G) = density B I * density B G := prod_union h

theorem weight_union (h : Disjoint I G) :
    weight B (I ∪ G) = weight B I * weight B G := prod_union h

/-- A linear combination of intersection indicators. With density
one obtains the independent residue model. With weight and absolute
coefficients one obtains an integer bound for all rounding errors. -/
def poly (G : Finset ℕ) (coeff model : Finset ℕ → ℚ) : ℚ :=
  ∑ A ∈ G.powerset, coeff A * model A

def sample (B : ℕ → Finset ℕ) (G : Finset ℕ) (coeff : Finset ℕ → ℚ) (i : ℕ) : ℚ :=
  poly G coeff (fun A => atom B A i)

def volume (B : ℕ → Finset ℕ) (G : Finset ℕ) (coeff : Finset ℕ → ℚ) : ℚ :=
  poly G (fun A => |coeff A|) (weight B)

/-- Preserve the error estimate after imposing any further intersection
on primes disjoint from the processed groups. -/
def Control (B : ℕ → Finset ℕ) (P : Finset ℕ) (ell : ℕ)
    (I : Finset ℕ) (f : ℕ → ℚ) (m e : ℚ) : Prop :=
  ∀ S ⊆ P, Disjoint I S →
    |(∑ i ∈ interval ell, f i * atom B S i) - ell * m * density B S| ≤ e * weight B S

theorem control_one (ell : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, B p ⊆ range p) : Control B P ell ∅ (fun _ => 1) 1 1 := by
  intro S hs _
  simpa only [one_mul, mul_one] using
    atom_error ell (fun p h => hp p (hs h)) (fun p h => hr p (hs h))

theorem Control.estimate (h : Control B P ell I f m e) :
    |(∑ u ∈ interval ell, f u) - ell * m| ≤ e := by
  have ht := h ∅ (empty_subset P) (by simp)
  simpa [density, weight, atom] using ht

theorem Control.group (h : Control B P ell I f m e) (hg : G ⊆ P) (hi : Disjoint G I)
    (c : Finset ℕ → ℚ) :
    Control B P ell (G ∪ I) (fun i => sample B G c i * f i)
      (poly G c (density B) * m) (volume B G c * e) := by
  intro S hs hd
  obtain ⟨hgs, his⟩ := disjoint_union_left.mp hd
  have part (A : Finset ℕ) (ha : A ∈ G.powerset) :
      |(∑ i ∈ interval ell, f i * atom B A i * atom B S i) -
        ell * m * (density B A * density B S)| ≤ e * (weight B A * weight B S) := by
    have hA := mem_powerset.mp ha
    have h' := h (A ∪ S) (union_subset (Subset.trans hA hg) hs)
      (disjoint_union_right.mpr ⟨hi.symm.mono_right hA, his⟩)
    have hds := hgs.mono_left hA
    rw [density_union hds, weight_union hds] at h'
    simp_rw [atom_union, mul_assoc] at h' ⊢
    exact h'
  have hsum : (∑ i ∈ interval ell, sample B G c i * f i * atom B S i) =
      ∑ A ∈ G.powerset, c A * (∑ i ∈ interval ell, f i * atom B A i * atom B S i) := by
    simp only [sample, poly, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  have hmain : ell * (poly G c (density B) * m) * density B S =
      ∑ A ∈ G.powerset, c A * (ell * m * (density B A * density B S)) := by
    simp only [poly, sum_mul, mul_sum]
    exact sum_congr rfl (fun A _ => by ring)
  rw [hsum, hmain, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [volume, poly, sum_mul]
  apply sum_le_sum
  intro A ha
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (part A ha) (abs_nonneg _)).trans_eq (by ring)

end GroupSieve


namespace GroupSieve
open Finset

variable {I G P : Finset ℕ} {B : ℕ → Finset ℕ} {h : ℕ}

def upper (h : ℕ) (A : Finset ℕ) : ℚ :=
  if A.card ≤ h then (-1 : ℚ) ^ A.card else 0

def gap (h : ℕ) (A : Finset ℕ) : ℚ := if A.card = h then 1 else 0

theorem gap_nonneg (h u : ℕ) (A : Finset ℕ) :
    0 ≤ gap h A * atom B A u := by
  unfold gap atom
  split_ifs <;> simp

/-- Pair a subset not containing p with the subset obtained by
adjoining p. When p fails the sieve, only the last even layer survives. -/
theorem upper_at_failure (hh : Even h) (hp : p ∈ G) (hu : u % p ∈ B p) :
    sample B G (upper h) u = sample B (G.erase p) (gap h) u := by
  conv_lhs => rw [← insert_erase hp]
  rw [sample, poly, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, sample, poly]
  apply sum_congr rfl
  intro A hA
  have hpA : p ∉ A := fun h => (notMem_erase p G) (mem_powerset.mp hA h)
  have ha : atom B (insert p A) u = atom B A u := by
    simp [atom, hu]
  rw [ha, upper, upper, gap, card_insert_of_notMem hpA]
  by_cases h1 : A.card < h
  · rw [ite_eq_left h1.le, ite_eq_left (by omega : A.card + 1 ≤ h),
      ite_eq_right h1.ne, pow_succ]
    ring
  by_cases h2 : A.card = h
  · rw [h2, ite_eq_left le_rfl, ite_eq_right (by omega : ¬ h + 1 ≤ h),
      ite_eq_left rfl, hh.neg_one_pow]
    ring
  · rw [ite_eq_right (by omega : ¬ A.card ≤ h), ite_eq_right (by omega : ¬ A.card + 1 ≤ h),
      ite_eq_right h2]
    ring

theorem upper_at_success (h : ℕ) (hu : ∀ p ∈ G, u % p ∉ B p) :
    sample B G (upper h) u = 1 := by
  rw [sample, poly, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset G))]
  · simp [upper, atom]
  intro A hA hne
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hne
  have hf : ¬ ∀ q ∈ A, u % q ∈ B q := fun h => hu p (mem_powerset.mp hA hp) (h p hp)
  simp [atom, hf]

theorem sample_nonneg (B : ℕ → Finset ℕ) (u : ℕ) (G : Finset ℕ) (hh : Even h) :
    0 ≤ sample B G (upper h) u := by
  by_cases hu : ∀ p ∈ G, u % p ∉ B p
  · rw [upper_at_success h hu]
    exact zero_le_one
  push Not at hu
  obtain ⟨p,hp,hu⟩ := hu
  rw [upper_at_failure hh hp hu]
  exact sum_nonneg (fun A _ => gap_nonneg _ _ _)

theorem le_gap (hh : Even h) (hp : p ∈ G) (hu : u % p ∈ B p) :
    sample B G (upper h) u ≤ sample B G (gap h) u := by
  rw [upper_at_failure hh hp hu]
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset _ _))
    (fun A _ _ => gap_nonneg _ _ _)

variable {ι : Type*} [DecidableEq ι] {J : Finset ι} {groups : ι → Finset ℕ}

theorem control_product (ell : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, B p ⊆ range p) (hs : ∀ j ∈ J, groups j ⊆ P)
    (hd : (J : Set ι).PairwiseDisjoint groups) (c : ι → Finset ℕ → ℚ) :
    Control B P ell (J.biUnion groups)
      (fun u => ∏ j ∈ J, sample B (groups j) (c j) u)
      (∏ j ∈ J, poly (groups j) (c j) (density B))
      (∏ j ∈ J, volume B (groups j) (c j)) := by
  induction J using Finset.induction_on with
  | empty => simpa using control_one ell hp hr
  | @insert i J hi ih =>
    have hdis : Disjoint (groups i) (J.biUnion groups) := by
      apply (disjoint_biUnion_right _ _ _).mpr
      intro j hj
      exact hd (mem_insert_self _ _) (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
    have old := ih (fun j hj => hs j (mem_insert_of_mem hj))
      (fun _ hj _ hk he => hd (mem_insert_of_mem hj) (mem_insert_of_mem hk) he)
    simp only [biUnion_insert, prod_insert hi]
    exact old.group (hs i (mem_insert_self _ _)) hdis (c i)

/-- none is the product of all upper bounds. some i replaces the
i-th factor by its top layer. -/
def coefficients (h : ι → ℕ) (x : Option ι) (j : ι) : Finset ℕ → ℚ :=
  if x = some j then gap (h j) else upper (h j)

def result (J : Finset ι) (groups : ι → Finset ℕ) (B : ℕ → Finset ℕ)
    (h : ι → ℕ) (x : Option ι) (u : ℕ) : ℚ :=
  ∏ j ∈ J, sample B (groups j) (coefficients h x j) u

def main (J : Finset ι) (groups : ι → Finset ℕ) (B : ℕ → Finset ℕ)
    (h : ι → ℕ) (x : Option ι) : ℚ :=
  ∏ j ∈ J, poly (groups j) (coefficients h x j) (density B)

def error (J : Finset ι) (groups : ι → Finset ℕ) (B : ℕ → Finset ℕ)
    (h : ι → ℕ) (x : Option ι) : ℚ :=
  ∏ j ∈ J, volume B (groups j) (coefficients h x j)

theorem pointwise {height : ι → ℕ} (hh : ∀ j ∈ J, Even (height j))
    (hp : p ∈ J.biUnion groups) (hu : u % p ∈ B p) :
    result J groups B height none u ≤ ∑ j ∈ J, result J groups B height (some j) u := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  have hnn (j : ι) (hj : j ∈ J) (x : Option ι) :
      0 ≤ sample B (groups j) (coefficients height x j) u := by
    rw [coefficients]
    split
    · exact sum_nonneg (fun A _ => gap_nonneg _ _ _)
    · exact sample_nonneg B _ _ (hh j hj)
  apply le_trans _ (single_le_sum (f := fun j => result J groups B height (some j) u)
    (fun j _ => prod_nonneg (fun k hk => hnn k hk _)) hi)
  unfold result
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ (fun j =>
    sample B (groups j) (coefficients height (some i) j) u) hi]
  have he :
      (∏ j ∈ J.erase i, sample B (groups j) (coefficients height (some i) j) u) =
       ∏ j ∈ J.erase i, sample B (groups j) (coefficients height none j) u := by
    apply prod_congr rfl
    intro j hj
    simp [coefficients, (mem_erase.mp hj).1.symm]
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun j hj => hnn j (mem_of_mem_erase hj) _))
  simpa [coefficients] using le_gap (hh i hi) hp hu

end GroupSieve


namespace GroupSieve

open Finset
variable {ι : Type*} [DecidableEq ι] {J : Finset ι} {groups : ι → Finset ℕ}
  {P : Finset ℕ} {B : ℕ → Finset ℕ} {height : ι → ℕ}

/-- An exact finite rational inequality, with no asymptotic error terms. -/
def Positive (J : Finset ι) (groups : ι → Finset ℕ) (height : ι → ℕ)
    (B : ℕ → Finset ℕ) (ell : ℕ) : Prop :=
  (∑ j ∈ J, (ell * main J groups B height (some j) + error J groups B height (some j))) <
    ell * main J groups B height none - error J groups B height none

instance : Decidable (Positive J groups height B ell) := by unfold Positive; infer_instance

theorem survivor (hp : ∀ p ∈ P, Nat.Prime p) (hr : ∀ p ∈ P, B p ⊆ range p)
    (he : J.biUnion groups = P) (hd : (J : Set ι).PairwiseDisjoint groups)
    (hh : ∀ j ∈ J, Even (height j)) (hb : Positive J groups height B ell) :
    ∃ u ∈ interval ell, ∀ q ∈ P, u % q ∉ B q := by
  have hs (j : ι) (hj : j ∈ J) : groups j ⊆ P := by
    rw [← he]
    exact fun q hq => mem_biUnion.mpr ⟨j,hj,hq⟩
  have hc (x : Option ι) :
      |(∑ u ∈ interval ell, result J groups B height x u) -
        ell * main J groups B height x| ≤ error J groups B height x :=
    (control_product ell hp hr hs hd (coefficients height x)).estimate
  by_contra h
  push Not at h
  have hpt (u : ℕ) (hu : u ∈ interval ell) :
      result J groups B height none u ≤ ∑ j ∈ J, result J groups B height (some j) u := by
    obtain ⟨q,hq,hbad⟩ := h u hu
    exact pointwise hh (he.symm ▸ hq) hbad
  have ht := sum_le_sum hpt
  rw [sum_comm (s := interval ell) (t := J)] at ht
  apply (not_le_of_gt hb)
  calc
    _ ≤ ∑ u ∈ interval ell, result J groups B height none u := by
      linarith only [(abs_le.mp (hc none)).1]
    _ ≤ _ := ht
    _ ≤ _ := sum_le_sum (fun j _ => by linarith only [(abs_le.mp (hc (some j))).2])

/-- The pair (G,h) records one group of primes and its even cutoff. -/
abbrev Split := Finset (Finset ℕ × ℕ)

def Partition (J : Split) (P : Finset ℕ) : Prop :=
  J.biUnion Prod.fst = P ∧
  (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint i.1 j.1) ∧ ∀ i ∈ J, i.2 % 2 = 0

instance {J : Split} : Decidable (Partition J P) := by unfold Partition; infer_instance

theorem Partition.survives {J : Split} {d : ℕ} {D : Template d}
    (h : Partition J (Residues.omitted M (max W D.cap)))
    (hc : Positive J Prod.fst Prod.snd (Residues.banned D T U M ell r W) ell) :
    (rejected D T U M ell r W).card < ell := by
  obtain ⟨he,hd,hh⟩ := h
  obtain ⟨u,hu,hive⟩ := survivor (B := Residues.banned D T U M ell r W)
    (fun _ hp => (Residues.mem_omitted.mp hp).2.1) (fun _ _ => Residues.banned_subset)
    he (fun i hi j hj hn => hd i hi j hj hn) (fun i hi => Nat.even_iff.mpr (hh i hi)) hc
  exact rejected_lt_iff.mpr ⟨u, mem_Ico.mp hu, Residues.survives_iff.mpr hive⟩

def Enough {d : ℕ} (F : Gate.Plan) (D : Template d) (J : Split) : Prop :=
  let M := 2 * F.oddPart D.entrance
  Partition J (Residues.omitted M (max F.W D.cap)) ∧
  ∀ r ∈ range M, Gate.Solution F.N r (F.assignments D.entrance) →
    Positive J Prod.fst Prod.snd (Residues.banned D F.right F.left M F.ell r F.W) F.ell

instance {d : ℕ} {F : Gate.Plan} {D : Template d} {J : Split} : Decidable (Enough F D J) := by
  unfold Enough
  dsimp only
  infer_instance

theorem Enough.sifted {d : ℕ} {F : Gate.Plan} {D : Template d} {J : Split} (h : Enough F D J) :
    F.Sifted D := fun r hr hsol => h.1.survives (h.2 r hr hsol)

theorem refute_grouped {d H : ℕ} {F : Gate.Plan} {D : Template d} {J : Split}
    (hs : F.Sound D H) (hd : D.Valid) (height : ∀ e ∈ D.block.edges, e.1 ≤ H)
    (h : Enough F D J) (hb : F.oddPart D.entrance * F.ell < 2 ^ (d+1)) : ¬ Frozen :=
  F.refute hs hd height h.sifted hb

end GroupSieve

def GroupedTerminal (b k₀ C : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ S : Segment, S.Fits b k →
    ∃ (ρ : ℕ) (F : Gate.Plan) (J : GroupSieve.Split), S.Matches b k ρ ∧
      F.oddPart S.input₁ * F.ell ≤ 2 ^ (C * cost k) ∧
      F.Sound (S.template b k ρ) (100 * (scale k)^2) ∧
      GroupSieve.Enough F (S.template b k ρ) J

theorem GroupedTerminal.gate (h : GroupedTerminal b k₀ C) : GateTerminal b k₀ C := by
  intro k hk S hs
  obtain ⟨ρ,F,J,hr,hcost,hf,hj⟩ := h k hk S hs
  exact ⟨ρ,F,hr,hcost,hf,hj.sifted⟩

theorem refute_of_extension_grouped (hk : 4 ≤ k₀) (hz : 239 ≤ cut b k₀)
    (he : Extension b k₀) (ht : GroupedTerminal b k₀ C) : ¬ Frozen :=
  refute_of_extension_gate hk hz he ht.gate
end GN06.Segments
