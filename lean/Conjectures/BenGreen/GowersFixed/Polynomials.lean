import Mathlib

-- SPDX-License-Identifier: Apache-2.0

/-!
Coefficient extraction on a line by linear combinations of values. The
coefficient vectors and the values may live in different vector spaces.
-/
noncomputable section
namespace BGFixed.Line
open Finset
open scoped Classical BigOperators

variable {K V W : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {N M k l j : ℕ}

lemma extract_weights {t : Fin N → K} (ht : Function.Injective t) (k : ℕ) :
    ∃ c : Fin N → K, ∀ r : ℕ, r < N →
      (∑ a, c a * t a ^ r) = if r = k then 1 else 0 := by
  let L : (Fin N → K) →ₗ[K] (Fin N → K) :=
    { toFun := fun c i => ∑ a, c a * t a ^ i.val
      map_add' := by intro c d; funext i; simp [add_mul,sum_add_distrib]
      map_smul' := by intro r c; funext i; simp [mul_sum,mul_assoc] }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ht
      (fun i => congrFun hv i)
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective hi (fun i => if i.val = k then 1 else 0)
  exact ⟨c,fun r hr => congrFun hc ⟨r,hr⟩⟩

def atCoeff [Zero V] (v : Fin M → V) (i : ℕ) : V := if h : i < M then v ⟨i,h⟩ else 0

def ev (a : K) : (Fin M → V) →ₗ[K] V :=
  ∑ r : Fin M, a ^ r.val • LinearMap.proj r

lemma ev_apply (a : K) (v : Fin M → V) : ev a v = ∑ r : Fin M, a ^ r.val • v r := by
  simp only [ev,LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]

variable {I : Type}

def value (S : Finset I) (w : I → ℕ) (A : I → (V →ₗ[K] W)) (a : K) :
    V →ₗ[K] W := ∑ i ∈ S, a^(w i) • A i

def out (S : Finset I) (w : I → ℕ) (A : I → (V →ₗ[K] W)) (v : Fin M → V)
    (l j : ℕ) : W :=
  ∑ i ∈ S, if w i ≤ j then A i (atCoeff v (l+(j-w i))) else 0

lemma one_index (A : V →ₗ[K] W) (v : Fin M → V)
    (hv : ∀ r : Fin M, r.val < l → v r = 0) {d : ℕ} (hl : l+j < M) :
    (∑ r : Fin M, (if d + r.val = l+j then (1:K) else 0) • A (v r)) =
      if d ≤ j then A (atCoeff v (l+(j-d))) else 0 := by
  by_cases h : d ≤ j
  · let r : Fin M := ⟨l+(j-d),by omega⟩
    rw [sum_eq_single r]
    · rw [ite_eq_left h,ite_eq_left (show d+r.val = l+j by unfold r; simp; omega),one_smul]
      simp [atCoeff,show l+(j-d) < M by omega,r]
    · intro b _ hb
      have hn : d+b.val ≠ l+j := by
        intro he
        exact hb (Fin.ext (by unfold r; simp; omega))
      simp [hn]
    · exact fun hn => False.elim (hn (mem_univ _))
  · rw [ite_eq_right h]
    refine sum_eq_zero fun r _ => ?_
    split
    · rw [hv r (by omega),map_zero,smul_zero]
    · rw [zero_smul]

lemma extract_value (S : Finset I) (w : I → ℕ) (A : I → (V →ₗ[K] W))
    {t c : Fin N → K}
    (hc : ∀ r : ℕ, r < N → (∑ a, c a * t a ^ r) = if r = l+j then 1 else 0)
    (hw : ∀ i ∈ S, w i + M ≤ N)
    (v : Fin M → V) (hv : ∀ r : Fin M, r.val < l → v r = 0) (hl : l+j < M) :
    (∑ a, c a • value S w A (t a) (ev (t a) v)) = out S w A v l j := by
  simp only [out,value,LinearMap.sum_apply,LinearMap.smul_apply]
  simp only [ev_apply,map_sum,map_smul,
    smul_sum,smul_smul,← pow_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  refine Eq.trans ?_ (one_index (A i) v hv (d := w i) hl)
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_smul,hc _ (by have := hw i hi; omega)]

end BGFixed.Line

end

/-!
Encoding the square-free coefficient by a single power of an indeterminate.
Give each variable a distinct prime and use the product of all the other
primes as its exponent. The exponent sum can then be attained only by
using every variable exactly once.
-/
noncomputable section
namespace BGFixed.Line
open Finset
open scoped Classical BigOperators

variable {ι : Type} [DecidableEq ι] {s A B : Finset ι}

structure Code (s : Finset ι) where
  w : ι → ℕ
  tag : ι → ℕ
  own : ∀ i ∈ s, ¬ tag i ∣ w i
  other : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → tag i ∣ w j

def codeBound (k : ℕ) := k * Nat.nth Nat.Prime k ^ k

def Code.wt (c : Code s) (I : Finset ι) := ∑ i ∈ I, c.w i

lemma code_exists (s : Finset ι) : ∃ c : Code s, c.wt s ≤ codeBound s.card := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let idn := fun i : ι => if h : i ∈ s then (e ⟨i,h⟩).val else 0
  let p := fun i => Nat.nth Nat.Prime (idn i)
  let w := fun i => ∏ j ∈ s.erase i, p j
  have hp (i) : (p i).Prime := Nat.prime_nth_prime _
  have hi : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have own (i) (h : i ∈ s) : ¬p i ∣ w i := by
    apply (hp i).prime.not_dvd_finsetProd
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rw [Nat.prime_dvd_prime_iff_eq (hp i) (hp j)]
    intro he
    have hv : idn i = idn j := hi.injective he
    simp only [idn,dite_eq_left h,dite_eq_left hj] at hv
    exact hne (congrArg Subtype.val (e.injective (Fin.ext hv))).symm
  have other (i) (h : i ∈ s) (j) (_ : j ∈ s) (hne : i ≠ j) : p i ∣ w j :=
    dvd_prod_of_mem p (mem_erase.mpr ⟨hne,h⟩)
  refine ⟨⟨w,p,own,other⟩,?_⟩
  let m := Nat.nth Nat.Prime s.card
  have hw (i) : w i ≤ m^s.card := by
    have hpi : ∀ j ∈ s.erase i, p j ≤ m := by
      intro j hj
      refine hi.monotone ?_
      simp only [idn,dite_eq_left (mem_erase.mp hj).2]
      exact (e _).isLt.le
    refine (prod_le_prod hpi).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ (Nat.prime_nth_prime _).one_lt.le
      (card_le_card (erase_subset _ _))
  change (∑ i ∈ s, w i) ≤ s.card * m^s.card
  simpa using sum_le_sum (s := s) (fun i _ => hw i)

namespace Code
variable (c : Code s)

omit [DecidableEq ι] in
@[simp] lemma empty : c.wt ∅ = 0 := sum_empty

omit [DecidableEq ι] in
lemma wt_mono (h : A ⊆ B) : c.wt A ≤ c.wt B := sum_le_sum_of_subset h

omit [DecidableEq ι] in
lemma wt_pos (h : A ⊆ s) (hn : A.Nonempty) : 0 < c.wt A := by
  apply sum_pos _ hn
  intro i hi
  exact Nat.pos_of_ne_zero fun hz => c.own i (h hi) (hz.symm ▸ dvd_zero _)

lemma wt_sub (h : A ⊆ B) : c.wt (B \ A) = c.wt B - c.wt A :=
  Nat.eq_sub_of_add_eq (sum_sdiff h)

lemma wt_strict (hb : B ⊆ s) (h : A ⊂ B) : c.wt A < c.wt B := by
  have hne := sdiff_nonempty.mpr h.2
  have hp := c.wt_pos (sdiff_subset.trans hb) hne
  rw [c.wt_sub h.1] at hp
  omega

lemma wt_union (A B : Finset ι) : c.wt (A ∪ B) = c.wt (A \ B) + c.wt B := by
  unfold wt
  rw [← sum_union (f := c.w) sdiff_disjoint, sdiff_union_self_eq_union]

omit [DecidableEq ι] in
lemma wt_divides (ha : A ⊆ s) {i : ι} (hi : i ∈ s) (hn : i ∉ A) :
    c.tag i ∣ c.wt A :=
  dvd_sum fun j hj => c.other i hi j (ha hj) fun he => hn (he ▸ hj)

lemma wt_separates (ha : A ⊆ s) {i : ι} (hi : i ∈ A) : ¬c.tag i ∣ c.wt A := by
  have h := c.wt_divides ((erase_subset i A).trans ha) (ha hi) (notMem_erase i A)
  intro he
  unfold wt at he h
  rw [← add_sum_erase A c.w hi] at he
  exact c.own i (ha hi) ((Nat.dvd_add_left h).mp he)

lemma lower_step {j : ℕ} (ha : A ⊆ s) (hb : B ⊆ s)
    (hj : ∀ i ∈ A, ¬c.tag i ∣ j) (hw : c.wt B ≤ j) :
    ∀ i ∈ A \ B, ¬c.tag i ∣ (j - c.wt B) := by
  intro i hi h
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  apply hj i hia
  have hd := dvd_add h (c.wt_divides hb (ha hia) hib)
  rwa [Nat.sub_add_cancel hw] at hd

end Code
end BGFixed.Line

end

/-! Which coefficients can be nonzero after the first nonzero input. -/
noncomputable section
namespace BGFixed.Line
open Finset
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s : Finset ι}

abbrev Pencil (ι K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] := Finset ι → (V →ₗ[K] W)

def read (c : Code s) (A : Pencil ι K V W) (g : ℕ → V) (j : ℕ) : W :=
  ∑ I ∈ s.powerset, if c.wt I ≤ j then A I (g (j-c.wt I)) else 0

def square (A : Pencil ι K V W) (v : Finset ι → V) (B : Finset ι) : W :=
  ∑ I ∈ B.powerset, A I (v (B \ I))

def tailSum (A : Pencil ι K V W) (v : Finset ι → V) (B : Finset ι) : W :=
  ∑ I ∈ (B.powerset.erase ∅), A I (v (B \ I))

lemma square_eq (A : Pencil ι K V W) (v : Finset ι → V) (B : Finset ι) :
    square A v B = A ∅ (v B) + tailSum A v B := by
  unfold square tailSum
  rw [← add_sum_erase _ _ (show ∅ ∈ B.powerset by simp),sdiff_empty]

structure Window (c : Code s) (L : Pencil ι K V W) (S : W →ₗ[K] V) (g : ℕ → V) : Prop where
  vanish : ∀ j, j ≤ c.wt s → read c L g j = 0
  image : ∀ j, 0 < j → j ≤ c.wt s → S (L ∅ (g j)) = g j

variable {c : Code s} {L : Pencil ι K V W} {S : W →ₗ[K] V} {g : ℕ → V}

namespace Window
variable (h : Window c L S g)
include h

omit [DecidableEq ι] in
lemma lower {j : ℕ} (hj : j ≤ c.wt s) (hn : g j ≠ 0) (B : Finset ι) (hb : B ⊆ s)
    (hd : ∀ i ∈ B, ¬c.tag i ∣ j) : c.wt B ≤ j := by
  classical
  induction j using Nat.strong_induction_on generalizing B with
  | ind j ih =>
    by_cases hj0 : j = 0
    · subst j
      have he : B = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => hd i hi (dvd_zero _)
      simp [he]
    by_contra! hl
    have hz := h.vanish j hj
    unfold read at hz
    rw [← add_sum_erase _ _ (show ∅ ∈ s.powerset by simp)] at hz
    have ht : (∑ I ∈ s.powerset.erase ∅, if c.wt I ≤ j then L I (g (j-c.wt I)) else 0) = 0 := by
      refine sum_eq_zero fun I hI => ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp hI
      have hIs := mem_powerset.mp hm
      split
      next hi =>
        have hpos := c.wt_pos hIs (nonempty_iff_ne_empty.mpr hne)
        have hg : g (j-c.wt I) = 0 := by
          by_contra hg
          have hh := ih (j-c.wt I) (by omega) (by omega) hg (B \ I)
            (sdiff_subset.trans hb) (c.lower_step hb hIs hd hi)
          have hu := c.wt_mono (subset_union_left (s₁ := B) (s₂ := I))
          rw [c.wt_union] at hu
          omega
        rw [hg,map_zero]
      next => rfl
    rw [ht,add_zero,Code.empty,ite_eq_left (Nat.zero_le _),Nat.sub_zero] at hz
    have hi := h.image j (Nat.pos_of_ne_zero hj0) hj
    rw [hz,map_zero] at hi
    exact hn hi.symm

lemma square_read (A : Pencil ι K V U) (B : Finset ι) (hb : B ⊆ s) :
    read c A g (c.wt B) = square A (fun I => g (c.wt I)) B := by
  unfold read square
  refine Eq.trans (sum_subset (s₁ := B.powerset) (s₂ := s.powerset)
    (f := fun I => if c.wt I ≤ c.wt B then A I (g (c.wt B - c.wt I)) else 0)
    (powerset_mono.mpr hb) ?_).symm (sum_congr rfl ?_)
  · intro I hi hn
    have hIs := mem_powerset.mp hi
    split
    next hw =>
      have hz : g (c.wt B - c.wt I) = 0 := by
        by_contra hg
        have hbs := c.wt_mono hb
        have hl := h.lower (j := c.wt B - c.wt I) (by omega) hg (B \ I)
          (sdiff_subset.trans hb) (c.lower_step hb hIs (fun _ => c.wt_separates hb) hw)
        have hlt := c.wt_strict (union_subset hb hIs) (show B ⊂ B ∪ I from
          ⟨subset_union_left,fun hu => hn (mem_powerset.mpr (subset_union_right.trans hu))⟩)
        rw [c.wt_union] at hlt
        omega
      rw [hz,map_zero]
    next => rfl
  · intro I hi
    simp only [ite_eq_left (c.wt_mono (mem_powerset.mp hi)),c.wt_sub (mem_powerset.mp hi)]

lemma coeff (A : Pencil ι K V U) (x : Finset ι → V)
    (h₀ : x ∅ = g 0) (hrec : ∀ B : Finset ι, B ⊆ s → B.Nonempty →
      x B = -S (tailSum L x B)) :
    read c A g (c.wt s) = square A x s := by
  have he (B : Finset ι) (hb : B ⊆ s) : g (c.wt B) = x B := by
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      by_cases hne : B.Nonempty
      · have hz := h.vanish _ (c.wt_mono hb)
        rw [h.square_read L B hb,square_eq] at hz
        have heq := congrArg S (eq_neg_of_add_eq_zero_left hz)
        rw [h.image _ (c.wt_pos hb hne) (c.wt_mono hb),map_neg] at heq
        rw [heq,hrec B hb hne]
        congr 2
        refine sum_congr rfl fun I hi => ?_
        obtain ⟨hne',hI⟩ := mem_erase.mp hi
        exact congrArg (L I) (ih _ (sdiff_ssubset (mem_powerset.mp hI)
          (nonempty_iff_ne_empty.mpr hne')) (sdiff_subset.trans hb))
      · rw [not_nonempty_iff_eq_empty.mp hne, Code.empty,h₀]
  rw [h.square_read A s Subset.rfl]
  exact sum_congr rfl fun I _ => congrArg (A I) (he _ sdiff_subset)

end Window
end BGFixed.Line

end

/-!
An output coefficient belongs to the sum of the output spaces at the
sample points if it is witnessed by a polynomial solution with the
prescribed initial coefficients.
-/
noncomputable section
namespace BGFixed.Line
open Finset
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s : Finset ι} {M N l : ℕ}

def attainable (A : Fin N → (V →ₗ[K] W)) (B : Fin N → (V →ₗ[K] U)) :
    Submodule K U :=
  { carrier := {z | ∃ v : Fin N → V, (∀ i, A i (v i) = 0) ∧ ∑ i, B i (v i) = z},
    zero_mem' := ⟨0,by simp,by simp⟩, add_mem' := by
      rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
      exact ⟨v+w,fun i => by simp [hv,hw],by simp [sum_add_distrib]⟩,
    smul_mem' := by
      rintro a _ ⟨v,hv,rfl⟩
      exact ⟨a • v,fun i => by simp [hv],by simp [smul_sum]⟩ }

def sample (c : Code s) (L : Pencil ι K V W) (t : Fin N → K) (i : Fin N) :=
  value s.powerset c.wt L (t i)

variable {c : Code s} {L : Pencil ι K V W} {H : Pencil ι K V U}
  {S : W →ₗ[K] V} {t : Fin N → K} {v : Fin M → V}

omit [DecidableEq ι] in
lemma read_zero (c : Code s) (L : Pencil ι K V W) (g : ℕ → V) :
    read c L g 0 = L ∅ (g 0) := by
  unfold read
  rw [sum_eq_single ∅]
  · simp
  · intro I hI hn
    exact ite_eq_right (not_le.mpr (c.wt_pos (mem_powerset.mp hI)
      (nonempty_iff_ne_empty.mpr hn)))
  · simp

def windowSeq (v : Fin M → V) (l : ℕ) : ℕ → V := fun j => atCoeff v (l+j)

omit [DecidableEq ι] in
lemma read_extract (ht : Function.Injective t) (hn : c.wt s + M ≤ N)
    (hv : ∀ r : Fin M, r.val < l → v r = 0) (hl : l+c.wt s < M)
    (A : Pencil ι K V W) {j : ℕ} (hj : j ≤ c.wt s) :
    ∃ a : Fin N → K, (∑ i, a i • sample c A t i (ev (t i) v)) =
      read c A (windowSeq v l) j := by
  obtain ⟨a,ha⟩ := extract_weights ht (l+j)
  exact ⟨a, extract_value _ c.wt A ha
    (fun _ hi => le_trans (Nat.add_le_add_right (c.wt_mono (mem_powerset.mp hi)) _) hn)
    v hv (by omega)⟩

omit [DecidableEq ι] in
lemma zero_window (ht : Function.Injective t) (hn : c.wt s + M ≤ N)
    (hv : ∀ r : Fin M, r.val < l → v r = 0) (hl : l+c.wt s < M)
    (hL : ∀ i, sample c L t i (ev (t i) v) = 0) :
    ∀ j, j ≤ c.wt s → read c L (windowSeq v l) j = 0 := by
  intro j hj
  obtain ⟨a,ha⟩ := read_extract ht hn hv hl L hj
  rw [← ha]
  simp [hL]

lemma attainable_of_window (ht : Function.Injective t) (hn : c.wt s + M ≤ N)
    (hv : ∀ r : Fin M, r.val < l → v r = 0) (hl : l+c.wt s < M)
    (hL : ∀ i, sample c L t i (ev (t i) v) = 0)
    (him : ∀ j, 0 < j → j ≤ c.wt s →
      S (L ∅ (windowSeq v l j)) = windowSeq v l j)
    (x : Finset ι → V) (h₀ : x ∅ = windowSeq v l 0)
    (hrec : ∀ B : Finset ι, B ⊆ s → B.Nonempty → x B = -S (tailSum L x B)) :
    square H x s ∈ attainable (sample c L t) (sample c H t) := by
  have hw : Window c L S (windowSeq v l) := ⟨zero_window ht hn hv hl hL,him⟩
  obtain ⟨a,ha⟩ := read_extract ht hn hv hl H le_rfl
  refine ⟨fun i => a i • ev (t i) v,fun i => by simp [hL],?_⟩
  simp only [map_smul,ha,hw.coeff H x h₀ hrec]

end BGFixed.Line

end

/-! Polynomial coefficients with progressively constrained gaps. -/
noncomputable section
namespace BGFixed.Line
open Finset
open scoped Classical BigOperators

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {m D : ℕ}

def block (i : Fin (m*(D+1))) : Fin m :=
  ⟨i.val/(D+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr i.isLt⟩

lemma block_end (i : Fin (m*(D+1))) (h : i.val % (D+1) = 0) : i.val + D < m*(D+1) := by
  have he := Nat.mod_add_div i.val (D+1)
  rw [h,zero_add,Nat.mul_comm] at he
  have h' := Nat.mul_le_mul_right (D+1) (show i.val/(D+1)+1 ≤ m from (block i).isLt)
  rw [add_mul, one_mul, he] at h'
  omega

lemma gap_mod {i j : ℕ} (hi : i % (D+1) = 0) (hj : 0 < j) (hj' : j ≤ D) :
    (i+j) % (D+1) ≠ 0 := by
  rw [Nat.add_mod,hi,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : j < D+1)]
  exact hj.ne'

def padded (C : Submodule K V) (i : Fin (m*(D+1))) (y : Fin m → C) : V :=
  if i.val % (D+1) = 0 then (y (block i)).val else 0

lemma padded_mem (C : Submodule K V) (i : Fin (m*(D+1))) (y : Fin m → C) :
    padded C i y ∈ C := by
  unfold padded
  split
  · exact Subtype.property _
  · exact C.zero_mem

lemma padded_inj {C : Submodule K V} {y : Fin m → C}
    (h : ∀ i : Fin (m*(D+1)), padded C i y = 0) : y = 0 := by
  funext b
  let i : Fin (m*(D+1)) := ⟨b.val*(D+1), Nat.mul_lt_mul_of_pos_right b.isLt (by omega)⟩
  have hb : block i = b := Fin.ext (Nat.mul_div_cancel _ (by omega))
  have hi : i.val % (D+1) = 0 := Nat.mul_mod_left _ _
  have hv := h i
  rw [padded,ite_eq_left hi,hb] at hv
  exact Subtype.ext hv

def coeffs (m D : ℕ) (R : V →ₗ[K] W) (S : W →ₗ[K] V) (C : Submodule K V) :
    ((Fin (m*(D+1)) → LinearMap.range R) × (Fin m → C)) →ₗ[K] (Fin (m*(D+1)) → V) where
  toFun := fun a i => padded C i a.2 + S (a.1 i)
  map_add' := by
    intro a b
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add,map_add,padded]
    split <;> abel
  map_smul' := by
    intro r a
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,map_smul,padded,
      RingHom.id_apply,smul_add]
    split <;> simp

lemma section_exists (R : V →ₗ[K] W) :
    ∃ S : W →ₗ[K] V, ∀ w ∈ LinearMap.range R, R (S w) = w := by
  obtain ⟨f,hf⟩ := R.rangeRestrict.exists_rightInverse_of_surjective (R.range_rangeRestrict)
  obtain ⟨S,hS⟩ := f.exists_extend
  refine ⟨S,fun w hw => ?_⟩
  have he : S w = f ⟨w,hw⟩ := LinearMap.congr_fun hS ⟨w,hw⟩
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hf ⟨w,hw⟩)

variable {R : V →ₗ[K] W} {S : W →ₗ[K] V} {C : Submodule K V}

lemma coeffs_init (hS : ∀ w ∈ LinearMap.range R, R (S w) = w)
    (a : (Fin (m*(D+1)) → LinearMap.range R) × (Fin m → C))
    (i : Fin (m*(D+1))) (he : R (coeffs m D R S C a i) = 0) :
    coeffs m D R S C a i = padded C i a.2 - S (R (padded C i a.2)) := by
  change R (padded C i a.2 + S (a.1 i)) = 0 at he
  rw [map_add,hS _ (a.1 i).property] at he
  change padded C i a.2 + S (a.1 i) = _
  rw [eq_neg_of_add_eq_zero_right he,map_neg,sub_eq_add_neg]

lemma coeffs_next (hS : ∀ w ∈ LinearMap.range R, R (S w) = w)
    (a : (Fin (m*(D+1)) → LinearMap.range R) × (Fin m → C))
    (i : Fin (m*(D+1))) (hi : i.val % (D+1) = 0)
    (j : ℕ) (hj : 0 < j) (hj' : j ≤ D) :
    let v := windowSeq (coeffs m D R S C a) i.val j
    S (R v) = v := by
  let b : Fin (m*(D+1)) := ⟨i.val+j,by have := block_end i hi; omega⟩
  have hv : windowSeq (coeffs m D R S C a) i.val j = S (a.1 b) := by
    have hb : b.val % (D+1) ≠ 0 := gap_mod hi hj hj'
    rw [windowSeq,atCoeff,dite_eq_left b.isLt]
    change padded C b a.2 + S (a.1 b) = _
    rw [padded,ite_eq_right hb,zero_add]
  dsimp only
  rw [hv,hS _ (a.1 b).property]

end BGFixed.Line

end

/-! Sparse polynomial solutions over a complement of the attainable inputs vanish. -/
noncomputable section
namespace BGFixed.Line
open Finset Module
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s : Finset ι} {M N m : ℕ}
  {c : Code s} {L : Pencil ι K V W} {H : Pencil ι K V U}
  {S : W →ₗ[K] V} {t : Fin N → K} {A : V →ₗ[K] U} {C : Submodule K V}

omit [DecidableEq ι] in
lemma lead_zero (ht : Function.Injective t) (hn : c.wt s + M ≤ N) {v : Fin M → V}
    (i : Fin M) (hv : ∀ r : Fin M, r.val < i.val → v r = 0)
    (hL : ∀ j, sample c L t j (ev (t j) v) = 0) : L ∅ (v i) = 0 := by
  obtain ⟨a,ha⟩ := extract_weights ht (i.val+0)
  have he : (∑ j, a j • sample c L t j (ev (t j) v)) =
      read c L (windowSeq v i.val) 0 :=
    extract_value _ c.wt L ha
      (fun _ hi => le_trans (Nat.add_le_add_right (c.wt_mono (mem_powerset.mp hi)) _) hn)
      v hv i.isLt
  rw [read_zero] at he
  simpa [hL,windowSeq,atCoeff,i.isLt] using he.symm

lemma determined (ht : Function.Injective t) (hn : c.wt s + m*(c.wt s+1) ≤ N)
    (hS : ∀ w ∈ LinearMap.range (L ∅), L ∅ (S w) = w)
    (x : V → Finset ι → V) (h₀ : ∀ y, x y ∅ = y - S (L ∅ y))
    (hrec : ∀ y B, B ⊆ s → B.Nonempty → x y B = -S (tailSum L (x y) B))
    (hA : ∀ y, A y = square H (x y) s)
    (hC : Disjoint ((attainable (sample c L t) (sample c H t)).comap A) C)
    (a : (Fin (m*(c.wt s+1)) → LinearMap.range (L ∅)) × (Fin m → C))
    (hL : ∀ j, sample c L t j (ev (t j) (coeffs m (c.wt s) (L ∅) S C a)) = 0) :
    a = 0 := by
  let v := coeffs m (c.wt s) (L ∅) S C a
  have hc : ∀ k : ℕ, ∀ i, i.val < k → v i = 0 ∧ padded C i a.2 = 0 := by
    intro k
    induction k with
    | zero => exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
    | succ k ih =>
      intro i hi
      have hb : ∀ r : Fin (m*(c.wt s+1)), r.val < i.val → v r = 0 :=
        fun r hr => (ih r (by omega)).1
      have hv : v i = padded C i a.2 - S (L ∅ (padded C i a.2)) :=
        coeffs_init hS a i (lead_zero ht hn i hb hL)
      have hz : padded C i a.2 = 0 := by
        by_cases h : i.val % (c.wt s+1) = 0
        · let d := padded C i a.2
          have hz₀ : x d ∅ = windowSeq v i.val 0 := by
            change x d ∅ = atCoeff v i.val
            rw [atCoeff,dite_eq_left i.isLt,h₀]
            exact hv.symm
          exact Submodule.disjoint_def.mp hC.symm _ (padded_mem C i a.2) (by
            change A d ∈ attainable (sample c L t) (sample c H t)
            rw [hA]
            exact attainable_of_window ht hn hb (block_end i h) hL
              (coeffs_next hS a i h) (x d) hz₀ (hrec d))
        · exact ite_eq_right h
      exact ⟨by rw [hv,hz,map_zero,map_zero,sub_zero],hz⟩
  have hc' := fun i : Fin (m*(c.wt s+1)) => hc _ i i.isLt
  refine Prod.ext ?_ (padded_inj fun i => (hc' i).2)
  funext i
  have he := (hc' i).1
  change padded C i a.2 + S (a.1 i) = 0 at he
  rw [(hc' i).2,zero_add] at he
  apply Subtype.ext
  change (a.1 i).val = 0
  rw [← hS _ (a.1 i).property,he,map_zero]

end BGFixed.Line

end
