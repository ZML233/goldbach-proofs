import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Amplification
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Connect the dyadic segments to the finite terminal certificates.
All congruences under translation use the old odd modulus. The initial
and reflected residues need not be in any particular integer interval
until the final CRT representative is chosen.
-/

namespace GN06.Segments

open GN06.Obstruction GN06.Centers

variable {b k k₀ C a p q r ρ Q M ell u W : ℕ} {S : Segment} {T U : Tree}

theorem cut_le_scale (b k : ℕ) : cut b k ≤ scale k := by
  calc
    cut b k ≤ cost k := Nat.div_le_self _ _
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k+k) := (Nat.pow_add ..).symm
    _ ≤ scale k := Nat.pow_le_pow_right (by decide) (by omega : k+k ≤ 4*k)

/-- A small prime dividing the product is one of the listed primes. -/
theorem prime_in_product {ι : Type*} {I : Finset ι} {f : ι → ℕ}
    (hf : ∀ i ∈ I, (f i).Prime) (hq : q.Prime) (hd : q ∣ ∏ i ∈ I, f i) :
    ∃ i ∈ I, f i = q := by
  by_contra hn
  have hc : q.Coprime (∏ i ∈ I, f i) :=
    Nat.Coprime.prod_right (fun i hi => (Nat.coprime_primes hq (hf i hi)).mpr
      (fun h => hn ⟨i, hi, h.symm⟩))
  exact (hq.coprime_iff_not_dvd.mp hc) hd

namespace Segment

def oddSet (S : Segment) (b k : ℕ) : Finset ℕ := (S.used (cut b k)).erase 2

def Matches (S : Segment) (b k ρ : ℕ) : Prop :=
  ∀ q ∈ S.oddSet b k, ρ % q = S.value q % q

def template (S : Segment) (b k ρ : ℕ) : Template S.length where
  block := S.block
  entrance := S.input₁
  modulus := modulus (S.oddSet b k)
  residue := ρ
  cut := cut b k
  cap := 2 * scale k
  high := S.protect (cut b k)

instance : Decidable (S.Matches b k ρ) := by unfold Matches; infer_instance

theorem Fits.odd_primes (h : S.Fits b k) :
    ∀ q ∈ S.oddSet b k, q.Prime :=
  fun _ hq => h.primes _ (Finset.mem_of_mem_erase hq)

theorem Fits.odd_crt (h : S.Fits b k) :
    ∃ ρ < modulus (S.oddSet b k), S.Matches b k ρ :=
  crt_residue h.odd_primes S.value

theorem Fits.odd_dvd_iff (h : S.Fits b k) (hq : q.Prime) :
    q ∣ modulus (S.oddSet b k) ↔ q ∈ S.oddSet b k := by
  constructor
  · intro hd
    obtain ⟨i, hi, rfl⟩ := prime_in_product (f := id) h.odd_primes hq hd
    exact hi
  · exact fun hi => Finset.dvd_prod_of_mem (fun a => a) hi

theorem small_odd_mem (S : Segment) (hp : p.Prime) (hp2 : p ≠ 2) (hl : p ≤ cut b k) :
    p ∈ S.oddSet b k :=
  Finset.mem_erase.mpr ⟨hp2, Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)⟩

theorem Fits.inside (h : S.Fits b k) (hr : S.Matches b k ρ)
    (he : (a,p) ∈ S.block.edges) : Inside (modulus (S.oddSet b k)) ρ a p := by
  have hh := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hedges,_⟩ := hh
  obtain ⟨hp, h3, hpa, _, hsmall⟩ : S.source b k a p := hedges (a,p) he
  have hm : p ∈ S.oddSet b k := by
    by_cases hl : p ≤ cut b k
    · exact S.small_odd_mem hp (by omega) hl
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a,p), Finset.mem_filter.mpr ⟨he, Nat.lt_of_not_ge hl⟩, rfl⟩)⟩
  refine ⟨hp, (h.odd_dvd_iff hp).mpr hm,
    (dvd_of_residue (Nat.add_mod_eq_add_mod_right a (hr p hm)) (dvd_refl _)).mpr hpa, ?_⟩
  intro q hq hqp hqd hqa
  have hqm := (h.odd_dvd_iff hqp).mp hqd
  exact hsmall q hq (Finset.mem_of_mem_erase hqm)
    ((dvd_of_residue (Nat.add_mod_eq_add_mod_right a (hr q hqm)) (dvd_refl _)).mp hqa)

theorem Fits.asTemplate (h : S.Fits b k) (hr : S.Matches b k ρ) :
    (S.template b k ρ).Valid := by
  obtain ⟨hc, he, hb⟩ := h.entry
  have hh := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hedges,hsize,_⟩ := hh
  refine ⟨hc, he, hb, ?_, ?_⟩
  · intro q hq hqp hq2
    exact (h.odd_dvd_iff hqp).mpr (S.small_odd_mem hqp hq2
      (Nat.le_of_lt_succ (Finset.mem_range.mp hq)))
  · rintro ⟨a,p⟩ ha
    have hv : a % 2 = 0 := (hsize (a,p) ha).2.1
    have hp : S.source b k a p := hedges (a,p) ha
    refine ⟨hv, h.inside hr ha, ?_, ?_⟩
    · change p ≤ 2 * scale k
      have ht := cut_le_scale b k
      rcases hp.2.2.2.1 with h' | h' <;> omega
    · intro hhigh
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(a,p), Finset.mem_filter.mpr ⟨ha, hhigh⟩, rfl⟩)

theorem Fits.hasTemplate (h : S.Fits b k) :
    ∃ ρ < modulus (S.oddSet b k), S.Matches b k ρ ∧ (S.template b k ρ).Valid := by
  obtain ⟨ρ, hρ, hr⟩ := h.odd_crt
  exact ⟨ρ, hρ, hr, h.asTemplate hr⟩

end Segment

/-- The remaining finite terminal obligation can be stated using the
two sparse exclusion counts. No full traversal of the old segment is
required for each proposed multiplier. -/
def SparseTerminal (b k₀ C : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ S : Segment, S.Fits b k →
    ∃ (ρ Q ell r W : ℕ) (T U : Tree),
      S.Matches b k ρ ∧ Q * ell ≤ 2 ^ (C * cost k) ∧ Frame (2*Q) ell r ∧
      T.Placed (S.template b k ρ) (2*Q) ell r W ∧
      U.Placed (S.template b k ρ) (2*Q) ell (2*Q-r) W ∧
      (rejected (S.template b k ρ) T U (2*Q) ell r W).card < ell

theorem SparseTerminal.terminal (ht : SparseTerminal b k₀ C) : Terminal b k₀ C := by
  intro k hk S h
  obtain ⟨ρ, Q, ell, r, W, T, U, hr, hsize, hf, hT, hU, hs⟩ := ht k hk S h
  obtain ⟨u, hu, hgood⟩ := rejected_lt_iff.mp hs
  have hd := h.asTemplate hr
  exact ⟨Q, ell, r, u, T, U, hsize, hf, hu.1, hu.2,
    hT.fixed hd hf.2.2.2.1, hU.fixed hd (hf.side_odd (inc := false)),
    hgood.pass hd hf hu hT hU⟩

theorem refute_of_extension_sparse (hk : 4 ≤ k₀) (hz : 239 ≤ cut b k₀)
    (he : Extension b k₀) (ht : SparseTerminal b k₀ C) : ¬ Frozen :=
  refute_of_extension_terminal hk hz he ht.terminal

/-! The final CRT construction. N is the auxiliary odd factor on
which the starting coordinate vanishes. Each new label is recorded
together with its signed source. -/

namespace Gate

abbrev Tag := ℤ × ℕ

def tags (T : Tree) (c : ℕ) (inc : Bool) : Finset Tag :=
  (T.bridge c).edges.image (fun e => (signed inc e.1, e.2))

def record (T U : Tree) (c : ℕ) : Finset Tag := tags T c true ∪ tags U c false

def oddProduct (N : ℕ) (J : Finset Tag) : ℕ := N * ∏ e ∈ J, e.2

def Compatible (N cap W : ℕ) (J : Finset Tag) : Prop :=
  N % 2 = 1 ∧ 3 ∣ N ∧
  ∀ e ∈ J, e.2.Prime ∧ 3 ≤ e.2 ∧ cap < e.2 ∧ e.2 ≤ W ∧ ¬ e.2 ∣ N ∧
    (∀ q ∈ Finset.range e.2, q.Prime → q ∣ N → ¬ (q : ℤ) ∣ e.1) ∧
    ∀ f ∈ J, f ≠ e → e.2 ≠ f.2 ∧ ¬ (e.2 : ℤ) ∣ e.1 - f.1

def Solution (N r : ℕ) (J : Finset Tag) : Prop :=
  r < 2 * oddProduct N J ∧ r % 2 = 1 ∧ N ∣ r ∧
    ∀ e ∈ J, (e.2 : ℤ) ∣ (r : ℤ) + e.1

variable {N cap : ℕ} {J : Finset Tag} {inc : Bool}

instance : Decidable (Compatible N cap W J) := by unfold Compatible; infer_instance
instance : Decidable (Solution N r J) := by unfold Solution; infer_instance

private def residue (e : Tag) : ℕ := ((-e.1) % (e.2 : ℤ)).toNat

private theorem tag_dvd {e : Tag} (hp : e.2.Prime) (hr : r ≡ residue e [MOD e.2]) :
    (e.2 : ℤ) ∣ (r : ℤ) + e.1 := by
  have hn : (e.2 : ℤ) ≠ 0 := by have := hp.ne_zero; omega
  have h := congrArg (fun t : ℕ => (t : ℤ)) (show r % e.2 = residue e % e.2 from hr)
  dsimp only [residue] at h
  rw [Int.natCast_mod, Int.natCast_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ hn),
    Int.emod_emod] at h
  rw [Int.dvd_iff_emod_eq_zero, Int.add_emod, h, ← Int.add_emod, neg_add_cancel, Int.zero_emod]

theorem Compatible.solve (h : Compatible N cap W J) : ∃ r, Solution N r J := by
  have h0 (e : Tag) (he : e ∈ J) := (h.2.2 e he).1.ne_zero
  have hco : Set.Pairwise (J : Set Tag) (Function.onFun Nat.Coprime Prod.snd) := by
    intro e he f hf hne
    exact (Nat.coprime_primes (h.2.2 e he).1 (h.2.2 f hf).1).mpr
      (((h.2.2 e he).2.2.2.2.2.2 f hf hne.symm).1)
  let v := Nat.chineseRemainderOfFinset residue Prod.snd J h0 hco
  have hc : Nat.Coprime (2*N) (∏ e ∈ J, e.2) := by
    apply Nat.Coprime.prod_right
    intro e he
    obtain ⟨hp, h3, _, _, hn, _⟩ := h.2.2 e he
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_left
      (hp.coprime_iff_not_dvd.mpr hn).symm
  let t := Nat.chineseRemainder hc N v.val
  have hn : 2*N ≠ 0 := by have := h.1; omega
  have hv : (∏ e ∈ J, e.2) ≠ 0 :=
    Finset.prod_induction Prod.snd (fun n : ℕ => n ≠ 0)
      (fun _ _ ha hb => Nat.mul_ne_zero ha hb) (by decide) h0
  have hr : t.val < 2 * oddProduct N J := by
    rw [oddProduct, ← Nat.mul_assoc]
    exact Nat.chineseRemainder_lt_mul hc N v.val hn hv
  have hr2 : t.val % 2 = N % 2 := t.property.1.of_dvd (Nat.dvd_mul_right 2 N)
  refine ⟨t.val, hr, hr2.trans h.1, (t.property.1.dvd_iff
    (Nat.dvd_mul_left N 2)).mpr (dvd_refl N), ?_⟩
  intro e he
  have hd : e.2 ∣ ∏ f ∈ J, f.2 := Finset.dvd_prod_of_mem Prod.snd he
  exact tag_dvd (h.2.2 e he).1 ((t.property.2.of_dvd hd).trans (v.property e he))

theorem base_dvd (N : ℕ) (J : Finset Tag) : N ∣ 2 * oddProduct N J :=
  (Nat.dvd_mul_right N _).trans (Nat.dvd_mul_left _ 2)

theorem Compatible.classify (h : Compatible N cap W J) (hp : p.Prime)
    (hd : p ∣ 2 * oddProduct N J) : p = 2 ∨ p ∣ N ∨ ∃ e ∈ J, e.2 = p := by
  rcases hp.dvd_mul.mp hd with hh | hh
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  · exact .inr ((hp.dvd_mul.mp hh).imp_right
      (prime_in_product (f := Prod.snd) (fun e he => (h.2.2 e he).1) hp))

theorem Compatible.frame (h : Compatible N cap W J) (hs : Solution N r J)
    (hsize : 2048 ≤ oddProduct N J * ell) : Frame (2 * oddProduct N J) ell r := by
  exact ⟨Nat.dvd_mul_right 2 _, h.2.1.trans (base_dvd N J), hs.1, hs.2.1,
    h.2.1.trans hs.2.2.1, by rw [Nat.mul_assoc]; omega⟩

theorem Compatible.inside (h : Compatible N cap W J) (hs : Solution N r J)
    (he : (signed inc a, p) ∈ J) (ha : a % 2 = 0) :
    p ≤ W ∧ Inside (2 * oddProduct N J) (side inc (2 * oddProduct N J) r) a p := by
  obtain ⟨hp, _, _, hw, _, hunit, _⟩ := h.2.2 (signed inc a, p) he
  have hd : p ∣ ∏ e ∈ J, e.2 := Finset.dvd_prod_of_mem Prod.snd he
  have hm : p ∣ 2 * oddProduct N J :=
    hd.trans ((Nat.dvd_mul_left _ N).trans (Nat.dvd_mul_left _ 2))
  refine ⟨hw, (inside_signed_iff hs.1.le).mpr ⟨hp, hm, hs.2.2.2 _ he, ?_⟩⟩
  intro q hq hqp hqM hqa
  rcases h.classify hqp hqM with hq2 | hqN | ⟨e, hem, heq⟩
  · subst q
    have h2 := (signed_dvd_iff hs.1.le hqM).mpr hqa
    have := hs.1
    have := hs.2.1
    unfold side at h2
    split at h2 <;> omega
  · have hd' := Int.dvd_sub hqa (Int.natCast_dvd_natCast.mpr (hqN.trans hs.2.2.1))
    apply hunit q hq hqp hqN
    simpa using hd'
  · subst q
    have hne : (signed inc a,p) ≠ e := by
      intro he'
      subst e
      exact (Nat.lt_irrefl _) (Finset.mem_range.mp hq)
    have hbad := ((h.2.2 e hem).2.2.2.2.2.2 _ he hne).2
    apply hbad
    simpa using Int.dvd_sub (hs.2.2.2 _ hem) hqa

end Gate


namespace Gate

variable {N A H : ℕ} {J : Finset Tag} {inc : Bool} {D : Template b}

theorem Solution.dvd_side (hs : Solution N r J) :
    N ∣ side inc (2 * oddProduct N J) r := by
  unfold side
  split
  · exact hs.2.2.1
  · exact Nat.dvd_sub (base_dvd N J) hs.2.2.1

/-- The translation is fixed before r is known. Extra exclusions only
use new primes of N below the old cap. -/
def Shift (D : Template b) (N A : ℕ) : Prop :=
  A % 2 = 0 ∧ A % D.modulus = D.residue % D.modulus ∧
    ∀ a ∈ D.high, ∀ q ∈ Finset.range D.cap, q.Prime → q ≠ 2 →
      q ∣ N → ¬ q ∣ D.modulus → ¬ q ∣ A + a

instance : Decidable (Shift D N A) := by unfold Shift; infer_instance

theorem Shift.moved (h : Shift D N A) (hd : D.modulus ∣ N)
    (hj : Compatible N D.cap W J) (hs : Solution N r J) :
    D.Moved (2 * oddProduct N J) (side inc (2 * oddProduct N J) r) A := by
  have hn : N ∣ side inc (2 * oddProduct N J) r := hs.dvd_side
  refine ⟨hd.trans (base_dvd N J), h.1, ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hd.trans hn), Nat.zero_add, Nat.mod_mod, h.2.1]
  intro a ha q hq hqp hq2 hqM hqd hqa
  have hN : q ∣ N := by
    rcases hj.classify hqp hqM with h' | h' | ⟨e, he, rfl⟩
    · exact (hq2 h').elim
    · exact h'
    · have := (hj.2.2 e he).2.2.1
      have := Finset.mem_range.mp hq
      omega
  exact h.2.2 a ha q hq hqp hq2 hN hqd ((Nat.dvd_add_iff_right (hN.trans hn)).mpr hqa)

def Layout (T : Tree) (D : Template b) (N Q ell H : ℕ) : Prop :=
  T.Ordered D.entrance ∧
  (T.bridge D.entrance).Fits (Size (2*Q) ell) ∧
  ∀ i, Shift D N (T.shift i) ∧ T.shift i + H + 3 ≤ (2*Q) * ell

instance : Decidable (Layout T D N Q ell H) := by unfold Layout; infer_instance

theorem Layout.placed (h : Layout T D N (oddProduct N J) ell H)
    (hv : D.Valid) (height : ∀ e ∈ D.block.edges, e.1 ≤ H)
    (hd : D.modulus ∣ N) (hj : Compatible N D.cap W J)
    (hi : tags T D.entrance inc ⊆ J) (hs : Solution N r J) :
    T.Placed D (2 * oddProduct N J) ell (side inc (2 * oddProduct N J) r) W := by
  refine ⟨h.1, Tree.fits_attach.mpr ⟨h.2.1, ?_⟩, ?_, ?_⟩
  · intro i e he
    have hhigh := height e he
    have heven := (hv.2.2.2.2 e he).1
    have hshift := (h.2.2 i).1.1
    have hb := (h.2.2 i).2
    unfold Size
    omega
  · intro e he
    exact hj.inside hs (hi (Finset.mem_image_of_mem
      (fun e : ℕ × ℕ => (signed inc e.1, e.2)) he)) (h.2.1 e he).1
  · exact fun i => (h.2.2 i).1.moved hd hj hs

/-- An unshifted segment, an auxiliary odd factor, and two fresh
trees determine the entire terminal modulus before the final sieve. -/
structure Plan where
  N : ℕ
  ell : ℕ
  W : ℕ
  right : Tree
  left : Tree

namespace Plan

variable {F : Plan}

def assignments (F : Plan) (c : ℕ) : Finset Tag := record F.right F.left c

def oddPart (F : Plan) (c : ℕ) : ℕ := oddProduct F.N (F.assignments c)

def Sound (F : Plan) (D : Template b) (H : ℕ) : Prop :=
  D.modulus ∣ F.N ∧ Compatible F.N D.cap F.W (F.assignments D.entrance) ∧
  2048 ≤ F.oddPart D.entrance * F.ell ∧
  Layout F.right D F.N (F.oddPart D.entrance) F.ell H ∧
  Layout F.left D F.N (F.oddPart D.entrance) F.ell H

def Sifted (F : Plan) (D : Template b) : Prop :=
  ∀ r ∈ Finset.range (2 * F.oddPart D.entrance), Solution F.N r (F.assignments D.entrance) →
    (rejected D F.right F.left (2 * F.oddPart D.entrance) F.ell r F.W).card < F.ell

instance : Decidable (F.Sound D H) := by unfold Sound; infer_instance
instance : Decidable (F.Sifted D) := by unfold Sifted; infer_instance

theorem Sound.realize (h : F.Sound D H) (hv : D.Valid)
    (height : ∀ e ∈ D.block.edges, e.1 ≤ H) :
    ∃ r, Solution F.N r (F.assignments D.entrance) ∧ Frame (2 * F.oddPart D.entrance) F.ell r ∧
      F.right.Placed D (2 * F.oddPart D.entrance) F.ell r F.W ∧
      F.left.Placed D (2 * F.oddPart D.entrance) F.ell (2 * F.oddPart D.entrance-r) F.W := by
  obtain ⟨hd, hj, hs, hr, hl⟩ := h
  obtain ⟨r, hsol⟩ := hj.solve
  exact ⟨r, hsol, hj.frame hsol hs,
    hr.placed (inc := true) hv height hd hj (fun _ h => Finset.mem_union_left _ h) hsol,
    hl.placed (inc := false) hv height hd hj (fun _ h => Finset.mem_union_right _ h) hsol⟩

theorem refute (h : F.Sound D H) (hv : D.Valid) (height : ∀ e ∈ D.block.edges, e.1 ≤ H)
    (hs : F.Sifted D) (hbits : F.oddPart D.entrance * F.ell < 2 ^ (b+1)) : ¬ Frozen := by
  obtain ⟨r, hsol, hf, hr, hl⟩ := h.realize hv height
  exact refute_of_count hv hf hr hl (hs r (Finset.mem_range.mpr hsol.1) hsol) hbits

end Plan
end Gate

theorem Segment.Fits.height (h : S.Fits b k) :
    ∀ e ∈ S.block.edges, e.1 ≤ 100 * (scale k)^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := h
  exact fun e h => (he e h).2.2

/-- Only the two trees, their auxiliary odd modulus, an integer
multiplier interval, and a finite sieve estimate remain to be supplied. -/
def GateTerminal (b k₀ C : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ S : Segment, S.Fits b k →
    ∃ (ρ : ℕ) (F : Gate.Plan), S.Matches b k ρ ∧
      F.oddPart S.input₁ * F.ell ≤ 2 ^ (C * cost k) ∧
      F.Sound (S.template b k ρ) (100 * (scale k)^2) ∧ F.Sifted (S.template b k ρ)

theorem GateTerminal.sparse (h : GateTerminal b k₀ C) : SparseTerminal b k₀ C := by
  intro k hk S hS
  obtain ⟨ρ, F, hr, hcost, hs, hv⟩ := h k hk S hS
  obtain ⟨r, hsol, hf, ht, hu⟩ := hs.realize (hS.asTemplate hr) hS.height
  exact ⟨ρ, F.oddPart S.input₁, F.ell, r, F.W, F.right, F.left, hr, hcost, hf, ht, hu,
    hv r (Finset.mem_range.mpr hsol.1) hsol⟩

theorem GateTerminal.terminal (h : GateTerminal b k₀ C) : Terminal b k₀ C :=
  h.sparse.terminal

theorem refute_of_extension_gate (hk : 4 ≤ k₀) (hz : 239 ≤ cut b k₀)
    (he : Extension b k₀) (ht : GateTerminal b k₀ C) : ¬ Frozen :=
  refute_of_extension_terminal hk hz he ht.terminal


/-! Size of the new modulus and the two families of forbidden residues. -/

namespace Gate

theorem links_card {ι : Type*} [Fintype ι] (g f : ι → ℕ) :
    (Block.links g f).edges.card ≤ Fintype.card ι :=
  (Finset.card_image_le.trans_eq Finset.card_univ)

theorem bridge_card (T : Tree) (c : ℕ) : (T.bridge c).edges.card ≤ 14 := by
  have ha := links_card Tree.root T.h
  have hb := links_card T.second T.c
  have hc := links_card T.third (fun i => T.shift i + c)
  simp only [Fintype.card_prod, Fintype.card_bool] at ha hb hc
  have h12 := Finset.card_union_le (Block.links Tree.root T.h).edges
    (Block.links T.second T.c).edges
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h12.trans (Nat.add_le_add ha hb)) hc)

theorem record_card (T U : Tree) (c : ℕ) : (record T U c).card ≤ 28 := by
  have h1 : (tags T c true).card ≤ 14 := Finset.card_image_le.trans (bridge_card _ _)
  have h2 : (tags U c false).card ≤ 14 := Finset.card_image_le.trans (bridge_card _ _)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

theorem new_card (T U : Tree) (c : ℕ) : (newSources T U c).card ≤ 28 := by
  have h1 : (T.fresh c true).card ≤ 14 := Finset.card_image_le.trans (bridge_card _ _)
  have h2 : (U.fresh c false).card ≤ 14 := Finset.card_image_le.trans (bridge_card _ _)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

theorem old_card (T U : Tree) (E : Finset ℕ) : (oldSources T U E).card ≤ 16 * E.card := by
  have bound (X : Tree) (inc : Bool) : (X.old E inc).card ≤ 8 * E.card := by
    unfold Tree.old
    apply (Finset.card_biUnion_le_card_mul _ _ E.card (fun _ _ => Finset.card_image_le)).trans
    simp [Fintype.card_prod]
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (bound T true) (bound U false)).trans
    (by omega))

theorem oddProduct_le {N cap c : ℕ} (hc : Compatible N cap W (record T U c)) (hw : 0 < W) :
    oddProduct N (record T U c) ≤ N * W ^ 28 := by
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _e ∈ record T U c, W := Finset.prod_le_prod (fun e he => (hc.2.2 e he).2.2.2.1)
    _ = W ^ (record T U c).card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hw (record_card T U c)

end Gate

namespace Residues

/-- Associate each signed source to two targets, 0 and n, in the
residue of the first coordinate modulo q. No modular inverse is used. -/
def targets (n : ℕ) (S : Finset ℤ) : Finset ℤ :=
  S.image (fun t => -t) ∪ S.image (fun t => (n : ℤ) - t)

def bad (M n r q : ℕ) (S : Finset ℤ) : Finset ℕ :=
  (Finset.range q).filter (fun v => ∃ t ∈ S, ¬ Avoid n (origin M r v) t q)

variable {n v : ℕ} {Z : Finset ℤ}

theorem targets_card (n : ℕ) (Z : Finset ℤ) : (targets n Z).card ≤ 2 * Z.card :=
  (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (Nat.two_mul _).symm)

private theorem meet_target (hv : v ∈ bad M n r q Z) :
    ∃ t ∈ targets n Z, (q : ℤ) ∣ (origin M r v : ℤ) - t := by
  obtain ⟨t, ht, h⟩ := (Finset.mem_filter.mp hv).2
  by_cases h1 : (q : ℤ) ∣ (origin M r v : ℤ) + t
  · exact ⟨-t, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht), by simpa using h1⟩
  · have h2 : (q : ℤ) ∣ (n : ℤ) - ((origin M r v : ℤ) + t) :=
      by_contra (fun h2 => h ⟨h1,h2⟩)
    refine ⟨(n : ℤ) - t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht), ?_⟩
    rw [show (origin M r v : ℤ) - ((n : ℤ) - t) =
      -((n : ℤ) - ((origin M r v : ℤ) + t)) by omega, Int.dvd_neg]
    exact h2

theorem bad_card (hp : q.Prime) (hm : ¬ q ∣ M) :
    (bad M n r q Z).card ≤ 2 * Z.card := by
  classical
  let G := bad M n r q Z
  let f : ℕ → ℤ := fun i => if hi : i ∈ G then (meet_target hi).choose else 0
  have hf (i : ℕ) (hi : i ∈ G) :
      f i ∈ targets n Z ∧ (q : ℤ) ∣ (origin M r i : ℤ) - f i := by
    rw [show f i = _ from dite_eq_left hi]
    exact (meet_target hi).choose_spec
  have hi : Set.InjOn f G := by
    intro i hi j hj he
    have hd := (hf i hi).2
    rw [he] at hd
    have h1 : origin M r i ≡ origin M r j [MOD q] := by
      apply Nat.modEq_iff_dvd.mpr
      simpa using Int.dvd_sub (hf j hj).2 hd
    have h2 := Nat.ModEq.add_left_cancel (show r ≡ r [MOD q] from Nat.ModEq.refl _) h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hm) h2
    exact h3.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have hsub : G.image f ⊆ targets n Z := by
    intro t ht
    obtain ⟨i, h, rfl⟩ := Finset.mem_image.mp ht
    exact (hf i h).1
  exact (Finset.card_image_of_injOn hi).symm.le.trans
    ((Finset.card_le_card hsub).trans (targets_card _ _))

theorem avoid_mod {t : ℤ} (he : u ≡ v [MOD q]) :
    Avoid n (origin M r u) t q ↔ Avoid n (origin M r v) t q := by
  have hd := Nat.modEq_iff_dvd.mp ((he.mul_left M).add_left r)
  change (q : ℤ) ∣ (origin M r v : ℤ) - (origin M r u : ℤ) at hd
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · intro h
      apply ha
      exact (by convert Int.dvd_sub h hd using 1; omega)
    · intro h
      apply hb
      exact (by convert Int.dvd_add h hd using 1; omega)
  · rintro ⟨ha,hb⟩
    constructor
    · intro h
      apply ha
      exact (by convert Int.dvd_add h hd using 1; omega)
    · intro h
      apply hb
      exact (by convert Int.dvd_sub h hd using 1; omega)

theorem not_bad_iff (hq : 0 < q) :
    u % q ∉ bad M n r q Z ↔ ∀ t ∈ Z, Avoid n (origin M r u) t q := by
  have hm : u % q ≡ u [MOD q] := Nat.mod_mod _ _
  simp [bad, Nat.mod_lt _ hq, avoid_mod hm]


/-- The new branches are protected up to W. Old high-label sources
need protection only up to the original cap. -/
def tests {d : ℕ} (D : Template d) (T U : Tree) (W q : ℕ) : Finset ℤ :=
  (if q < W then newSources T U D.entrance else ∅) ∪
  (if q < D.cap then oldSources T U D.high else ∅)

def omitted (M K : ℕ) : Finset ℕ :=
  (Finset.range K).filter (fun q => q.Prime ∧ ¬ q ∣ M)

variable {d : ℕ} {D : Template d}

def banned (D : Template d) (T U : Tree) (M ell r W q : ℕ) : Finset ℕ :=
  bad M (total M ell) r q (tests D T U W q)

theorem banned_subset : banned D T U M ell r W q ⊆ Finset.range q :=
  Finset.filter_subset _ _

theorem mem_omitted {K : ℕ} : q ∈ omitted M K ↔ q < K ∧ q.Prime ∧ ¬ q ∣ M := by
  simp [omitted]

theorem banned_card (hq : q ∈ omitted M (max W D.cap)) :
    (banned D T U M ell r W q).card ≤ 56 + 32 * D.high.card := by
  obtain ⟨_, hp, hm⟩ := mem_omitted.mp hq
  apply (bad_card hp hm).trans
  have hn := Gate.new_card T U D.entrance
  have ho := Gate.old_card T U D.high
  have hi : tests D T U W q ⊆ newSources T U D.entrance ∪ oldSources T U D.high := by
    unfold tests
    split_ifs <;> simp
  have hh := (Finset.card_le_card hi).trans (Finset.card_union_le _ _)
  omega

theorem banned_large (hq : q ∈ omitted M (max W D.cap)) (hl : D.cap ≤ q) :
    (banned D T U M ell r W q).card ≤ 56 := by
  obtain ⟨_, hp, hm⟩ := mem_omitted.mp hq
  apply (bad_card hp hm).trans
  have hn := Gate.new_card T U D.entrance
  simp only [tests, ite_eq_right (Nat.not_lt.mpr hl), Finset.union_empty]
  rw [ite_eq_left (by have := (mem_omitted.mp hq).1; omega : q < W)]
  omega

theorem banned_segment (hs : S.Fits b k)
    (hq : q ∈ omitted M (max W (2 * scale k))) :
    (banned (S.template b k ρ) T U M ell r W q).card ≤ 56 + 3200 * copies k := by
  apply (banned_card (D := S.template b k ρ) (T := T) (U := U) (ell := ell) (r := r) (W := W) hq).trans
  have hh : (S.template b k ρ).high.card ≤ 100 * copies k := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := hs
    exact hp
  omega

theorem survives_iff :
    Survives D T U M ell r u W ↔
      ∀ q ∈ omitted M (max W D.cap), u % q ∉ banned D T U M ell r W q := by
  constructor
  · rintro ⟨hn, ho⟩ q hq
    obtain ⟨_, hp, hm⟩ := mem_omitted.mp hq
    apply (not_bad_iff hp.pos).mpr
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · split at h
      · rename_i hw
        exact hn t h q (Finset.mem_range.mpr hw) hp hm
      · simp at h
    · split at h
      · rename_i hw
        exact ho t h q (Finset.mem_range.mpr hw) hp hm
      · simp at h
  · intro h
    constructor
    · intro t ht q hq hp hm
      have hw := Finset.mem_range.mp hq
      have hq' := mem_omitted.mpr (show q < max W D.cap ∧ q.Prime ∧ ¬ q ∣ M from
        ⟨lt_of_lt_of_le hw (le_max_left _ _), hp, hm⟩)
      apply (not_bad_iff hp.pos).mp (h q hq') t
      exact Finset.mem_union_left _ (by rwa [ite_eq_left hw])
    · intro t ht q hq hp hm
      have hw := Finset.mem_range.mp hq
      have hq' := mem_omitted.mpr (show q < max W D.cap ∧ q.Prime ∧ ¬ q ∣ M from
        ⟨lt_of_lt_of_le hw (le_max_right _ _), hp, hm⟩)
      apply (not_bad_iff hp.pos).mp (h q hq') t
      exact Finset.mem_union_right _ (by rwa [ite_eq_left hw])

end Residues

end GN06.Segments
