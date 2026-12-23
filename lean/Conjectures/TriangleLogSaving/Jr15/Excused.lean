import Conjectures.TriangleLogSaving.Jr15.Scene
import Conjectures.TriangleLogSaving.Jr15.Five
import Conjectures.TriangleLogSaving.Jr15.FullRank

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

/- The 287 excused cases. Row a is the bottom of a full chain a, up a, par a in a special
block b, ..., b + 5, and e is the partner parent of par a. The signs + - - - + + on the
block are seen by these four rows only. -/
def bz (r x : ℕ) : ℕ := bif Nat.testBit (rb r) x then 1 else 0
def eqb (r s : ℕ) : ℕ := bif Nat.beq r s then 2 else 0

def signRule (a e b r : ℕ) : Bool :=
  Nat.beq (bz r b + bz r (b+4) + bz r (b+5) + eqb r e)
    (bz r (b+1) + bz r (b+2) + bz r (b+3) + (eqb r a + eqb r (up a) + eqb r (par a)))

def blockRule (a e b : ℕ) : Bool :=
  Nat.blt (b+5) 2952 && Nat.testBit (rb (par a)) b && !Nat.testBit (rb a) b &&
  Nat.testBit (rb a) (b+4) && Nat.testBit (rb (up a)) (b+4) && Nat.testBit (rb e) (b+1) &&
  !Nat.beq (par a) e && (List.range 6).all fun k => (cols (b+k)).all (signRule a e b)

def excRule (a : ℕ) : Bool :=
  Nat.beq (exN a) 0 || (rows a).any fun x => blockRule a (exN a - 1) (6 * (x / 6))

set_option maxRecDepth 16384 in
lemma excRule_ok0 : upto excRule 1500 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma excRule_ok1 : upto excRule 1462 1500 = true := by decide +kernel

lemma excused_block {a e : ℕ} (ha : a ∈ I) (h : exN a = e + 1) : ∃ b, blockRule a e b = true := by
  have ha := I_lt ha
  have hc : excRule a = true := by
    by_cases h1 : a < 1500
    · exact upto_spec excRule_ok0 a (by omega) (by omega)
    · exact upto_spec excRule_ok1 a (by omega) (by omega)
  rw [excRule,h] at hc
  rcases Bool.or_eq_true_iff.mp hc with hc|hc
  · exact absurd (Nat.eq_of_beq_eq_true hc) (Nat.succ_ne_zero e)
  · obtain ⟨x,_,hx⟩ := List.any_eq_true.mp hc
    exact ⟨_,hx⟩

noncomputable section
open scoped Classical

def ind (r x : ℕ) : ℝ := if x ∈ R r then 1 else 0
def eqr (r s : ℕ) : ℝ := if r = s then 2 else 0

lemma eqr_zero {r s : ℕ} (h : r ≠ s) : eqr r s = 0 := ite_eq_right h

lemma bz_cast (r x : ℕ) : (bz r x : ℝ) = ind r x := by
  unfold bz ind
  by_cases h : x ∈ R r
  · rw [(bit r x).mpr h,ite_eq_left h]; simp
  · rw [Bool.eq_false_iff.mpr (fun hh => h ((bit r x).mp hh)),ite_eq_right h]; simp

lemma eqb_cast (r s : ℕ) : (eqb r s : ℝ) = eqr r s := by
  unfold eqb eqr
  by_cases h : r = s
  · subst h; simp
  · rw [Bool.eq_false_iff.mpr (fun hh => h (Nat.eq_of_beq_eq_true hh)),ite_eq_right h]; simp

structure Block (a e b : ℕ) : Prop where
  small : b + 5 < 2952
  top : b ∈ R (par a)
  out : b ∉ R a
  ne : par a ≠ e
  signs : ∀ r ∈ I, ind r b + ind r (b+4) + ind r (b+5) + eqr r e =
    ind r (b+1) + ind r (b+2) + ind r (b+3) + (eqr r a + eqr r (up a) + eqr r (par a))

lemma block_facts {a e b : ℕ} (h : blockRule a e b = true) : Block a e b := by
  rw [blockRule] at h
  obtain ⟨h,h8⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h7⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have hs : b + 5 < 2952 := Nat.blt_eq.mp h1
  have htop := (bit _ _).mp h2
  have ha4 := (bit _ _).mp h4
  have hu4 := (bit _ _).mp h5
  have he1 := (bit _ _).mp h6
  refine ⟨hs,htop,fun hh => ?_,fun hh => ?_,?_⟩
  · rw [(bit _ _).mpr hh] at h3
    exact absurd h3 (by decide)
  · rw [hh,Nat.beq_refl] at h7
    exact absurd h7 (by decide)
  intro r hr
  by_cases hin : ∃ k < 6, b + k ∈ R r
  · obtain ⟨k,hk,hm⟩ := hin
    have hc := List.all_eq_true.mp (List.all_eq_true.mp h8 k (List.mem_range.mpr hk)) r
      (List.mem_toFinset.mp (row_col hr hm).2)
    have hn := congrArg (fun n : ℕ => (n : ℝ)) (Nat.eq_of_beq_eq_true hc)
    simpa only [Nat.cast_add,bz_cast,eqb_cast] using hn
  · push Not at hin
    have z (k : ℕ) (hk : k < 6) : ind r (b+k) = 0 := ite_eq_right (hin k hk)
    have z0 : ind r b = 0 := z 0 (by decide)
    have e1 : eqr r a = 0 := eqr_zero (fun hh => hin 4 (by decide) (hh ▸ ha4))
    have e2 : eqr r (up a) = 0 := eqr_zero (fun hh => hin 4 (by decide) (hh ▸ hu4))
    have e3 : eqr r (par a) = 0 := eqr_zero (fun hh => hin 0 (by decide) (hh ▸ htop))
    have e4 : eqr r e = 0 := eqr_zero (fun hh => hin 1 (by decide) (hh ▸ he1))
    rw [z0,z 1 (by decide),z 2 (by decide),z 3 (by decide),z 4 (by decide),z 5 (by decide),
      e1,e2,e3,e4]
    ring

/- The sign pattern in tile i. -/
def spot (i x : ℕ) (z : Pos) : ℝ := if z = (i,x) then 1 else 0
def wave (i b : ℕ) (t : ℝ) (z : Pos) : ℝ :=
  t * (spot i b z + spot i (b+4) z + spot i (b+5) z - spot i (b+1) z - spot i (b+2) z -
    spot i (b+3) z)
def seen (A : Finset Pos) (i x : ℕ) : ℝ := if (i,x) ∈ A then 1 else 0

lemma sum_wave (A : Finset Pos) (i b : ℕ) (t : ℝ) : (∑ z ∈ A, wave i b t z) =
    t * (seen A i b + seen A i (b+4) + seen A i (b+5) - seen A i (b+1) - seen A i (b+2) -
      seen A i (b+3)) := by
  have h (x : ℕ) : (∑ z ∈ A, spot i x z) = seen A i x := by
    unfold spot seen
    rw [sum_ite_eq']
  unfold wave
  rw [← mul_sum]
  simp only [sum_sub_distrib,sum_add_distrib,h]

variable {L : Layout} {f : Pos} {m d : Pos → ℝ}

lemma score_wave {i a e b : ℕ} (hb : Block a e b) (hi : i < L.K) (t : ℝ) :
    (∀ r ∈ I, score L (wave i b t) (link i r) =
      2 * t * (eqr r e - (eqr r a + eqr r (up a) + eqr r (par a)))) ∧
    ∀ q, (∀ r ∈ I, q ≠ link i r) → score L (wave i b t) q = 0 := by
  have hs := hb.small
  have pt (x : ℕ) (hx : x < 2952) : (i,x) ∈ pts L := main_pt hi hx
  have ht : total L (wave i b t) = 0 := by
    rw [total,sum_wave]
    simp only [seen,pt b (by omega),pt (b+1) (by omega),pt (b+2) (by omega),pt (b+3) (by omega),
      pt (b+4) (by omega),pt (b+5) (by omega),ite_true]
    ring
  constructor
  · intro r hr
    have v (x : ℕ) (hx : x < 2952) : seen (region L (link i r)) i x = ind r x := by
      unfold seen ind
      simp only [here (pt x hx) hr]
    rw [score,ht,sum_wave,v b (by omega),v (b+1) (by omega),v (b+2) (by omega),
      v (b+3) (by omega),v (b+4) (by omega),v (b+5) (by omega)]
    linear_combination (-2 * t) * hb.signs r hr
  · intro q hq
    have v (x : ℕ) (hx : x < 2952) : seen (region L q) i x = 0 := by
      refine ite_eq_right fun hm => ?_
      obtain ⟨h1,h2⟩ := locate hm
      exact hq _ (col_subset (pt_mem (pt x hx)) h2) h1
    rw [score,ht,sum_wave,v b (by omega),v (b+1) (by omega),v (b+2) (by omega),
      v (b+3) (by omega),v (b+4) (by omega),v (b+5) (by omega)]
    ring

lemma score_sub (d d' : Pos → ℝ) (q : Pos) :
    score L (fun z => d z - d' z) q = score L d q - score L d' q := by
  simp only [score,total,sum_sub_distrib]
  ring

/- If only the three rows of the chain and the partner e have a nonzero score, and
the bottom and the top of the chain are balanced, then the difference is zero. -/
lemma excused_recovery (h : Scene L f m d) {i a e : ℕ} (hi : i < L.K) (ha : a ∈ I)
    (hx : exN a = e + 1) (bot : Half L m (region L (link i a)))
    (top : Half L m (region L (link i (par a)))) {s : ℝ}
    (s1 : score L d (link i a) = s) (s2 : score L d (link i (up a)) = s)
    (s3 : score L d (link i (par a)) = s) (s4 : score L d (link i e) = -s)
    (off : ∀ q ∈ readers L, q ≠ link i a → q ≠ link i (up a) → q ≠ link i (par a) →
      q ≠ link i e → score L d q = 0) : ∀ z ∈ pts L, d z = 0 := by
  obtain ⟨b,hr⟩ := excused_block ha hx
  have hb := block_facts hr
  obtain ⟨he,hu,_⟩ := excused_facts ha hx
  have hp : par a < 287 := par_lt ha
  have hau : 287 ≤ a := by
    by_contra! hh
    rw [up_fixed hh] at hu
    omega
  have hlt : up a < a := up_lt ha hau
  obtain ⟨w1,w2⟩ := score_wave (L := L) hb hi (-s/4)
  have val {r : ℕ} (hr : r ∈ I) (hs : score L d (link i r) =
      2 * (-s/4) * (eqr r e - (eqr r a + eqr r (up a) + eqr r (par a)))) :
      score L (fun z => d z - wave i b (-s/4) z) (link i r) = 0 := by
    rw [score_sub,w1 r hr,hs,sub_self]
  have zero : ∀ z ∈ pts L, d z - wave i b (-s/4) z = 0 := by
    apply from_zero (fun z => d z - wave i b (-s/4) z)
    intro q hq
    by_cases hin : ∃ r ∈ I, q = link i r
    · obtain ⟨r,hr,rfl⟩ := hin
      apply val hr
      have n1 : a ≠ up a := by omega
      have n2 : a ≠ par a := by omega
      have n3 : a ≠ e := by omega
      have n4 : up a ≠ par a := by omega
      have n5 : up a ≠ e := by omega
      by_cases h1 : r = a
      · subst h1
        rw [s1]; simp only [eqr,n1,n2,n3,ite_true,ite_false]; ring
      by_cases h2 : r = up a
      · subst h2
        rw [s2]; simp only [eqr,n1.symm,n4,n5,ite_true,ite_false]; ring
      by_cases h3 : r = par a
      · subst h3
        rw [s3]; simp only [eqr,n2.symm,n4.symm,hb.ne,ite_true,ite_false]; ring
      by_cases h4 : r = e
      · subst h4
        rw [s4]; simp only [eqr,n3.symm,n5.symm,hb.ne.symm,ite_true,ite_false]; ring
      rw [off _ hq (fun hh => h1 (link_inj i hh)) (fun hh => h2 (link_inj i hh))
        (fun hh => h3 (link_inj i hh)) (fun hh => h4 (link_inj i hh))]
      simp only [eqr,h1,h2,h3,h4,ite_false]; ring
    · push Not at hin
      have ne (r : ℕ) (hr : r ∈ I) : q ≠ link i r := hin r hr
      rw [score_sub,w2 q hin,off q hq (ne a ha) (ne _ (up_valid ha)) (ne _ (parent_valid hp))
        (ne _ (parent_valid he)),sub_self]
  have hpt : (i,b) ∈ pts L := main_pt hi (by have := hb.small; omega)
  have hval : d (i,b) = -s/4 := by
    have hz := zero _ hpt
    have hw : wave i b (-s/4) (i,b) = -s/4 := by
      simp [wave,spot]
    rw [hw] at hz
    linarith
  have hs : s = 0 := by
    by_contra hne
    have hd : d (i,b) ≠ 0 := by
      rw [hval]
      intro hh
      apply hne
      linarith
    have hl := h.incl (mem_filter.mpr ⟨hpt,hd⟩)
    have hsub : region L (link i a) ⊆ region L (link i (par a)) := by
      rw [← link_parent]
      exact parent_region L _
    have hh := nested h hsub (region_sub L _) bot top hl
      ((here hpt (parent_valid hp)).mpr hb.top)
    exact hb.out ((here hpt ha).mp hh)
  intro z hz
  have hh := zero z hz
  rw [hs] at hh
  simpa [wave] using hh

end

end TLS09.J15
