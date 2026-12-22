import Conjectures.TriangleLogSaving.Jz11.Frame
import Conjectures.TriangleLogSaving.Jz11.Arc

namespace Switch29
open Finset
open Puncture (I V vol equation independent)
open TLS02 (D)

-- The four rows which we replaced could already be dropped from the
-- original operator without losing rank. Thus we need no new inverse.
set_option maxRecDepth 16384 in
lemma old_volume : vol (TLS02.vec 87) (TLS02.vec 91) (TLS02.vec 116) (TLS02.vec 149) ≠ 0 := by
  decide +kernel

lemma full {d : ℕ → ℝ} (h : ∀ i ∈ I, score d i = 0) : ∀ x ∈ D, d x = 0 := by
  have vanish (i) (hi : i ∈ I) (hn : i ∉ edits) : TLS02.score d i = 0 := by
    have t := h i hi
    rw [readout hi,old hi hn] at t
    exact t
  have eq : equation (TLS02.vec 87) (TLS02.vec 91) (TLS02.vec 116) (TLS02.vec 149)
      (TLS02.score d 87) (TLS02.score d 91) (TLS02.score d 116) (TLS02.score d 149) := by
    intro l
    have z : (∑ i ∈ edits, (TLS02.vec i l : ℝ) * TLS02.score d i) = 0 := by
      rw [sum_subset (show edits ⊆ I by decide) (fun i hi hn => by rw [vanish i hi hn,mul_zero])]
      exact TLS02.annihilate d l
    simpa [edits,add_assoc] using z
  obtain ⟨h0,h1,h2,h3⟩ := independent old_volume eq
  apply TLS02.from_zero
  intro i hi
  by_cases p : i ∈ edits
  · simp only [edits,mem_insert,mem_singleton] at p
    rcases p with rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact vanish i hi p

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
lemma dual_test : ∀ l : Fin 4, ∀ x : Fin 171,
    (∑ i ∈ I, vec i l) = 2 * (∑ i ∈ points x,vec i l) := by decide +kernel

lemma dual (d : ℕ → ℝ) (l : Fin 4) : ∑ i ∈ I, (vec i l : ℝ)*score d i = 0 := by
  simp only [score,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  have c : (∑ i ∈ I, (vec i l : ℝ)) = 2 * ∑ i ∈ traceCol x, (vec i l : ℝ) := by
    rw [point_eq hx]
    exact_mod_cast dual_test l ⟨x,mem_range.mp hx⟩
  calc
    _ = ((∑ i ∈ I, (vec i l : ℝ)) - 2 * ∑ i ∈ traceCol x, (vec i l : ℝ)) * d x := by
      rw [traceCol,sum_filter,mul_sum,← sum_sub_distrib,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp only [mem]
      split <;> ring
    _ = 0 := by rw [c,sub_self,zero_mul]

lemma three {a b c : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (ab : a < b) (ac : a ≠ c) (bc : b ≠ c) (d : ℕ → ℝ)
    (h : ∀ i ∈ I, i ≠ a → i ≠ b → i ≠ c → score d i = 0) :
    ∀ x ∈ D, d x = 0 := by
  have e : equation extra (vec a) (vec b) (vec c) 0 (score d a) (score d b) (score d c) := by
    intro l
    have z : (∑ i ∈ ({a,b,c} : Finset ℕ), (vec i l : ℝ)*score d i) = 0 := by
      rw [sum_subset (show ({a,b,c} : Finset ℕ) ⊆ I from insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))) (by
        intro i hi hn
        simp only [mem_insert,mem_singleton,not_or] at hn
        rw [h i hi hn.1 hn.2.1 hn.2.2,mul_zero])]
      exact dual d l
    simpa [ab.ne,ac,bc,add_assoc] using z
  obtain ⟨_,pa,pb,pc⟩ := independent (volume hb hc ab ac.symm bc.symm) e
  refine full (fun i hi => ?_)
  rcases eq_or_ne i a with rfl|ia
  · exact pa
  rcases eq_or_ne i b with rfl|ib
  · exact pb
  rcases eq_or_ne i c with rfl|ic
  · exact pc
  exact h i hi ia ib ic

lemma rank3 (F : Finset (Finset ℕ)) (hF : F ∈ H.powersetCard 3)
    (d : ℕ → ℝ) (h : ∀ U ∈ H \ F, (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) :
    ∀ x ∈ D, d x = 0 := by
  obtain ⟨hs,hn⟩ := mem_powersetCard.mp hF
  obtain ⟨A,B,C,ab,ac,bc,rfl⟩ := card_eq_three.mp hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (hs (show A ∈ ({A,B,C} : Finset _) by simp))
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (hs (show B ∈ ({R a,B,C} : Finset _) by simp))
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (hs (show C ∈ ({R a,R b,C} : Finset _) by simp))
  have off (i) (hi : i ∈ I) (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c) : score d i = 0 := by
    apply h (R i)
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ hi,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨mt (distinct hi ha) ia,mt (distinct hi hb) ib,mt (distinct hi hc) ic⟩
  have ac' : a ≠ c := mt (congrArg R) ac
  have bc' : b ≠ c := mt (congrArg R) bc
  rcases (show a ≠ b from mt (congrArg R) ab).lt_or_gt with p|p
  · exact three ha hb hc p ac' bc' d off
  exact three hb ha hc p bc' ac' d (fun i hi ib ia => off i hi ia ib)
end Switch29
