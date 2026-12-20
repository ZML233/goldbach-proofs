import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Foundation

/- SPDX-License-Identifier: Apache-2.0
The two-bin argument is from the Goldbach-Proofs contributors,
PortWangRefinedExcludedSemiprimeUpper/BrickAuxStarRoom. The third ceiling
below also controls the unfilled part of the left bin.
-/

/- From BrickAuxStarRoom, revision aad9fe7. The list argument is
included here to keep these finite estimates independent of the sieve. -/
namespace EXBrick.SW613.Placement

def Good (B : ℝ) : List ℝ → Prop
  | [] => True
  | z :: zs => 2*z ≤ B ∧ Good (B-z) zs

private theorem two_bins (u : List ℝ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : Good (a+b) u) (h₂ : Good (a+c) u) :
    ∃ q w : Multiset ℝ, (u : Multiset ℝ) = q+w ∧
      q.sum ≤ a ∧ w.sum ≤ b ∧ w.sum ≤ c := by
  induction u generalizing a b c with
  | nil => exact ⟨0,0,by simp,by simpa using ha,by simpa using hb,by simpa using hc⟩
  | cons z zs ih =>
    rw [Good] at h₁ h₂
    by_cases hz : z ≤ a
    · obtain ⟨q,w,he,hq,hw,hw'⟩ := ih (sub_nonneg.mpr hz) hb hc
        (by rw [show a-z+b = a+b-z by ring]; exact h₁.2)
        (by rw [show a-z+c = a+c-z by ring]; exact h₂.2)
      refine ⟨z ::ₘ q,w,?_,?_,hw,hw'⟩
      · rw [Multiset.cons_add,← Multiset.cons_coe,he]
      · rw [Multiset.sum_cons]
        linarith
    · have hzb : 0 ≤ b-z := by linarith only [h₁.1,hz]
      have hzc : 0 ≤ c-z := by linarith only [h₂.1,hz]
      obtain ⟨q,w,he,hq,hw,hw'⟩ := ih ha hzb hzc
        (by rw [show a+(b-z) = a+b-z by ring]; exact h₁.2)
        (by rw [show a+(c-z) = a+c-z by ring]; exact h₂.2)
      refine ⟨q,z ::ₘ w,?_,hq,?_,?_⟩
      · rw [Multiset.add_cons,← Multiset.cons_coe,he]
      · rw [Multiset.sum_cons]
        linarith
      · rw [Multiset.sum_cons]
        linarith

end EXBrick.SW613.Placement

open EXBrick.SW613.Placement (Good)

namespace EXBrick.SW613.Star
variable {ν B C x t : ℝ} {a b : List ℝ}

theorem good_increase (h : Good B a) (hc : B ≤ C) : Good C a := by
  induction a generalizing B C with
  | nil => trivial
  | cons x a ih =>
    rw [Good] at h ⊢
    exact ⟨h.1.trans hc,ih h.2 (by linarith)⟩

theorem good_min (h : Good B a) (hc : Good C a) : Good (min B C) a := by
  rcases min_choice B C with he | he
  · rwa [he]
  · rwa [he]

theorem good_last (h : Good B a) (hx : a.sum + 2*x ≤ B) :
    Good B (a ++ [x]) := by
  induction a generalizing B with
  | nil =>
    simp only [List.nil_append,List.sum_nil,zero_add] at hx ⊢
    exact ⟨hx,trivial⟩
  | cons y a ih =>
    rw [Good] at h
    rw [List.sum_cons] at hx
    rw [List.cons_append,Good]
    exact ⟨h.1,ih h.2 (by linarith)⟩

theorem good_final (h : Good B a) (hs : 0 ≤ B-a.sum) (hx : x ≤ B-a.sum)
    (hx' : 0 ≤ x) : Good (B+x) (a ++ [x]) :=
  good_last (good_increase h (by linarith)) (by linarith)

theorem assign {s : Multiset ℝ} (he : s = (a:Multiset ℝ) + (b:Multiset ℝ))
    (hν : 0.00002 ≤ ν) (hν' : ν-0.00002 ≤ B)
    (hw : B ≤ 0.3868) (hs : B + b.sum ≤ 0.613)
    (hd : 3*b.sum ≤ 0.60772 ∨ B ≤ a.sum + 2*(0.24976-b.sum)) (ha : Good B a) :
    Placed ν s := by
  obtain ⟨q,w,he',hq,hw',_⟩ := EXBrick.SW613.Placement.two_bins a
    (show 0 ≤ ν-0.00002 by linarith)
    (show 0 ≤ B-(ν-0.00002) by linarith) (show 0 ≤ B-(ν-0.00002) by linarith)
    (by rw [show ν-0.00002+(B-(ν-0.00002)) = B by ring];exact ha)
    (by rw [show ν-0.00002+(B-(ν-0.00002)) = B by ring];exact ha)
  have hr := congrArg Multiset.sum he'
  rw [Multiset.sum_coe,Multiset.sum_add] at hr
  refine ⟨q,w,b,by rw [he,he'],.inl ?_⟩
  rw [Multiset.sum_coe]
  unfold State SwitchPair.State SwitchPair.Simple
  refine ⟨by linarith, by linarith, by linarith, .inl ?_⟩
  rcases hd with hd|hd
  · exact .inl (by linarith)
  exact .inr (by linarith)

theorem fits_by_subset {s : Multiset ℝ} (he : s = (a:Multiset ℝ) + (b:Multiset ℝ))
    (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334)
    (ha : Good 0.3868 a) (hb : Good (0.613-b.sum) a)
    (hc : a.sum + 2*t ≤ 0.3868) (hs : a.sum + b.sum + 2*t ≤ 0.613)
    (hB : 0.33332 + b.sum ≤ 0.613)
    (hd : 3*b.sum ≤ 0.60772 ∨
      (Good (a.sum + 2*(0.24976-b.sum)) a ∧
      t ≤ 2*(0.24976-b.sum) ∧ ν-0.00002 ≤ a.sum+2*(0.24976-b.sum))) :
    Fits ν s t := by
  intro y hy hy'
  have he' : y ::ₘ s = (↑(a++[y]) : Multiset ℝ) + ↑b := by
    rw [he,← Multiset.coe_add,Multiset.coe_singleton,add_comm (a:Multiset ℝ) {y},
      Multiset.singleton_add,Multiset.cons_add]
  have hw := good_last ha (show a.sum + 2*y ≤ 0.3868 by linarith)
  have ht := good_last hb (show a.sum + 2*y ≤ 0.613-b.sum by linarith)
  have hg := good_min hw ht
  have h₀ : ν-0.00002 ≤ min 0.3868 (0.613-b.sum) := le_min (by linarith) (by linarith)
  have h₁ : min 0.3868 (0.613-b.sum) ≤ 0.3868 := min_le_left _ _
  have h₂ : min 0.3868 (0.613-b.sum) + b.sum ≤ 0.613 :=
    (le_sub_iff_add_le.mp (min_le_right _ _))
  rcases hd with hd|⟨hpay,hm,hq⟩
  · exact assign he' (by linarith) h₀ h₁ h₂ (.inl hd) hg
  let R := (a++[y]).sum + 2*(0.24976-b.sum)
  have hR : R = a.sum + 2*(0.24976-b.sum) + y := by
    simp only [R,List.sum_append,List.sum_singleton]
    ring
  have hpay' : Good R (a++[y]) := by
    rw [hR]
    exact good_final hpay (by linarith) (by linarith) hy
  exact assign he' (by linarith) (le_min h₀ (by linarith : ν-0.00002 ≤ R))
    ((min_le_left _ _).trans h₁) (by linarith [min_le_left (min 0.3868 (0.613-b.sum)) R])
    (.inr (min_le_right _ _)) (good_min hg hpay')

theorem fits_by_reserve {s : Multiset ℝ} (he : s = (a:Multiset ℝ) + (b:Multiset ℝ))
    (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334)
    (ha : Good 0.3868 a) (hb : Good (0.613-(b.sum+t)) a)
    (hB : 0.33332 + b.sum + t ≤ 0.613)
    (hd : 3*(b.sum+t) ≤ 0.60772 ∨
      (Good (a.sum + 2*(0.24976-(b.sum+t))) a ∧
      ν-0.00002 ≤ a.sum+2*(0.24976-(b.sum+t)))) :
    Fits ν s t := by
  intro y _ hy
  have he' : y ::ₘ s = (a : Multiset ℝ) + ↑(y::b) := by
    rw [he,← Multiset.cons_coe,Multiset.add_cons]
  have hg := good_min ha hb
  let C := min 0.3868 (0.613-(b.sum+t))
  have h₀ : ν-0.00002 ≤ C := le_min (by linarith) (by linarith)
  have h₁ : C ≤ 0.3868 := min_le_left _ _
  have h₂ : C + (y::b).sum ≤ 0.613 := by
    rw [List.sum_cons]
    have : C ≤ 0.613-(b.sum+t) := min_le_right _ _
    linarith
  rcases hd with hd|⟨hpay,hq⟩
  · exact assign he' (by linarith) h₀ h₁ h₂
      (.inl (by rw [List.sum_cons]; linarith)) hg
  let R := a.sum+2*(0.24976-(b.sum+t))
  have hR : min C R ≤ R := min_le_right _ _
  have hs : min C R + (y::b).sum ≤ 0.613 := by linarith [min_le_left C R]
  refine assign he' (by linarith) (le_min h₀ hq) ((min_le_left _ _).trans h₁) hs
    (.inr ?_) (good_min hg hpay)
  rw [List.sum_cons]
  unfold R at hR
  linarith

end EXBrick.SW613.Star
