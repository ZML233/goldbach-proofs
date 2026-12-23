import Conjectures.TriangleLogSaving.Jg10.Screen

namespace Jg10
open Finset
open Puncture (I vol)

def fixC : Finset ℕ := {6, 39, 101, 131}

lemma fixC_card : fixC.card = 4 := by decide

lemma fix_exc {i j k e x a : ℕ} {U : Finset ℕ} {l : Fin 4}
    (hxC : x ∈ fixC) (haU : a ∈ U)
    (hxP : hit x (label a)) (hxN : ¬ hit x a)
    (hvol : vol (bindVec (alt x l) i (decide (i ∈ U)))
      (bindVec (alt x l) j (decide (j ∈ U)))
      (bindVec (alt x l) k (decide (k ∈ U))) (alt x l e) ≠ 0) :
    ¬ jgFail fixC (i, j, k, U, e) := by
  rintro ⟨hR, hij, hjk, _, hU, hU28, he, d, ⟨x0, hx0, hdx0⟩, hzero, heqU, hfix⟩
  have hi : i ∈ I := hR (by simp)
  have hj : j ∈ I := hR (by simp)
  have hk : k ∈ I := hR (by simp)
  have haI : a ∈ I := hR (hU haU)
  have hxD : x ∈ D := by
    have hsub : fixC ⊆ D := by decide
    exact hsub hxC
  have hdx : d x = 0 := hfix x hxC ⟨a, haU, by
    rw [mem_sdiff, jgP_eq haI, jgRow_eq (parent_in haI), jgRow_eq haI, mem_R, mem_R]
    exact ⟨⟨hxD, hxP⟩, fun h => hxN h.2⟩⟩
  have hused := used_eq_bundles hi hj hk hU
  rw [mem_sdiff] at he
  have hdz : ∀ y ∈ D, d y = 0 := elim_by_vol (alt_annihilate d hxD hdx l) hi hj hk
    (by rwa [← jgP_eq hi, ← jgP_eq hj]) (by rwa [← jgP_eq hj, ← jgP_eq hk])
    hU hU28 he.1 (by rw [← hused]; exact he.2)
    (fun b hb => by
      have hb' : b ∈ I \ insert e ({i, j, k} ∪ U.image jgP) := by rwa [hused]
      rw [← jgVal_eq (mem_sdiff.mp hb).1]
      exact hzero b hb')
    (fun b hb => by
      have hbI : b ∈ I := hR (hU hb)
      rw [← jgVal_eq hbI, ← jgVal_eq (parent_in hbI), ← jgP_eq hbI]
      exact heqU b hb)
    hvol
  exact hdx0 (hdz x0 hx0)

lemma fixC_fixes : jgFixes fixC := by
  refine ⟨by decide, fun t => ?_⟩
  by_cases ht : t ∈ excSet
  · have hmem : t ∈ excList := List.mem_toFinset.mp ht
    simp only [excList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fix_exc (x := 101) (a := 42) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 6) (a := 109) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 6) (a := 109) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 101) (a := 112) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 101) (a := 86) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 101) (a := 86) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 131) (a := 164) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 131) (a := 38) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 39) (a := 172) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 39) (a := 128) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 39) (a := 128) (l := ⟨0, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 6) (a := 28) (l := ⟨1, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact fix_exc (x := 6) (a := 28) (l := ⟨1, by decide⟩) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fun hf => screen_ok ht (jgFail_mono (empty_subset fixC) hf)

end Jg10
