import Conjectures.Oeis.A160324Goal2.Slices
import Conjectures.Oeis.A160324Goal2.Chart4

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

set_option maxHeartbeats 0 in
theorem ready4 {k n : Int} (h : Allowed4 k n) : Ready n (fits4 k) := by
  simp only [Allowed4,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=86)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 3)) test4_0
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=38)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 8)) test4_1
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=78)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 19)) test4_2
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=38)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 12)) test4_3
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=86)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 11)) test4_4
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=30)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 4)) test4_5
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=86)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 15)) test4_6
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=38)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 5)) test4_7
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=78)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 7)) test4_8
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=38)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 0)) test4_9
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=86)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 2)) test4_10
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=96) (B:=72) (R:=30)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable4 1)) test4_11
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift4 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)

end SeriesPolygonal
