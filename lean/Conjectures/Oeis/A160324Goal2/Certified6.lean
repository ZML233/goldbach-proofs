import Conjectures.Oeis.A160324Goal2.Slices
import Conjectures.Oeis.A160324Goal2.Chart6

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

set_option maxHeartbeats 0 in
theorem ready6 {k n : Int} (h : Allowed6 k n) : Ready n (fits6 k) := by
  simp only [Allowed6,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h | h | h | h
  · have ht := verified (q:=144) (M:=48) (B:=72) (R:=38)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable6 0)) test6_0
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift6 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=48) (B:=72) (R:=38)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable6 1)) test6_1
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift6 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=48) (B:=72) (R:=38)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable6 2)) test6_2
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift6 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=144) (M:=48) (B:=72) (R:=38)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable6 3)) test6_3
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift6 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)

end SeriesPolygonal
