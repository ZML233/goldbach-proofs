import Conjectures.Oeis.A160324Goal2.Slices
import Conjectures.Oeis.A160324Goal2.Chart7

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

set_option maxHeartbeats 0 in
theorem ready7 {k n : Int} (h : Allowed7 k n) : Ready n (fits7 k) := by
  simp only [Allowed7,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=67)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 0)) test7_0
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=171)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 1)) test7_1
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=43)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 2)) test7_2
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=51)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 3)) test7_3
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=11)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 4)) test7_4
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=107)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 5)) test7_5
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=155)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 6)) test7_6
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=155)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 7)) test7_7
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=107)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 8)) test7_8
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=11)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 9)) test7_9
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=51)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 10)) test7_10
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=43)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 11)) test7_11
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=171)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 12)) test7_12
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=67)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 13)) test7_13
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=99)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 14)) test7_14
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=83)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 15)) test7_15
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=19)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 16)) test7_16
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=91)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 17)) test7_17
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=115)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 18)) test7_18
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=91)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 19)) test7_19
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=19)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 20)) test7_20
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=83)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 21)) test7_21
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=92) (M:=184) (B:=46) (R:=99)
      (by decide) (by decide) (by decide) (by decide)
      (search_valid (stable7 22)) test7_22
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift7 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)

end SeriesPolygonal
