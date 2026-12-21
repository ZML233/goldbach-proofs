import Conjectures.Oeis.A160324Goal2.Slices
import Conjectures.Oeis.A160324Goal2.Chart5

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

set_option maxHeartbeats 0 in
theorem ready5 {k n : Int} (h : Allowed5 k n) : Ready n (fits5 k) := by
  simp only [Allowed5,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=65)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 0)) test5_0
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=9)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 1)) test5_1
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=41)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 2)) test5_2
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=41)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 3)) test5_3
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=9)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 4)) test5_4
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=65)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 5)) test5_5
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=89)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 6)) test5_6
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=81)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 7)) test5_7
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=41)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 8)) test5_8
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=89)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 9)) test5_9
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=105)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 10)) test5_10
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=89)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 11)) test5_11
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=41)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 12)) test5_12
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=81)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 13)) test5_13
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)
  · have ht := verified (q:=180) (M:=120) (B:=90) (R:=89)
      (by decide) (by decide) (by decide) (by decide)
      (explore_valid (stable5 14)) test5_14
      (by decide) (by decide) (by decide) (by decide) (n:=n) h.2
    exact ht.lift (fun v hv => lift5 (D.ofMod (by have := h.1; omega)) (same_self _ _) hv)

end SeriesPolygonal
