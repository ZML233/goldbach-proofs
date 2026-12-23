import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts.Canon

namespace SierksmaThirteen

private abbrev L := @BitTrie.leaf Int
private abbrev N := @BitTrie.node Int

def fluxLeaf5 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-3)) (L 0))) (L 0))) (N (L 0) (N (N (N (L (-24)) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L (-15)) (L 0))) (N (N (L (-12)) (L 0)) (L 0)))) (L 0)) (N (N (N (N (L 0) (N (L (-24)) (L 0))) (L 0)) (N (N (N (L 48) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-9)) (L 0))) (L 0))) (L 0))) (N (N (L 0) (N (N (N (L 0) (N (L (-8)) (L 0))) (N (N (L 0) (L (-18))) (L 0))) (N (N (N (L 72) (L (-16))) (N (L (-16)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L (-16)) (L 0))) (N (L 0) (N (L (-16)) (L 0)))) (N (N (N (L 24) (L (-53))) (N (L (-56)) (L 0))) (N (N (L (-24)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-109))) (N (L (-48)) (L 0))) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L (-16)) (L 0))) (L 0))) (N (N (N (L 0) (N (L (-16)) (L 0))) (N (N (L 0) (L (-30))) (L 0))) (N (N (N (L 26) (L (-52))) (L 0)) (L 0)))) (N (N (N (N (L 0) (N (L (-24)) (L 0))) (N (N (L (-27)) (L (-69))) (L 0))) (N (N (N (L 24) (L (-160))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-277))) (N (L 21) (L 0))) (N (N (L 32) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-69))) (L 0))) (L 0)) (N (N (N (N (L 0) (L 96)) (N (L 96) (L 0))) (N (N (L 32) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-3)) (L 0))) (L 0))) (N (N (N (L 0) (N (L 6) (L 0))) (N (N (L 24) (L 0)) (L 0))) (L 0)))) (N (N (L 0) (N (N (L 0) (N (L 0) (N (L (-16)) (L 0)))) (N (N (N (L 29) (L (-5))) (N (L (-40)) (L 0))) (N (N (L (-35)) (L 0)) (L 0))))) (N (N (N (L 0) (N (L 0) (N (L (-40)) (L 0)))) (N (N (N (L 0) (L (-40))) (N (L (-82)) (L 0))) (N (N (L (-243)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 120) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 6) (L 0))) (N (N (L 6) (L 0)) (L 0)))) (N (N (N (L 0) (N (L (-6)) (L 0))) (N (L 0) (N (L (-16)) (L 0)))) (N (N (N (L 5) (L (-16))) (L 0)) (L 0)))) (N (N (N (L 0) (N (N (L 3) (L (-13))) (N (L (-2)) (L 0)))) (N (N (N (L 9) (L (-13))) (N (L 0) (L (-15)))) (L 0))) (N (N (N (L 0) (N (L 142) (L (-24)))) (N (N (L 3) (L (-13))) (L 0))) (N (N (N (L 0) (L (-39))) (N (L (-3)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L (-5))) (L 0))) (N (N (N (L 0) (L (-11))) (N (L 54) (L (-21)))) (N (N (L 16) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 48)) (N (L 40) (L (-56)))) (N (N (L 0) (L (-24))) (L 0))) (N (N (N (L 0) (L (-24))) (L 0)) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L (-80)))) (N (N (L 0) (L (-45))) (L 0))) (N (N (N (L 0) (L (-24))) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (N (L (-2)) (L 0)))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L (-13))) (L 0))) (N (N (L 0) (N (L 62) (L (-24)))) (N (N (L 22) (L 0)) (N (L (-12)) (L 0))))) (N (N (N (L 0) (N (L 40) (L (-48)))) (N (N (L 20) (L (-10))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (N (L 60) (L 0)))) (N (N (N (L 0) (L 3)) (N (L 19) (L (-48)))) (N (N (L 11) (L (-37))) (L 0)))) (N (N (N (N (L 0) (L 48)) (N (L 16) (L (-98)))) (N (N (L 10) (L (-64))) (L 0))) (L 0))) (N (N (N (N (L 0) (N (L 0) (L (-221)))) (N (N (L 0) (L (-2))) (L 0))) (N (N (N (L 0) (L 5)) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-96)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-509)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 120))) (L 0)) (N (N (N (L 0) (L 16)) (N (L 4) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf5_singles :
    checkLeafSingles fluxLeaf5 2 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf5_pairs :
    checkLeafPairs fluxLeaf5 2 [(15, 75), (16, 1074)] [(2, 9), (4, 24), (10, 8), (11, 85), (12, 2), (18, 21), (19, 15), (22, 21)] = true := by
  decide +kernel

theorem refute_leaf5 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 15)
    (hlb1 : 1 ≤ tagCount crossings 16)
    (hub0 : tagCount crossings 2 ≤ 0)
    (hub1 : tagCount crossings 4 ≤ 0)
    (hub2 : tagCount crossings 10 ≤ 0)
    (hub3 : tagCount crossings 11 ≤ 0)
    (hub4 : tagCount crossings 12 ≤ 0)
    (hub5 : tagCount crossings 18 ≤ 0)
    (hub6 : tagCount crossings 19 ≤ 0)
    (hub7 : tagCount crossings 22 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf5 2 (0 : Int)
    [(15, 1, 75), (16, 1, 1074)] [(2, 0, 9), (4, 0, 24), (10, 0, 8), (11, 0, 85), (12, 0, 2), (18, 0, 21), (19, 0, 15), (22, 0, 21)] ?_ ?_ checkLeaf5_singles checkLeaf5_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlb0
    · exact hlb1
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hub0
    · exact hub1
    · exact hub2
    · exact hub3
    · exact hub4
    · exact hub5
    · exact hub6
    · exact hub7

def fluxLeaf6 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (L 0) (N (N (L (-31)) (L 0)) (L 0))) (N (N (N (L (-223)) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L (-33)) (L 0))) (L 0))) (N (N (N (L 0) (N (L (-33)) (L 0))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L (-33)) (L 0))) (L 0)) (N (N (N (L 353) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 128) (L 0))) (L 0))) (N (N (L 0) (N (N (L (-95)) (L 0)) (L 0))) (L 0)))) (N (N (L 0) (N (N (N (L 0) (N (L (-58)) (L 0))) (N (N (L 0) (L 64)) (L 0))) (N (N (N (L 405) (L (-25))) (N (L (-128)) (L 0))) (N (N (L (-192)) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L (-122)) (L 0))) (N (N (L (-77)) (L 90)) (L 0))) (N (N (N (L 161) (L (-232))) (N (L (-366)) (L 0))) (N (N (L (-351)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-603))) (N (L (-250)) (L 0))) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (N (L 0) (N (L (-44)) (L 0))) (N (N (L (-108)) (L (-71))) (L 0))) (N (N (N (L 141) (L (-263))) (L 0)) (L 0)))) (N (N (N (N (L 0) (N (L (-211)) (L 0))) (N (N (L (-364)) (L (-294))) (N (L (-18)) (L 0)))) (N (N (N (L 192) (L (-1031))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-1978))) (N (L 313) (L 0))) (N (N (L 179) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-327))) (L 0))) (L 0)) (N (N (N (N (L 0) (L 799)) (N (L 622) (L 0))) (N (N (L 103) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (N (L 0) (N (N (L 0) (N (L 128) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (L 25)) (N (L (-78)) (L 0)))) (N (N (N (L 21) (L 0)) (N (L (-243)) (L 0))) (N (N (L (-384)) (L 0)) (L 0))))) (N (N (N (L 0) (N (L 0) (N (L (-270)) (L 0)))) (N (N (N (L (-19)) (L (-256))) (N (L (-590)) (L 0))) (N (N (L (-1741)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 789) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (N (L 0) (N (L 256) (L 0))) (N (N (L 128) (L 0)) (N (L (-20)) (L 0)))) (N (N (N (L 0) (L (-14))) (N (L (-14)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 96) (L 0))) (L 0)) (N (N (N (L 96) (L (-27))) (N (L 0) (L 57))) (N (L 0) (N (L (-39)) (L 0))))) (N (N (N (L 0) (N (L 1145) (L (-53)))) (N (N (L 128) (L (-103))) (L 0))) (N (N (N (L 0) (L (-192))) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 569) (L (-39)))) (N (N (L 231) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 415)) (N (L 415) (L (-365)))) (N (N (L 39) (L (-250))) (L 0))) (N (N (N (L 0) (L (-161))) (L 0)) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L (-481)))) (N (N (L 0) (L (-353))) (L 0))) (N (N (N (L 0) (L (-161))) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (N (L (-120)) (L 0)))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L (-15))) (L 0))) (N (N (L 0) (N (L 499) (L (-39)))) (N (N (L 193) (L (-31))) (N (L (-46)) (L 0))))) (N (N (N (L 0) (N (L 326) (L (-245)))) (N (N (L 128) (L (-70))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (N (L 384) (L 0)))) (N (N (L 0) (N (L 192) (L (-231)))) (N (N (L 20) (L (-256))) (L 0)))) (N (N (N (N (L 0) (L 192)) (N (L 134) (L (-749)))) (N (N (L 0) (L (-410))) (L 0))) (L 0))) (N (N (N (N (L 0) (N (L 0) (L (-1384)))) (L 0)) (N (N (N (L 0) (L (-31))) (N (L (-7)) (L 0))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-774)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-3663)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 929))) (N (N (L 0) (L 134)) (N (L 14) (L 0)))) (N (N (N (L 0) (L 103)) (N (L 7) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf6_singles :
    checkLeafSingles fluxLeaf6 16 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf6_pairs :
    checkLeafPairs fluxLeaf6 16 [(15, 838), (16, 7945), (19, 409)] [(4, 33), (10, 46), (11, 353), (12, 274), (22, 135)] = true := by
  decide +kernel

theorem refute_leaf6 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 15)
    (hlb1 : 1 ≤ tagCount crossings 16)
    (hlb2 : 1 ≤ tagCount crossings 19)
    (hub0 : tagCount crossings 4 ≤ 0)
    (hub1 : tagCount crossings 10 ≤ 0)
    (hub2 : tagCount crossings 11 ≤ 0)
    (hub3 : tagCount crossings 12 ≤ 0)
    (hub4 : tagCount crossings 22 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf6 16 (0 : Int)
    [(15, 1, 838), (16, 1, 7945), (19, 1, 409)] [(4, 0, 33), (10, 0, 46), (11, 0, 353), (12, 0, 274), (22, 0, 135)] ?_ ?_ checkLeaf6_singles checkLeaf6_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hlb0
    · exact hlb1
    · exact hlb2
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hub0
    · exact hub1
    · exact hub2
    · exact hub3
    · exact hub4

def fluxLeaf7 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (L (-4)) (L 0)) (L 0)))) (N (N (N (L 0) (N (L (-4)) (L 0))) (N (N (L (-48)) (L 0)) (L 0))) (N (N (N (L (-96)) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L (-10)) (L 0))) (L 0))) (N (N (N (L 0) (N (L (-26)) (L 0))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L (-42)) (L 0))) (N (N (L (-16)) (L 0)) (L 0))) (N (N (N (L 48) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (L (-4)) (L 0)) (L 0)))) (N (N (N (L 0) (N (L (-4)) (L 0))) (N (N (L (-20)) (L 0)) (L 0))) (N (N (N (L 118) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L (-29)) (L 0))) (L 0))) (N (N (N (L 0) (N (L (-10)) (L 0))) (N (N (L 0) (L (-24))) (N (L (-26)) (L 0)))) (N (N (N (L 28) (L (-48))) (L 0)) (N (N (L (-32)) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L (-58)) (L 0))) (N (N (L 0) (L (-48))) (L 0))) (N (N (N (L 0) (L (-74))) (N (L (-48)) (L 0))) (N (N (L (-186)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-202))) (N (L (-96)) (L 0))) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L (-35)) (L 0))) (L 0))) (N (N (N (L 0) (N (L 9) (L 0))) (N (N (L 0) (L (-52))) (N (L (-19)) (L 0)))) (N (N (N (L 0) (L (-100))) (N (L (-48)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 9) (L 0))) (N (N (L 9) (L (-132))) (N (L (-39)) (L 0)))) (N (N (N (L 9) (L (-276))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-756))) (N (L 288) (L 0))) (N (N (L 80) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-26))) (L 0))) (N (N (N (L 0) (L (-170))) (L 0)) (L 0))) (N (N (N (N (L 0) (L 240)) (L 0)) (N (N (L 32) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (L (-4)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 16) (L 0)) (L 0))) (L 0)))) (N (N (N (L 0) (N (L 0) (N (N (L (-4)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 0) (L (-32))) (N (L (-64)) (L 0)))) (N (N (N (L (-10)) (L (-9))) (N (L (-48)) (L 0))) (N (N (L (-80)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 44) (L (-41))) (N (L (-112)) (L 0)))) (N (N (N (L 44) (L (-105))) (N (L (-272)) (L 0))) (N (N (L (-282)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 124) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-48))) (L 0))) (N (N (N (L 48) (L (-7))) (N (L (-135)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 20) (L 0))) (N (N (L 20) (L (-26))) (N (L (-80)) (L 0)))) (N (N (N (L 24) (L (-106))) (N (L 0) (L (-24)))) (N (N (L 0) (L (-3))) (N (L (-12)) (L 0))))) (N (N (N (L 0) (N (L 218) (L (-92)))) (N (N (L 64) (L (-19))) (L 0))) (N (N (N (L 0) (L (-32))) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L (-58))) (L 0))) (N (N (N (L 0) (L 38)) (N (L 103) (L (-48)))) (N (N (L 64) (L (-35))) (L 0)))) (N (N (N (N (L 0) (L 144)) (N (L 90) (L 0))) (N (N (L 32) (L 0)) (L 0))) (L 0))) (N (N (L 0) (N (N (N (L 0) (L 28)) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-106))) (L 0))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L 26)) (L 0))) (N (N (L 0) (N (L 48) (L (-48)))) (N (N (L 55) (L (-7))) (N (L (-20)) (L 0))))) (N (N (N (L 0) (N (L 90) (L (-96)))) (N (N (L 29) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L 4)) (N (L 80) (L 0)))) (N (N (N (L 0) (L 32)) (N (L 67) (L (-124)))) (N (N (L 0) (L (-73))) (L 0)))) (N (N (N (N (L 0) (L 68)) (N (L 42) (L (-192)))) (N (N (L 13) (L 0)) (L 0))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L 48)) (L 0))) (N (N (N (L 0) (L 6)) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-358)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-694)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 192))) (N (N (L 0) (L 20)) (L 0))) (N (N (L 0) (N (L 44) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf7_singles :
    checkLeafSingles fluxLeaf7 4 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf7_pairs :
    checkLeafPairs fluxLeaf7 4 [(16, 2026), (22, 272)] [(4, 42), (10, 32), (11, 60), (14, 35), (21, 44), (23, 8)] = true := by
  decide +kernel

theorem refute_leaf7 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 16)
    (hlb1 : 1 ≤ tagCount crossings 22)
    (hub0 : tagCount crossings 4 ≤ 0)
    (hub1 : tagCount crossings 10 ≤ 0)
    (hub2 : tagCount crossings 11 ≤ 0)
    (hub3 : tagCount crossings 14 ≤ 0)
    (hub4 : tagCount crossings 21 ≤ 0)
    (hub5 : tagCount crossings 23 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf7 4 (0 : Int)
    [(16, 1, 2026), (22, 1, 272)] [(4, 0, 42), (10, 0, 32), (11, 0, 60), (14, 0, 35), (21, 0, 44), (23, 0, 8)] ?_ ?_ checkLeaf7_singles checkLeaf7_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlb0
    · exact hlb1
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hub0
    · exact hub1
    · exact hub2
    · exact hub3
    · exact hub4
    · exact hub5

def fluxLeaf8 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (L 1) (L 0)) (L 0)))) (N (N (N (L 0) (N (L (-12)) (L 0))) (N (N (L (-23)) (L 0)) (L 0))) (N (N (N (L (-47)) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (L 0) (N (N (L (-12)) (L 0)) (L 0)))) (N (N (N (L 0) (N (L (-12)) (L 0))) (N (N (L (-60)) (L 0)) (L 0))) (L 0))) (N (N (N (N (L 0) (N (L (-9)) (L 0))) (L 0)) (N (N (N (L 25) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (L 0) (N (N (N (L 0) (N (L (-7)) (L 0))) (N (N (L (-10)) (L 0)) (L 0))) (L 0)))) (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-12))) (L 0))) (N (N (N (L 0) (L (-24))) (N (L (-4)) (L 0))) (N (N (L (-23)) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L (-13)) (L 0))) (N (N (L 1) (L (-24))) (N (L (-16)) (L 0)))) (N (N (N (L 1) (L (-48))) (N (L (-4)) (L 0))) (N (N (L (-34)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-97))) (N (L (-108)) (L 0))) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-36))) (N (L (-16)) (L 0)))) (N (N (N (L 14) (L (-59))) (N (L (-28)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-59))) (N (L (-48)) (L 0)))) (N (N (N (L 0) (L (-107))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-513))) (N (L 250) (L 0))) (N (N (L 25) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-72))) (L 0))) (N (N (N (L 0) (L (-225))) (L 0)) (L 0))) (N (N (N (N (L 0) (L 119)) (N (L 44) (L 0))) (N (N (L 20) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (N (L 0) (N (L 5) (L 0))) (N (N (L 1) (L 0)) (L 0))) (L 0)))) (N (N (L 0) (N (N (N (L 0) (N (L (-7)) (L 0))) (N (L 0) (N (L (-1)) (L 0)))) (N (N (N (L 0) (L (-4))) (N (L (-41)) (L 0))) (N (N (L (-104)) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L (-23)) (L 0))) (N (N (L (-23)) (L (-3))) (N (L (-25)) (L 0)))) (N (N (N (L (-23)) (L (-48))) (N (L (-154)) (L 0))) (N (N (L (-34)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 48) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (L 12) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 0) (L (-2))) (N (L (-13)) (L 0)))) (N (N (L 0) (N (L (-66)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-16))) (N (L (-89)) (L 0)))) (N (N (N (L 12) (L (-73))) (N (L 0) (L (-12)))) (N (N (L 0) (L (-1))) (N (L (-12)) (L 0))))) (N (N (N (L 0) (N (L 90) (L (-24)))) (N (N (L 64) (L (-15))) (L 0))) (N (N (N (L 0) (L (-12))) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L (-48))) (L 0))) (N (N (L 0) (N (L 13) (L (-23)))) (N (N (L 14) (L (-5))) (L 0)))) (N (N (N (N (L 0) (L 11)) (N (L 50) (L (-62)))) (N (N (L 23) (L (-17))) (L 0))) (N (N (N (L 0) (L (-13))) (N (L (-12)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L (-81)))) (L 0)) (N (N (L 0) (N (L (-13)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-14))) (N (L (-62)) (L 0)))) (L 0))) (N (N (L 0) (N (N (L 0) (N (L 2) (L (-24)))) (N (N (L 0) (L (-5))) (N (L (-11)) (L 0))))) (N (N (N (L 0) (N (L 48) (L (-48)))) (N (N (L 5) (L (-36))) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (N (L 0) (L 14)) (N (L 35) (L (-61)))) (N (N (L 8) (L (-37))) (L 0)))) (N (N (N (N (L 0) (L 25)) (N (L 24) (L (-158)))) (N (N (L 4) (L 0)) (L 0))) (L 0))) (L 0))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-119)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-288)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 97))) (N (N (L 0) (L 49)) (L 0))) (N (N (N (L 0) (L 15)) (L 0)) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf8_singles :
    checkLeafSingles fluxLeaf8 2 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf8_pairs :
    checkLeafPairs fluxLeaf8 2 [(16, 1089), (20, 60)] [(4, 1), (9, 12), (10, 8), (11, 64), (12, 13), (18, 14), (23, 1)] = true := by
  decide +kernel

theorem refute_leaf8 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 16)
    (hlb1 : 1 ≤ tagCount crossings 20)
    (hub0 : tagCount crossings 4 ≤ 0)
    (hub1 : tagCount crossings 9 ≤ 0)
    (hub2 : tagCount crossings 10 ≤ 0)
    (hub3 : tagCount crossings 11 ≤ 0)
    (hub4 : tagCount crossings 12 ≤ 0)
    (hub5 : tagCount crossings 18 ≤ 0)
    (hub6 : tagCount crossings 23 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf8 2 (0 : Int)
    [(16, 1, 1089), (20, 1, 60)] [(4, 0, 1), (9, 0, 12), (10, 0, 8), (11, 0, 64), (12, 0, 13), (18, 0, 14), (23, 0, 1)] ?_ ?_ checkLeaf8_singles checkLeaf8_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlb0
    · exact hlb1
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hub0
    · exact hub1
    · exact hub2
    · exact hub3
    · exact hub4
    · exact hub5
    · exact hub6

def fluxLeaf9 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-48)) (L 0))) (N (N (L (-48)) (L 0)) (L 0)))) (N (N (N (L 0) (N (L (-96)) (L 0))) (N (N (L (-112)) (L 0)) (L 0))) (N (N (N (L (-180)) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L (-17)) (L 0))) (N (N (L (-56)) (L 0)) (L 0)))) (N (N (N (L 0) (N (L (-56)) (L 0))) (N (N (L (-248)) (L 0)) (L 0))) (L 0))) (N (N (L 0) (N (N (N (L 164) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 48) (L 0))) (L 0))) (N (N (L 0) (N (N (L (-71)) (L 0)) (L 0))) (N (N (N (L 389) (L 0)) (L 0)) (L 0))))) (N (N (L 0) (N (N (N (L 0) (N (L (-4)) (L 0))) (N (L 0) (N (L (-59)) (L 0)))) (N (N (N (L 272) (L (-96))) (N (L (-100)) (L 0))) (N (N (L (-152)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 48) (L (-96))) (L 0))) (N (N (N (L 80) (L (-224))) (N (L (-264)) (L 0))) (N (N (L (-528)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-452))) (N (L (-440)) (L 0))) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-127))) (N (L (-123)) (L 0)))) (N (N (N (L 80) (L (-280))) (N (L (-195)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-280))) (N (L (-9)) (L 0)))) (N (N (N (L 0) (L (-472))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-1784))) (N (L 680) (L 0))) (N (N (L 132) (L 0)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (N (L 0) (L (-576))) (L 0)) (L 0))) (N (N (N (N (L 0) (L 468)) (N (L 63) (L 0))) (N (N (L 91) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (N (L 0) (N (L 31) (L 0))) (N (N (L 40) (L 0)) (L 0))) (N (N (N (L 101) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (L 0) (N (N (L 25) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 23) (L (-59))) (N (L (-77)) (L 0)))) (N (N (N (L 96) (L (-29))) (N (L (-208)) (L 0))) (N (N (L (-428)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 4) (L (-45))) (N (L (-173)) (L 0)))) (N (N (N (L 4) (L (-173))) (N (L (-645)) (L 0))) (N (N (L (-516)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 464) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (L 56) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 0) (L (-73))) (N (L (-131)) (L 0)))) (N (N (N (L 96) (L 0)) (N (L (-312)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-68))) (N (L (-312)) (L 0)))) (N (N (N (L 0) (L (-277))) (N (L 0) (L (-25)))) (N (N (L 0) (L (-14))) (N (L (-79)) (L 0))))) (N (N (N (L 0) (N (L 391) (L (-73)))) (N (N (L 256) (L (-64))) (L 0))) (N (N (N (L 0) (L (-57))) (N (L 48) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 32) (L (-89)))) (N (N (L 175) (L (-39))) (L 0)))) (N (N (N (N (L 0) (L 56)) (N (L 231) (L (-233)))) (N (N (L 79) (L (-81))) (L 0))) (N (N (L 0) (N (L (-16)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L (-288)))) (N (L 0) (N (L (-57)) (L 0)))) (N (N (N (L 0) (L 16)) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-96))) (L 0))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L (-32))) (L 0))) (N (N (L 0) (N (L 43) (L (-121)))) (N (N (L 0) (L (-23))) (N (L (-88)) (L 0))))) (N (N (N (L 0) (N (L 188) (L (-233)))) (N (N (L 0) (L (-21))) (L 0))) (N (N (L 0) (N (L 64) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (N (L 0) (L 48)) (N (L 160) (L (-233)))) (N (N (L 72) (L (-199))) (L 0)))) (N (N (N (N (L 0) (L 136)) (N (L 92) (L (-425)))) (N (N (L 8) (L 0)) (L 0))) (L 0))) (N (N (L 0) (N (N (N (L 0) (L 48)) (N (L 48) (L 0))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-857)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-1597)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 452))) (N (L 0) (N (L 16) (L 0)))) (N (N (N (L 0) (L 96)) (N (L 48) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf9_singles :
    checkLeafSingles fluxLeaf9 8 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf9_pairs :
    checkLeafPairs fluxLeaf9 8 [(2, 119), (16, 4589)] [(6, 56), (9, 112), (11, 288), (12, 37), (18, 92), (21, 96), (23, 16)] = true := by
  decide +kernel

theorem refute_leaf9 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 2)
    (hlb1 : 1 ≤ tagCount crossings 16)
    (hub0 : tagCount crossings 6 ≤ 2)
    (hub1 : tagCount crossings 9 ≤ 0)
    (hub2 : tagCount crossings 11 ≤ 0)
    (hub3 : tagCount crossings 12 ≤ 0)
    (hub4 : tagCount crossings 18 ≤ 0)
    (hub5 : tagCount crossings 21 ≤ 0)
    (hub6 : tagCount crossings 23 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf9 8 (0 : Int)
    [(2, 1, 119), (16, 1, 4589)] [(6, 2, 56), (9, 0, 112), (11, 0, 288), (12, 0, 37), (18, 0, 92), (21, 0, 96), (23, 0, 16)] ?_ ?_ checkLeaf9_singles checkLeaf9_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlb0
    · exact hlb1
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hub0
    · exact hub1
    · exact hub2
    · exact hub3
    · exact hub4
    · exact hub5
    · exact hub6

def fluxLeaf10 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-5)) (L 0))) (N (N (L (-21)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L (-4)) (L 0)) (L 0))) (N (N (N (L (-28)) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 48) (L 0))) (N (N (L 24) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 24) (L 0))) (N (N (L (-24)) (L 0)) (L 0))) (L 0))) (N (N (L 0) (N (N (N (L 44) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-1)) (L 0))) (N (N (L (-17)) (L 0)) (L 0)))) (L 0))) (N (N (N (L 0) (N (N (L 0) (N (L 16) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (L (-9))) (L 0))) (N (N (N (L 39) (L (-17))) (N (L (-8)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 24) (L (-17))) (N (L (-1)) (L 0)))) (N (N (N (L 20) (L (-41))) (N (L (-49)) (L 0))) (N (N (L (-24)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-116))) (N (L (-72)) (L 0))) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (L (-12)) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 5) (L 0))) (N (N (L 0) (L (-12))) (N (L (-16)) (L 0)))) (N (N (N (L 0) (L (-40))) (N (L (-32)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 4) (L (-36))) (N (L (-33)) (L 0)))) (N (N (N (L 0) (L (-88))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-288))) (N (L 80) (L 0))) (N (N (L 51) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-36))) (L 0))) (L 0)) (N (N (N (N (L 0) (L 100)) (N (L 84) (L 0))) (N (N (L 24) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-4)) (L 0))) (N (N (L (-24)) (L 0)) (L 0)))) (L 0))) (N (N (N (L 0) (N (N (L 0) (N (L (-4)) (L 0))) (N (N (L (-24)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 0) (L 4)) (N (L (-23)) (L 0)))) (N (N (N (L 0) (L (-12))) (N (L (-64)) (L 0))) (N (N (L (-69)) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L (-5)) (L 0))) (N (N (L 0) (L (-4))) (N (L (-47)) (L 0)))) (N (N (N (L 0) (L (-36))) (N (L (-166)) (L 0))) (N (N (L (-205)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 87) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L (-7)) (L 0))) (N (N (L (-36)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 0) (L (-11))) (N (L (-32)) (L 0)))) (N (N (N (L 0) (L (-19))) (N (L (-94)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-17))) (N (L (-79)) (L 0)))) (N (N (N (L 0) (L (-57))) (N (L 0) (L (-12)))) (N (L 0) (N (L 17) (L 0))))) (N (N (N (L 0) (N (L 79) (L (-29)))) (N (N (L 32) (L 0)) (N (L 8) (L 0)))) (N (N (L 0) (N (L 8) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (N (L 0) (L 5)) (N (L 5) (L (-28)))) (N (N (L 11) (L (-7))) (L 0)))) (N (N (N (N (L 0) (L 4)) (N (L 35) (L (-72)))) (N (N (L 0) (L (-10))) (L 0))) (L 0))) (N (N (N (N (L 0) (N (L 0) (L (-69)))) (L 0)) (N (N (N (L 0) (L 4)) (N (L 4) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-19))) (N (L (-9)) (L 0)))) (L 0))) (N (N (L 0) (N (N (L 0) (N (L 10) (L (-24)))) (N (N (L 32) (L (-3))) (N (L 1) (L 0))))) (N (N (N (L 0) (N (L 29) (L (-68)))) (N (N (L 0) (L (-7))) (L 0))) (N (N (L 0) (N (L 15) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 8) (L (-52)))) (N (N (L 0) (L (-39))) (L 0)))) (N (N (N (L 0) (N (L 1) (L (-125)))) (N (N (L (-16)) (L 0)) (L 0))) (L 0))) (N (N (N (N (L 0) (N (L 0) (L (-177)))) (N (N (L 0) (L 4)) (N (L 4) (L 0)))) (N (N (N (L 0) (L 4)) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-100)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-465)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 116))) (N (N (L 0) (L 29)) (N (L 24) (L 0)))) (N (N (N (L 0) (L 24)) (N (L 5) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf10_singles :
    checkLeafSingles fluxLeaf10 2 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf10_pairs :
    checkLeafPairs fluxLeaf10 2 [(5, 108), (16, 1041)] [(9, 4), (11, 54), (12, 1)] = true := by
  decide +kernel

theorem refute_leaf10 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 5)
    (hlb1 : 1 ≤ tagCount crossings 16)
    (hub0 : tagCount crossings 9 ≤ 0)
    (hub1 : tagCount crossings 11 ≤ 0)
    (hub2 : tagCount crossings 12 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf10 2 (0 : Int)
    [(5, 1, 108), (16, 1, 1041)] [(9, 0, 4), (11, 0, 54), (12, 0, 1)] ?_ ?_ checkLeaf10_singles checkLeaf10_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlb0
    · exact hlb1
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hub0
    · exact hub1
    · exact hub2

end SierksmaThirteen
