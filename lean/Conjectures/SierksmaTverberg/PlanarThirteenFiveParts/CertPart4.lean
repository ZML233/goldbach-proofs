import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts.Canon

namespace SierksmaThirteen

private abbrev L := @BitTrie.leaf Int
private abbrev N := @BitTrie.node Int

def fluxLeaf16 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-12)) (L 0))) (N (N (L (-9)) (L 0)) (L 0)))) (N (N (N (L 0) (N (L (-24)) (L 0))) (L 0)) (N (N (N (L (-24)) (L 0)) (L 0)) (L 0))))) (N (N (L 0) (N (N (N (L 0) (N (L 24) (L 0))) (N (N (L (-24)) (L 0)) (L 0))) (L 0))) (N (N (L 0) (N (N (N (L 48) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (L (-9)) (L 0)) (L 0)))) (L 0))) (N (N (N (L 0) (N (N (L 0) (N (L (-5)) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (L (-12))) (L 0))) (N (N (N (L 45) (L (-24))) (N (L (-8)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 15) (L (-33))) (N (L (-16)) (L 0)))) (N (N (N (L 24) (L (-57))) (N (L (-85)) (L 0))) (N (N (L (-24)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-120))) (N (L (-72)) (L 0))) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L (-21)) (L 0))) (L 0))) (N (N (N (L 0) (N (L (-9)) (L 0))) (N (N (L 0) (L (-21))) (N (L (-5)) (L 0)))) (N (N (N (L 0) (L (-40))) (N (L (-32)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L (-9)) (L 0))) (N (N (L (-9)) (L (-45))) (N (L (-37)) (L 0)))) (N (N (N (L 0) (L (-98))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-477))) (N (L 259) (L 0))) (N (N (L 39) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-45))) (L 0))) (N (N (N (L 0) (L (-189))) (L 0)) (L 0))) (N (N (N (N (L 0) (L 96)) (N (L 93) (L 0))) (N (N (L 24) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 0) (N (L (-15)) (L 0)))) (N (N (L 0) (N (L (-31)) (L 0))) (N (N (L (-72)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 12) (L 0)) (N (L (-47)) (L 0)))) (N (N (N (L 12) (L (-20))) (N (L (-163)) (L 0))) (N (N (L (-29)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 93) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-16))) (N (L (-7)) (L 0)))) (N (N (N (L 0) (L (-19))) (N (L (-108)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-13))) (N (L (-76)) (L 0)))) (N (N (N (L 0) (L (-85))) (N (L 0) (L (-12)))) (N (N (L 0) (L (-5))) (L 0)))) (N (N (N (L 0) (N (L 85) (L (-36)))) (N (N (L 56) (L (-5))) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (N (L 0) (L 7)) (N (L 1) (L (-24)))) (L 0))) (N (N (N (L 0) (N (L 40) (L (-63)))) (N (N (L 0) (L (-32))) (L 0))) (L 0))) (N (N (N (N (L 0) (N (L 0) (L (-72)))) (L 0)) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-24))) (N (L (-2)) (L 0)))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L (-21))) (L 0))) (N (N (L 0) (N (L 0) (L (-24)))) (N (N (L 36) (L (-19))) (L 0)))) (N (N (N (L 0) (N (L 45) (L (-68)))) (N (N (L 16) (L (-29))) (N (L (-8)) (L 0)))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-12))) (N (L 10) (L 0)))) (N (N (N (L 0) (L (-12))) (N (L 26) (L (-48)))) (N (N (L 4) (L (-51))) (L 0)))) (N (N (N (N (L 0) (L (-24))) (N (L 21) (L (-118)))) (L 0)) (L 0))) (N (N (N (L 0) (N (N (L 0) (L 5)) (L 0))) (L 0)) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-96)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-288)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 120))) (N (N (L 0) (L 27)) (N (L 20) (L 0)))) (N (N (N (L 0) (L 15)) (N (L 12) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf16_singles :
    checkLeafSingles fluxLeaf16 2 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf16_pairs :
    checkLeafPairs fluxLeaf16 2 [(4, 96), (16, 1053)] [(9, 9), (10, 40), (12, 40)] = true := by
  decide +kernel

theorem refute_leaf16 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 4)
    (hlb1 : 1 ≤ tagCount crossings 16)
    (hub0 : tagCount crossings 9 ≤ 0)
    (hub1 : tagCount crossings 10 ≤ 0)
    (hub2 : tagCount crossings 12 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf16 2 (0 : Int)
    [(4, 1, 96), (16, 1, 1053)] [(9, 0, 9), (10, 0, 40), (12, 0, 40)] ?_ ?_ checkLeaf16_singles checkLeaf16_pairs (by decide)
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

def fluxLeaf17 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-24)) (L 0))) (L 0))) (N (N (L 0) (N (N (L (-96)) (L 0)) (L 0))) (N (N (N (L (-192)) (L 0)) (L 0)) (L 0))))) (N (L 0) (N (N (L 0) (N (N (N (L 96) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-24)) (L 0))) (L 0))) (N (N (N (L 0) (N (L (-6)) (L 0))) (L 0)) (N (N (N (L 282) (L 0)) (L 0)) (L 0))))) (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-60))) (N (L (-48)) (L 0)))) (N (N (N (L 192) (L (-84))) (N (L (-32)) (L 0))) (N (N (L (-96)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L (-90))) (N (L (-90)) (L 0)))) (N (N (N (L 0) (L (-186))) (N (L (-352)) (L 0))) (N (N (L (-378)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-384))) (N (L (-192)) (L 0))) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L (-6)) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (L (-102))) (L 0))) (N (N (N (L 0) (L (-272))) (N (L (-128)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L (-12)) (L 0))) (N (N (L 0) (L (-186))) (L 0))) (N (N (N (L 0) (L (-656))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-1722))) (N (L 682) (L 0))) (N (N (L 102) (L 0)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (N (L 0) (L (-570))) (L 0)) (L 0))) (N (N (N (N (L 0) (L 480)) (N (L 96) (L 0))) (N (N (L 96) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-12)) (L 0))) (N (N (L 12) (L 0)) (L 0)))) (L 0))) (N (N (N (L 0) (N (N (L 0) (N (L (-12)) (L 0))) (L 0))) (N (N (L 0) (N (L 0) (N (L (-32)) (L 0)))) (N (N (L 0) (N (L (-73)) (L 0))) (N (N (L (-186)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 6) (L (-10))) (N (L (-128)) (L 0)))) (N (N (N (L 0) (L (-128))) (N (L (-288)) (L 0))) (N (N (L (-464)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 384) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (L 6) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 3) (L (-16))) (L 0))) (N (N (N (L 0) (L (-64))) (N (L (-86)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 12) (L 0))) (N (N (L 12) (L (-49))) (L 0))) (N (N (N (L 24) (L (-45))) (N (L 0) (L (-48)))) (N (N (L 0) (L (-19))) (N (L (-54)) (L 0))))) (N (N (N (L 0) (N (L 698) (L (-102)))) (N (N (L 128) (L (-67))) (N (L (-60)) (L 0)))) (N (N (N (L 0) (L (-96))) (N (L (-72)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (N (L 0) (L 10)) (N (L 352) (L (-96)))) (N (N (L 192) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 288)) (N (L 160) (L (-192)))) (N (N (L 96) (L (-128))) (L 0))) (N (N (N (L 0) (L (-108))) (L 0)) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L (-282)))) (N (N (L 0) (L (-192))) (L 0))) (N (N (L 0) (N (L 72) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-96))) (L 0))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L (-102))) (L 0))) (N (N (L 0) (N (L 278) (L (-84)))) (N (N (L 76) (L (-68))) (N (L (-92)) (L 0))))) (N (N (N (L 0) (N (L 260) (L (-202)))) (N (N (L 125) (L (-132))) (L 0))) (N (N (L 0) (N (L 4) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L (-96))) (N (L 192) (L 0)))) (N (N (L 0) (N (L 99) (L (-288)))) (N (N (L 3) (L (-196))) (L 0)))) (N (N (N (L 0) (N (L 90) (L (-394)))) (N (N (L 61) (L (-292))) (L 0))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L 86)) (N (L 74) (L 0)))) (N (N (L 0) (N (L 48) (L 0))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-762)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-1434)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 384))) (N (L 0) (N (L 96) (L 0)))) (N (N (L 0) (N (L 54) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf17_singles :
    checkLeafSingles fluxLeaf17 8 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf17_pairs :
    checkLeafPairs fluxLeaf17 8 [(16, 4308), (23, 288)] [(10, 175), (12, 166)] = true := by
  decide +kernel

theorem refute_leaf17 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 16)
    (hlb1 : 1 ≤ tagCount crossings 23)
    (hub0 : tagCount crossings 10 ≤ 0)
    (hub1 : tagCount crossings 12 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf17 8 (0 : Int)
    [(16, 1, 4308), (23, 1, 288)] [(10, 0, 175), (12, 0, 166)] ?_ ?_ checkLeaf17_singles checkLeaf17_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlb0
    · exact hlb1
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hub0
    · exact hub1

def fluxLeaf18 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (L 0) (N (N (L (-23)) (L 0)) (L 0))) (N (N (N (L (-47)) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (L 0) (N (N (L (-13)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L (-32)) (L 0)) (L 0))) (L 0))) (N (N (L 0) (N (N (N (L 25) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (L (-1)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L (-22)) (L 0)) (L 0))) (L 0)))) (N (N (N (L 0) (N (L 0) (N (N (L (-8)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L (-3)) (L (-12))) (N (L 16) (L 0)))) (N (N (N (L 0) (L (-24))) (N (L (-1)) (L 0))) (N (N (L (-24)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L (-25))) (L 0))) (N (N (N (L 1) (L (-49))) (N (L (-43)) (L 0))) (N (N (L (-49)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-97))) (N (L (-80)) (L 0))) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 36) (L 0))) (N (N (L 12) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 24) (L 0))) (N (N (L 1) (L (-26))) (L 0))) (N (N (N (L (-19)) (L (-50))) (L 0)) (L 0)))) (N (N (N (N (L 0) (N (L 24) (L 0))) (N (N (L 20) (L (-70))) (N (L (-32)) (L 0)))) (N (N (N (L 21) (L (-127))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-470))) (N (L 215) (L 0))) (N (N (L 24) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-69))) (L 0))) (N (N (N (L 0) (L (-182))) (L 0)) (L 0))) (N (N (N (N (L 0) (L 119)) (N (L 45) (L 0))) (N (N (L 5) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (N (L 0) (N (L 2) (L 0))) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 0) (N (N (L (-2)) (L 0)) (L 0)))) (N (N (L 0) (N (L 0) (N (L (-1)) (L 0)))) (N (N (N (L (-19)) (L 0)) (N (L (-24)) (L 0))) (N (N (L (-77)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L (-2))) (N (L (-34)) (L 0)))) (N (N (N (L 0) (L (-34))) (N (L (-138)) (L 0))) (N (N (L (-70)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 48) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 10) (L 0))) (L 0))) (N (N (N (L 0) (N (L 9) (L 0))) (N (N (L (-11)) (L (-1))) (L 0))) (N (N (N (L (-43)) (L 0)) (N (L (-73)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 9) (L 0))) (N (N (L 8) (L 0)) (N (L (-64)) (L 0)))) (N (N (N (L 8) (L (-65))) (N (L 0) (L (-11)))) (N (N (L 0) (L 4)) (N (L (-2)) (L 0))))) (N (N (N (L 0) (N (L 107) (L (-12)))) (N (N (L 61) (L (-11))) (L 0))) (N (N (N (L 0) (L (-20))) (N (L (-1)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L (-29))) (L 0))) (N (N (N (L 0) (L 9)) (N (L 44) (L (-20)))) (N (N (L 36) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 39)) (N (L 59) (L (-36)))) (N (N (L 12) (L (-25))) (L 0))) (L 0))) (N (N (N (N (L 0) (N (L 0) (L (-41)))) (L 0)) (N (N (L 0) (N (L (-3)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (N (L (-29)) (L 0)))) (L 0))) (N (N (L 0) (N (N (L 0) (N (L 20) (L (-22)))) (N (N (L 53) (L 0)) (N (L (-11)) (L 0))))) (N (N (N (L 0) (N (L 47) (L (-45)))) (N (N (L 21) (L (-24))) (N (L (-9)) (L 0)))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L 1)) (N (L 29) (L 0)))) (N (N (N (L 0) (L 3)) (N (L 45) (L (-46)))) (N (N (L 21) (L (-32))) (L 0)))) (N (N (N (N (L 0) (L 24)) (N (L 23) (L (-122)))) (N (N (L 5) (L 0)) (L 0))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L 9)) (L 0))) (N (N (L 0) (N (L (-3)) (L 0))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-119)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-288)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 97))) (N (N (L 0) (L 37)) (N (L (-1)) (L 0)))) (N (N (L 0) (N (L (-14)) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf18_singles :
    checkLeafSingles fluxLeaf18 2 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf18_pairs :
    checkLeafPairs fluxLeaf18 2 [(14, 103), (16, 1046)] [(10, 48), (12, 48)] = true := by
  decide +kernel

theorem refute_leaf18 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 14)
    (hlb1 : 1 ≤ tagCount crossings 16)
    (hub0 : tagCount crossings 10 ≤ 0)
    (hub1 : tagCount crossings 12 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf18 2 (0 : Int)
    [(14, 1, 103), (16, 1, 1046)] [(10, 0, 48), (12, 0, 48)] ?_ ?_ checkLeaf18_singles checkLeaf18_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlb0
    · exact hlb1
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hub0
    · exact hub1

def fluxLeaf19 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (N (L 0) (N (L (-1)) (L 0))) (N (N (L (-24)) (L 0)) (L 0))) (N (N (N (L (-48)) (L 0)) (L 0)) (L 0))))) (N (L 0) (N (N (N (L 0) (N (N (L (-45)) (L 0)) (L 0))) (N (N (N (L 24) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (L 0) (N (N (N (L 0) (N (L (-1)) (L 0))) (N (N (L (-16)) (L 0)) (L 0))) (L 0)))) (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-12))) (L 0))) (N (N (N (L 24) (L (-24))) (L 0)) (N (N (L (-24)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L (-44))) (N (L (-4)) (L 0)))) (N (N (N (L 0) (L (-48))) (N (L (-64)) (L 0))) (N (N (L (-40)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-141))) (N (L (-48)) (L 0))) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-25))) (N (L (-4)) (L 0)))) (N (N (N (L 0) (L (-61))) (N (L (-24)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-64))) (N (L (-36)) (L 0)))) (N (N (N (L 20) (L (-157))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-477))) (N (L 224) (L 0))) (N (N (L 69) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-72))) (L 0))) (N (N (N (L 0) (L (-144))) (L 0)) (L 0))) (N (N (N (N (L 0) (L 120)) (N (L 72) (L 0))) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (L 20) (L 0)) (L 0)))) (L 0))) (N (N (N (L 0) (N (L 0) (N (N (L 20) (L 0)) (L 0)))) (N (N (L 0) (N (L 0) (N (L (-16)) (L 0)))) (N (N (N (L (-24)) (L 0)) (N (L (-29)) (L 0))) (N (N (L (-3)) (L 0)) (L 0))))) (N (N (N (L 0) (N (L 0) (N (L (-40)) (L 0)))) (N (N (N (L 24) (L (-40))) (N (L (-152)) (L 0))) (N (N (L (-64)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 72) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (L 21) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 10) (L 0)) (L 0))) (N (N (N (L 0) (L (-20))) (N (L (-72)) (L 0))) (L 0)))) (N (N (N (L 0) (N (L 0) (N (L (-72)) (L 0)))) (N (N (N (L 12) (L (-72))) (N (L 0) (L (-12)))) (N (L 0) (N (L (-1)) (L 0))))) (N (N (N (L 0) (N (L 96) (L (-21)))) (N (N (L 32) (L (-16))) (L 0))) (N (N (N (L 0) (L (-24))) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (N (L 0) (L 11)) (N (L 35) (L (-24)))) (N (N (L 31) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 72)) (N (L 56) (L (-45)))) (N (N (L 13) (L (-40))) (N (L (-7)) (L 0)))) (N (N (N (L 0) (L (-9))) (L 0)) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-45))) (L 0))) (N (N (N (L 0) (L (-1))) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (N (L (-11)) (L 0)))) (L 0))) (N (N (L 0) (N (N (L 0) (N (L 16) (L (-24)))) (N (N (L 24) (L (-21))) (N (L (-13)) (L 0))))) (N (N (N (L 0) (N (L 40) (L (-45)))) (N (N (L 28) (L (-32))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (N (L 48) (L 0)))) (N (N (N (L 0) (L 8)) (N (L 28) (L (-56)))) (N (N (L 0) (L (-32))) (L 0)))) (N (N (N (N (L 0) (L 4)) (N (L 4) (L (-104)))) (N (N (L 5) (L 0)) (L 0))) (L 0))) (N (N (N (L 0) (N (L 0) (N (L 12) (L 0)))) (N (N (N (L 0) (L (-21))) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-120)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-288)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 96))) (N (L 0) (N (L 9) (L 0)))) (N (N (N (L 0) (L (-24))) (L 0)) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf19_singles :
    checkLeafSingles fluxLeaf19 2 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf19_pairs :
    checkLeafPairs fluxLeaf19 2 [(16, 1053), (18, 96)] [(9, 20), (10, 40), (12, 47)] = true := by
  decide +kernel

theorem refute_leaf19 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 16)
    (hlb1 : 1 ≤ tagCount crossings 18)
    (hub0 : tagCount crossings 9 ≤ 0)
    (hub1 : tagCount crossings 10 ≤ 0)
    (hub2 : tagCount crossings 12 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf19 2 (0 : Int)
    [(16, 1, 1053), (18, 1, 96)] [(9, 0, 20), (10, 0, 40), (12, 0, 47)] ?_ ?_ checkLeaf19_singles checkLeaf19_pairs (by decide)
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

def fluxLeaf20 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-18)) (L 0))) (L 0))) (N (N (N (L 0) (N (L (-18)) (L 0))) (N (N (L (-48)) (L 0)) (L 0))) (N (N (N (L (-96)) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L (-18)) (L 0))) (L 0))) (N (N (L 0) (N (N (L (-96)) (L 0)) (L 0))) (L 0))) (N (N (L 0) (N (N (N (L 48) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-6)) (L 0))) (L 0))) (N (N (N (L 0) (N (L (-18)) (L 0))) (L 0)) (L 0)))) (N (N (N (L 0) (N (N (L 0) (N (L (-4)) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (L (-30))) (L 0))) (N (N (N (L 0) (L (-30))) (N (L (-32)) (L 0))) (N (N (L (-48)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 30) (L 0)) (N (L (-4)) (L 0)))) (N (N (N (L 0) (L (-66))) (N (L (-80)) (L 0))) (N (N (L (-48)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-192))) (N (L (-192)) (L 0))) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L (-36)) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (L (-66))) (L 0))) (N (N (N (L 0) (L (-114))) (N (L (-11)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L (-18)) (L 0))) (N (N (L (-10)) (L (-114))) (N (L (-56)) (L 0)))) (N (N (N (L 0) (L (-210))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-1026))) (N (L 528) (L 0))) (N (N (L 78) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-162))) (L 0))) (N (N (N (L 0) (L (-450))) (L 0)) (L 0))) (N (N (N (N (L 0) (L 240)) (N (L 96) (L 0))) (N (N (L 48) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (L 0) (N (N (L 18) (L 0)) (L 0))) (N (N (N (L 18) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L (-6)) (L 0))) (L 0))) (N (N (L 0) (N (N (L 2) (L (-14))) (N (L (-47)) (L 0)))) (N (N (N (L 18) (L (-4))) (N (L (-67)) (L 0))) (N (N (L (-192)) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L (-18)) (L 0))) (N (N (L 18) (L 0)) (N (L (-107)) (L 0)))) (N (N (N (L 0) (L (-68))) (N (L (-318)) (L 0))) (N (N (L (-48)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 96) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (L 18) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 12) (L 0))) (N (N (L 18) (L (-30))) (N (L (-15)) (L 0)))) (N (N (N (L 0) (L (-43))) (N (L (-170)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L (-12)) (L 0))) (N (N (L 0) (L (-29))) (N (L (-131)) (L 0)))) (N (N (N (L 6) (L (-171))) (N (L 0) (L (-36)))) (N (N (L 0) (L (-18))) (N (L (-24)) (L 0))))) (N (N (N (L 0) (N (L 178) (L (-84)))) (N (N (L 160) (L (-34))) (N (L (-12)) (L 0)))) (N (N (N (L 0) (L (-66))) (N (L (-24)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L (-114))) (L 0))) (N (N (L 0) (N (L 5) (L (-48)))) (L 0))) (N (N (N (N (L 0) (L 48)) (N (L 80) (L (-126)))) (N (N (L 32) (L (-80))) (L 0))) (N (N (N (L 0) (L (-66))) (N (L 42) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L (-144)))) (L 0)) (N (N (N (L 0) (L (-18))) (N (L 30) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-30))) (N (L (-96)) (L 0)))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L (-36))) (L 0))) (N (N (L 0) (N (L 0) (L (-48)))) (N (N (L 79) (L (-29))) (N (L (-48)) (L 0))))) (N (N (N (L 0) (N (L 98) (L (-144)))) (N (N (L 64) (L (-54))) (N (L (-12)) (L 0)))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-48))) (L 0))) (N (N (L 0) (N (L 48) (L (-144)))) (N (N (L 15) (L (-93))) (L 0)))) (N (N (N (N (L 0) (L 66)) (N (L 50) (L (-336)))) (N (N (L 32) (L (-18))) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (N (L 6) (L 0))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-240)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-576)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 192))) (N (N (L 0) (L 96)) (N (L 48) (L 0)))) (N (N (N (L 0) (L 30)) (N (L 30) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf20_singles :
    checkLeafSingles fluxLeaf20 4 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf20_pairs :
    checkLeafPairs fluxLeaf20 4 [(9, 120), (16, 2178)] [(8, 30), (10, 85), (12, 109), (17, 18)] = true := by
  decide +kernel

theorem refute_leaf20 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 9)
    (hlb1 : 1 ≤ tagCount crossings 16)
    (hub0 : tagCount crossings 8 ≤ 0)
    (hub1 : tagCount crossings 10 ≤ 0)
    (hub2 : tagCount crossings 12 ≤ 0)
    (hub3 : tagCount crossings 17 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf20 4 (0 : Int)
    [(9, 1, 120), (16, 1, 2178)] [(8, 0, 30), (10, 0, 85), (12, 0, 109), (17, 0, 18)] ?_ ?_ checkLeaf20_singles checkLeaf20_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlb0
    · exact hlb1
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hub0
    · exact hub1
    · exact hub2
    · exact hub3

def fluxLeaf21 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-36)) (L 0))) (L 0))) (N (N (L 0) (N (N (L (-72)) (L 0)) (L 0))) (N (N (N (L (-144)) (L 0)) (L 0)) (L 0))))) (N (N (L 0) (N (N (L 0) (N (N (L (-144)) (L 0)) (L 0))) (L 0))) (N (N (L 0) (N (N (N (L 72) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-36)) (L 0))) (L 0))) (N (N (N (L 0) (N (L (-15)) (L 0))) (N (N (L (-3)) (L 0)) (L 0))) (L 0)))) (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-36))) (N (L (-30)) (L 0)))) (N (N (N (L 0) (L (-72))) (N (L (-27)) (L 0))) (N (N (L (-72)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 60) (L (-3))) (N (L (-22)) (L 0)))) (N (N (N (L 0) (L (-75))) (N (L (-120)) (L 0))) (N (N (L (-84)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-288))) (N (L (-288)) (L 0))) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-87))) (N (L (-22)) (L 0)))) (N (N (N (L 19) (L (-159))) (N (L (-8)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-147))) (N (L (-118)) (L 0)))) (N (N (N (L 0) (L (-291))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-1494))) (N (L 771) (L 0))) (N (N (L 141) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-207))) (L 0))) (N (N (N (L 0) (L (-630))) (L 0)) (L 0))) (N (N (N (N (L 0) (L 360)) (N (L 135) (L 0))) (N (N (L 72) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-36)) (L 0))) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-24))) (N (L (-48)) (L 0)))) (N (N (N (L 0) (L (-24))) (N (L (-117)) (L 0))) (N (N (L (-279)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L (-19))) (N (L (-149)) (L 0)))) (N (N (N (L 0) (L (-120))) (N (L (-490)) (L 0))) (N (N (L (-84)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 144) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (N (L 27) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 0) (L (-12))) (N (L (-21)) (L 0)))) (N (N (N (L 0) (L (-34))) (N (L (-250)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-57))) (N (L (-209)) (L 0)))) (N (N (N (L 0) (L (-253))) (N (L 0) (L (-36)))) (N (N (L 0) (L (-12))) (N (L (-63)) (L 0))))) (N (N (N (L 0) (N (L 245) (L (-72)))) (N (N (L 240) (L (-72))) (N (L (-48)) (L 0)))) (N (N (N (L 0) (L (-72))) (N (L (-72)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L (-144))) (L 0))) (N (N (L 0) (N (L 29) (L (-60)))) (L 0))) (N (N (N (N (L 0) (L 72)) (N (L 123) (L (-204)))) (N (N (L 69) (L (-99))) (L 0))) (N (N (N (L 0) (L (-84))) (N (L 48) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L (-207)))) (L 0)) (N (N (L 0) (N (L 36) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-63))) (N (L (-163)) (L 0)))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L (-3))) (N (L 12) (L 0)))) (N (N (L 0) (N (L 0) (L (-48)))) (N (N (L 122) (L 0)) (N (L (-44)) (L 0))))) (N (N (N (L 0) (N (L 137) (L (-173)))) (N (N (L 69) (L (-70))) (N (L (-29)) (L 0)))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-72))) (L 0))) (N (N (L 0) (N (L 99) (L (-204)))) (N (N (L 26) (L (-96))) (L 0)))) (N (N (N (N (L 0) (L 72)) (N (L 65) (L (-492)))) (N (N (L 21) (L (-2))) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (N (L 36) (L 0))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-360)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-864)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 144)) (N (L 53) (L 0)))) (N (N (N (L 0) (L 72)) (N (L 36) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf21_singles :
    checkLeafSingles fluxLeaf21 6 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf21_pairs :
    checkLeafPairs fluxLeaf21 6 [(9, 189), (16, 3222), (17, 36)] [(10, 108), (12, 168)] = true := by
  decide +kernel

theorem refute_leaf21 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 9)
    (hlb1 : 1 ≤ tagCount crossings 16)
    (hlb2 : 1 ≤ tagCount crossings 17)
    (hub0 : tagCount crossings 10 ≤ 0)
    (hub1 : tagCount crossings 12 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf21 6 (0 : Int)
    [(9, 1, 189), (16, 1, 3222), (17, 1, 36)] [(10, 0, 108), (12, 0, 168)] ?_ ?_ checkLeaf21_singles checkLeaf21_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hlb0
    · exact hlb1
    · exact hlb2
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hub0
    · exact hub1

end SierksmaThirteen
