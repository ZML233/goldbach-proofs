import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts.Canon

namespace SierksmaThirteen

private abbrev L := @BitTrie.leaf Int
private abbrev N := @BitTrie.node Int

def fluxLeaf22 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (L 0) (N (N (L 0) (N (N (L (-48)) (L 0)) (L 0))) (N (N (N (L (-96)) (L 0)) (L 0)) (L 0))))) (N (N (L 0) (N (N (L 0) (N (N (L (-48)) (L 0)) (L 0))) (L 0))) (N (N (N (L 0) (N (N (L (-138)) (L 0)) (L 0))) (N (N (N (L 48) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-24))) (N (L (-6)) (L 0)))) (N (N (N (L 96) (L (-32))) (N (L (-16)) (L 0))) (N (N (L (-48)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 42) (L 0)) (N (L (-6)) (L 0)))) (N (N (N (L 0) (L (-48))) (N (L (-176)) (L 0))) (N (N (L (-54)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-330))) (N (L (-144)) (L 0))) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L (-18)) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (L (-48))) (N (L (-6)) (L 0)))) (N (N (N (L 0) (L (-96))) (N (L (-64)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-96))) (N (L (-70)) (L 0)))) (N (N (N (L 0) (L (-240))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-996))) (N (L 516) (L 0))) (N (N (L 234) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-138))) (L 0))) (N (N (N (L 0) (L (-282))) (L 0)) (L 0))) (N (N (N (N (L 0) (L 240)) (N (L 186) (L 0))) (N (N (L 48) (L 0)) (L 0))) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-22))) (N (L (-48)) (L 0)))) (N (N (L 0) (N (L (-80)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 10) (L 0)) (N (L (-96)) (L 0)))) (N (N (N (L 0) (L (-64))) (N (L (-325)) (L 0))) (N (N (L (-54)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 192) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-26))) (N (L (-32)) (L 0)))) (N (N (N (L 0) (L (-32))) (N (L (-181)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 24) (L 0))) (N (N (L 24) (L (-26))) (N (L (-149)) (L 0)))) (N (N (N (L 24) (L (-165))) (N (L 0) (L (-24)))) (N (N (L 0) (L (-3))) (N (L (-24)) (L 0))))) (N (N (N (L 0) (N (L 165) (L (-58)))) (N (N (L 112) (L (-31))) (N (L (-24)) (L 0)))) (N (N (N (L 0) (L (-42))) (N (L (-24)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 5) (L (-42)))) (N (N (L 4) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 96)) (N (L 80) (L (-138)))) (N (N (L 48) (L (-64))) (L 0))) (N (N (N (L 0) (L (-42))) (N (L 54) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-48))) (L 0))) (N (N (L 0) (N (L 48) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-48))) (L 0))) (L 0))) (N (N (N (L 0) (N (N (L 0) (L (-16))) (L 0))) (N (N (L 0) (N (L 0) (L (-48)))) (N (N (L 37) (L (-16))) (N (L (-16)) (L 0))))) (N (N (N (L 0) (N (L 85) (L (-138)))) (N (N (L 59) (L (-42))) (L 0))) (N (N (L 0) (N (L 32) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L (-48))) (N (L 48) (L 0)))) (N (N (L 0) (N (L 53) (L (-138)))) (N (N (L 31) (L (-80))) (L 0)))) (N (N (N (N (L 0) (L 48)) (N (L 37) (L (-234)))) (N (N (L 27) (L (-5))) (L 0))) (L 0))) (N (N (L 0) (N (N (L 0) (N (L 32) (L 0))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-240)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-576)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L 192))) (N (L 0) (N (L 42) (L 0)))) (N (N (N (L 0) (L 48)) (N (L 42) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf22_singles :
    checkLeafSingles fluxLeaf22 4 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf22_pairs :
    checkLeafPairs fluxLeaf22 4 [(8, 24), (9, 126), (16, 2148)] [(10, 86), (12, 90)] = true := by
  decide +kernel

theorem refute_leaf22 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 8)
    (hlb1 : 1 ≤ tagCount crossings 9)
    (hlb2 : 1 ≤ tagCount crossings 16)
    (hub0 : tagCount crossings 10 ≤ 0)
    (hub1 : tagCount crossings 12 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf22 4 (0 : Int)
    [(8, 1, 24), (9, 1, 126), (16, 1, 2148)] [(10, 0, 86), (12, 0, 90)] ?_ ?_ checkLeaf22_singles checkLeaf22_pairs (by decide)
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

def fluxLeaf23 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L (-10)) (L 0))) (N (N (L (-72)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L (-72)) (L 0)) (L 0))) (N (N (N (L (-144)) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (L 0) (N (N (L (-70)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L (-110)) (L 0)) (L 0))) (L 0))) (N (N (N (L 0) (N (N (L (-144)) (L 0)) (L 0))) (N (N (N (L 72) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (L 0) (N (N (L 0) (N (N (L (-72)) (L 0)) (L 0))) (L 0)))) (N (N (N (L 0) (N (L 0) (N (N (L (-40)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 0) (L (-26))) (N (L (-48)) (L 0)))) (N (N (N (L 0) (L (-72))) (L 0)) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-72))) (N (L (-199)) (L 0)))) (N (N (N (L 0) (L (-144))) (L 0)) (N (N (L (-144)) (L 0)) (L 0)))) (N (N (N (N (L 0) (L (-432))) (N (L (-199)) (L 0))) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-72))) (N (L (-136)) (L 0)))) (N (N (N (L 103) (L (-144))) (N (L (-72)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-176))) (N (L (-40)) (L 0)))) (N (N (N (L 72) (L (-377))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-1008))) (N (L 288) (L 0))) (N (N (L 216) (L 0)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-104))) (L 0))) (L 0)) (N (N (N (N (L 0) (L 360)) (N (L 120) (L 0))) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-44))) (N (L (-72)) (L 0)))) (N (N (N (L 0) (L (-96))) (N (L (-120)) (L 0))) (N (N (L (-72)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L (-96))) (N (L (-218)) (L 0)))) (N (N (N (L 0) (L (-192))) (N (L (-353)) (L 0))) (N (N (L (-593)) (L 0)) (L 0)))) (N (N (L 0) (N (N (L 103) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L (-72))) (N (L (-120)) (L 0)))) (N (N (N (L 0) (L (-26))) (N (L (-98)) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L (-46))) (L 0))) (N (N (N (L 26) (L (-113))) (N (L 0) (L (-36)))) (N (N (L 0) (L (-48))) (N (L (-20)) (L 0))))) (N (N (N (L 0) (N (L 408) (L (-72)))) (N (N (L 230) (L (-8))) (N (L (-10)) (L 0)))) (N (N (N (L 0) (L (-32))) (N (L (-10)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L (-56))) (L 0))) (N (N (L 0) (N (L 160) (L (-72)))) (N (N (L 0) (L (-62))) (N (L (-46)) (L 0))))) (N (N (N (N (L 0) (L 89)) (N (L 192) (L (-144)))) (N (N (L 72) (L (-86))) (N (L (-6)) (L 0)))) (L 0))) (N (N (L 0) (N (N (L 0) (N (L 26) (L 0))) (L 0))) (L 0))))) (N (N (N (L 0) (N (N (N (L 0) (N (L 0) (N (L 15) (L 0)))) (N (N (L 0) (N (L 193) (L (-72)))) (N (N (L 99) (L (-32))) (N (L (-74)) (L 0))))) (N (N (N (L 0) (N (L 110) (L (-185)))) (N (N (L 102) (L (-26))) (N (L (-74)) (L 0)))) (N (N (L 0) (N (L (-33)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (L 104) (L 0)))) (N (N (L 0) (N (L 160) (L (-144)))) (N (N (L 72) (L (-128))) (L 0)))) (N (N (N (N (L 0) (L 32)) (N (L 38) (L (-344)))) (N (N (L 48) (L (-39))) (L 0))) (N (N (L 0) (N (L 70) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L (-320)))) (N (N (L 0) (L 57)) (L 0))) (N (N (L 0) (N (L 36) (L 0))) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L (-360)))) (L 0))) (N (N (N (L 0) (N (L 0) (L (-1184)))) (L 0)) (N (N (L 0) (N (L 46) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 113)) (N (L 41) (L 0)))) (N (N (L 0) (N (L 36) (L 0))) (L 0))) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf23_singles :
    checkLeafSingles fluxLeaf23 6 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf23_pairs :
    checkLeafPairs fluxLeaf23 6 [(12, 391), (16, 3056)] [] = true := by
  decide +kernel

theorem refute_leaf23 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 12)
    (hlb1 : 1 ≤ tagCount crossings 16)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf23 6 (0 : Int)
    [(12, 1, 391), (16, 1, 3056)] [] ?_ ?_ checkLeaf23_singles checkLeaf23_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlb0
    · exact hlb1
  · intro x hx; simp at hx

def fluxLeaf24 : BitTrie Int :=
  N (N (N (L 0) (N (N (L 0) (N (L 0) (N (L 0) (N (N (N (L 144) (L 0)) (L 0)) (L 0))))) (N (N (L 0) (N (N (N (L 0) (N (L (-21)) (L 0))) (N (N (L (-47)) (L 0)) (L 0))) (L 0))) (N (N (N (N (L 0) (N (L (-45)) (L 0))) (N (N (L (-95)) (L 0)) (L 0))) (N (N (N (L (-167)) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (L 0) (N (L 0) (N (L 0) (N (N (N (L 72) (L 0)) (L 0)) (L 0))))) (N (N (L 0) (N (L 0) (N (N (N (L 24) (L 0)) (L 0)) (L 0)))) (L 0))) (N (N (L 0) (N (N (L 0) (N (N (N (L 0) (L (-22))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-70))) (L 0)) (L 0)) (L 0)))) (N (N (N (N (L 0) (N (N (L 0) (L (-24))) (L 0))) (N (N (N (L 0) (L (-70))) (L 0)) (L 0))) (N (N (N (N (L 0) (L (-72))) (L 0)) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (L 0) (N (L 0) (N (N (N (L 24) (L 0)) (L 0)) (L 0))))) (L 0)) (N (L 0) (N (L 0) (N (N (N (N (L 0) (N (L 0) (L (-22)))) (L 0)) (L 0)) (L 0))))) (N (N (L 0) (N (L 0) (N (N (N (N (L 0) (N (L 0) (L (-48)))) (L 0)) (L 0)) (L 0)))) (N (N (N (L 0) (N (N (N (L 0) (N (L 0) (L (-25)))) (L 0)) (L 0))) (N (N (N (N (L 0) (N (L 0) (L (-95)))) (L 0)) (L 0)) (L 0))) (L 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf24_singles :
    checkLeafSingles fluxLeaf24 2 (0 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf24_pairs :
    checkLeafPairs fluxLeaf24 2 [(6, 383)] [] = true := by
  decide +kernel

theorem refute_leaf24 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 3 ≤ tagCount crossings 6)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf24 2 (0 : Int)
    [(6, 3, 383)] [] ?_ ?_ checkLeaf24_singles checkLeaf24_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x; exact hlb0
  · intro x hx; simp at hx

def fluxLeaf25 : BitTrie Int :=
  N (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (N (L 0) (N (L 0) (L 580)))))) (N (N (L 0) (N (L 0) (N (L 0) (N (L 0) (L 580))))) (N (N (L 0) (N (L 0) (N (L 0) (L 580)))) (N (N (L 0) (N (L 0) (L 580))) (N (N (L 0) (L 580)) (N (L 613) (L 237))))))) (N (N (N (L 0) (N (L 0) (N (L 0) (N (L 0) (L 580))))) (N (N (L 0) (N (L 0) (N (L 0) (L 580)))) (N (N (L 0) (N (L 0) (L 580))) (N (N (L 0) (L 580)) (N (L 613) (L 237)))))) (N (N (N (L 0) (N (L 0) (N (L 0) (L 580)))) (N (N (L 0) (N (L 0) (L 580))) (N (N (L 144) (L 580)) (N (L 613) (L 237))))) (N (N (N (L 0) (N (L 0) (L 580))) (N (N (L 144) (L 580)) (N (L 613) (L 237)))) (N (N (N (L 432) (L 772)) (N (L 576) (L 307))) (N (N (L 579) (L 695)) (N (L 236) (L 144)))))))) (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 70)))) (N (N (L 0) (N (L 0) (L 70))) (N (N (L 0) (L 70)) (N (L 70) (L 580))))) (N (N (N (L 0) (N (L 0) (L 70))) (N (N (L 0) (L 70)) (N (L 70) (L 580)))) (N (N (N (L 0) (L 70)) (N (L 144) (L 580))) (N (N (L 144) (L 580)) (N (L 613) (L 237)))))) (N (N (N (N (L 0) (N (L 0) (L 70))) (N (N (L 0) (L 70)) (N (L 70) (L 580)))) (N (N (L 0) (N (L 0) (L 580))) (N (N (L 0) (L 580)) (N (L 613) (L 237))))) (N (N (N (L 0) (N (L 0) (L 580))) (N (N (L 0) (L 580)) (N (L 613) (L 237)))) (N (N (N (L 0) (L 772)) (N (L 576) (L 307))) (N (N (L 579) (L 695)) (N (L 236) (L 144))))))) (N (N (N (N (L 0) (N (L 0) (N (L 118) (L 580)))) (N (N (L 0) (N (L 0) (L 580))) (N (N (L 0) (L 580)) (N (L 613) (L 237))))) (N (N (N (N (L 0) (L 203)) (N (L 0) (L 580))) (N (N (L 0) (L 580)) (N (L 650) (L 237)))) (N (N (N (L 0) (L 628)) (N (L 576) (L 307))) (N (N (L 782) (L 695)) (N (L 236) (L 144)))))) (N (N (N (N (L 0) (N (L 0) (L 580))) (N (N (L 0) (L 580)) (N (L 676) (L 237)))) (N (N (N (L 0) (L 712)) (N (L 580) (L 307))) (N (N (L 384) (L 695)) (N (L 306) (L 144))))) (N (N (N (N (L (-432)) (L 864)) (N (L 676) (L 267))) (N (N (L 0) (L 422)) (N (L 232) (L 74)))) (N (N (N (L 0) (L 576)) (N (L 0) (L 37))) (L 0))))))) (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (N (L 0) (L 617))))) (N (N (L 0) (N (L 0) (N (L 0) (L 617)))) (N (N (L 0) (N (L 0) (L 617))) (N (N (L 0) (L 617)) (N (L 731) (L 237)))))) (N (N (N (L 0) (N (L 0) (N (L 0) (L 617)))) (N (N (L 0) (N (L 0) (L 617))) (N (N (L 0) (L 617)) (N (L 731) (L 237))))) (N (N (N (L 0) (N (L 0) (L 617))) (N (N (L 0) (L 543)) (N (L 613) (L 237)))) (N (N (N (L 0) (L 595)) (N (L 576) (L 307))) (N (N (L 782) (L 695)) (N (L 236) (L 144))))))) (N (N (N (N (L 0) (N (L 0) (N (L 37) (L 580)))) (N (N (L 0) (N (L 0) (L 580))) (N (N (L 0) (L 580)) (N (L 650) (L 237))))) (N (N (N (L 0) (N (L 0) (L 569))) (N (N (L 0) (L 436)) (N (L 458) (L 237)))) (N (N (N (L 0) (L 340)) (N (L 288) (L 307))) (N (N (L 494) (L 695)) (N (L 236) (L 144)))))) (N (N (N (N (L 0) (N (L 0) (L 569))) (N (N (L 0) (L 292)) (N (L 292) (L 237)))) (N (N (N (L 0) (L 136)) (N (L 819) (L 307))) (N (N (L 384) (L 695)) (N (L 306) (L 144))))) (N (N (N (N (L (-432)) (L 0)) (N (L 435) (L 267))) (N (N (L 0) (L 422)) (N (L 232) (L 74)))) (N (N (N (L (-288)) (L 576)) (N (L 0) (L 37))) (L 0)))))) (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 654)))) (N (N (N (L 0) (L 118)) (N (L 0) (L 654))) (N (N (L 0) (L 536)) (N (L 768) (L 237))))) (N (N (N (L 0) (N (L 0) (L 477))) (N (N (L 0) (L 248)) (N (L 384) (L 237)))) (N (N (N (L 0) (L 52)) (N (L 0) (L 307))) (N (N (L 0) (L 695)) (N (L 236) (L 144)))))) (N (N (N (N (N (L 0) (L 144)) (N (L 0) (L 658))) (N (N (L 0) (L 248)) (N (L 0) (L 237)))) (N (N (N (L 0) (L (-300))) (N (L 339) (L 381))) (N (N (L 0) (L 658)) (N (L 188) (L 144))))) (N (N (N (N (L (-288)) (L (-388))) (N (L (-53)) (L 385))) (N (N (L (-56)) (L 422)) (N (L 232) (L 74)))) (N (N (N (L (-440)) (L 373)) (N (L 0) (L 37))) (L 0))))) (N (N (N (N (N (L 0) (N (L 0) (L 1056))) (N (N (L (-155)) (L 192)) (N (L 0) (L 237)))) (N (N (N (L (-144)) (L (-52))) (N (L (-51)) (L 381))) (N (N (L 0) (L 592)) (N (L 170) (L 144))))) (N (N (N (N (L (-144)) (L (-528))) (N (L (-627)) (L 674))) (N (N (L (-288)) (L 278)) (N (L 52) (L 74)))) (N (N (N (L (-576)) (L 192)) (N (L 0) (L 37))) (L 0)))) (N (N (N (N (N (L (-144)) (L (-1392))) (N (L (-1156)) (L 810))) (N (N (L (-576)) (L 192)) (N (L 52) (L 118)))) (N (N (N (L (-576)) (L 144)) (L 0)) (N (N (L 0) (L 37)) (L 0)))) (N (N (N (N (L (-576)) (L 0)) (L 0)) (L 0)) (L 0))))))) (N (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (N (L 0) (L 229))))) (N (N (L 0) (N (L 0) (N (L 0) (L 229)))) (N (N (L 0) (N (L 0) (L 229))) (N (N (L 0) (L 229)) (N (L 576) (L 274)))))) (N (N (N (L 0) (N (L 0) (N (L 74) (L 229)))) (N (N (L 0) (N (L 0) (L 229))) (N (N (L 0) (L 229)) (N (L 576) (L 274))))) (N (N (N (N (L 0) (L 118)) (N (L 0) (L 229))) (N (N (L 0) (L 266)) (N (L 576) (L 274)))) (N (N (N (L 0) (L 384)) (N (L 972) (L 344))) (N (N (L 1400) (L 658)) (N (L 236) (L 144))))))) (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 266)))) (N (N (L 0) (N (L 0) (L 266))) (N (N (L 0) (L 266)) (N (L 550) (L 274))))) (N (N (N (N (L 0) (L 37)) (N (L 0) (L 222))) (N (N (L 0) (L 74)) (N (L 288) (L 274)))) (N (N (L 0) (N (L 492) (L 344))) (N (N (L 824) (L 658)) (N (L 236) (L 144)))))) (N (N (N (N (L 0) (N (L 0) (L 402))) (N (N (L 0) (L 18)) (N (L 0) (L 274)))) (N (N (L 0) (N (L 337) (L 344))) (N (N (L 0) (L 658)) (N (L 236) (L 144))))) (N (N (N (N (L (-144)) (L 0)) (N (L 0) (L 444))) (N (N (L (-484)) (L 544)) (N (L 328) (L 74)))) (N (N (N (L (-772)) (L 576)) (N (L 144) (L 37))) (L 0)))))) (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 539)))) (N (N (N (L 0) (L 74)) (N (L 0) (L 539))) (N (N (L 0) (L 502)) (N (L 864) (L 311))))) (N (N (N (L 0) (N (L 0) (L 336))) (N (N (L 0) (L 214)) (N (L 384) (L 311)))) (N (N (L 0) (N (L 12) (L 311))) (N (N (L 12) (L 658)) (N (L 236) (L 144)))))) (N (N (N (N (L 0) (N (L 0) (L 480))) (N (L 0) (N (L 0) (L 392)))) (N (N (L 0) (N (L 0) (L 248))) (N (N (L 0) (L 466)) (N (L 92) (L 144))))) (N (N (N (N (L (-144)) (L 0)) (N (L (-2)) (L 156))) (N (N (L (-388)) (L 256)) (N (L 136) (L 74)))) (N (N (N (L (-868)) (L 288)) (N (L 0) (L 37))) (L 0))))) (N (N (N (N (N (L 0) (N (L 0) (L 476))) (N (N (L (-155)) (L 476)) (N (L 0) (L 392)))) (N (N (N (L (-144)) (L 0)) (N (L 0) (L 104))) (N (N (L (-206)) (L 274)) (N (L 0) (L 144))))) (N (N (N (N (L (-144)) (L (-140))) (N (L (-480)) (L 98))) (N (N (L (-494)) (L 182)) (N (L 0) (L 74)))) (N (N (N (L (-782)) (L 0)) (N (L 0) (L 37))) (L 0)))) (N (N (N (N (N (L (-144)) (L (-716))) (N (L (-960)) (L 42))) (N (N (L (-782)) (L 0)) (N (L 0) (L 118)))) (N (N (N (L (-579)) (L 0)) (L 0)) (N (N (L 0) (L 37)) (L 0)))) (N (N (N (N (L (-579)) (L (-144))) (N (L (-144)) (L 0))) (L 0)) (L 0)))))) (N (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 576)))) (N (N (L 0) (N (L 0) (L 576))) (N (N (L 0) (L 576)) (N (L 960) (L 543))))) (N (N (N (L 0) (N (L (-118)) (L 373))) (N (N (L (-81)) (L 288)) (N (L 384) (L 543)))) (N (N (N (L (-118)) (L 0)) (N (L 0) (L 543))) (N (N (L 0) (L 710)) (N (L 288) (L 144)))))) (N (N (N (N (L 0) (N (L (-70)) (L 84))) (N (N (L (-74)) (L 58)) (N (L 0) (L 576)))) (N (N (N (L (-74)) (L 0)) (N (L 0) (L 288))) (N (N (L (-98)) (L 326)) (N (L 0) (L 144))))) (N (N (N (N (L (-144)) (L (-92))) (N (L (-298)) (L 0))) (N (N (L (-430)) (L 0)) (N (L 0) (L 74)))) (N (N (N (L (-814)) (L 0)) (N (L (-92)) (L 37))) (N (N (L (-92)) (L 0)) (L 0)))))) (N (N (N (N (L 0) (N (N (L (-74)) (L 0)) (N (L (-140)) (L 624)))) (N (N (N (L (-74)) (L (-136))) (N (L (-316)) (L 48))) (N (N (L (-482)) (L 0)) (N (L 0) (L 144))))) (N (N (N (N (L (-144)) (L (-380))) (N (L (-586)) (L (-2)))) (N (N (L (-622)) (L 0)) (L 0))) (N (N (N (L (-814)) (L 0)) (N (L 0) (L 37))) (N (N (L (-118)) (L 0)) (L 0))))) (N (N (N (N (N (L (-144)) (L (-668))) (N (L (-874)) (L (-4)))) (N (N (L (-733)) (L (-2))) (L 0))) (N (N (N (L (-733)) (L (-58))) (L 0)) (N (N (L (-52)) (L 37)) (L 0)))) (N (N (N (N (L (-733)) (L (-276))) (N (L (-192)) (L 0))) (N (N (L (-192)) (L 70)) (L 0))) (N (N (N (L (-192)) (L 0)) (L 0)) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L (-74)) (L (-288))) (N (L (-716)) (L 1008)))) (N (N (N (L (-74)) (L (-520))) (N (L (-770)) (L 144))) (N (N (L (-866)) (L (-328))) (N (L 0) (L 144))))) (N (N (N (N (L (-144)) (L (-609))) (N (L (-848)) (L 0))) (N (N (L (-814)) (L (-92))) (L 0))) (N (N (N (L (-733)) (L (-52))) (N (L 0) (L 177))) (N (N (L (-170)) (L 0)) (L 0))))) (N (N (N (N (N (L (-144)) (L (-812))) (N (L (-848)) (L (-724)))) (N (N (L (-733)) (L (-528))) (N (L 0) (L 203)))) (N (N (N (L (-733)) (L (-340))) (N (L (-52)) (L 203))) (N (N (L (-152)) (L 81)) (L 0)))) (N (N (N (N (L (-733)) (L (-569))) (N (L (-196)) (L 177))) (N (N (L (-152)) (L 81)) (L 0))) (N (N (N (L (-152)) (L 0)) (L 0)) (L 0))))) (N (N (N (N (N (N (L (-144)) (L (-812))) (N (L (-848)) (L (-1588)))) (N (N (L (-733)) (L (-1104))) (N (L (-288)) (L 203)))) (N (N (N (L (-733)) (L (-628))) (N (L (-196)) (L 0))) (N (N (L (-196)) (L 0)) (L 0)))) (N (N (N (N (L (-733)) (L (-772))) (N (L (-196)) (L 144))) (N (N (L (-196)) (L 0)) (L 0))) (N (N (N (L (-196)) (L 0)) (L 0)) (L 0)))) (N (N (N (N (N (L (-733)) (L (-772))) (N (L (-196)) (L 0))) (N (N (L (-196)) (L 0)) (L 0))) (N (N (N (L (-196)) (L 0)) (L 0)) (L 0))) (N (N (N (N (L (-196)) (L 0)) (L 0)) (L 0)) (L 0)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf25_singles :
    checkLeafSingles fluxLeaf25 24 (961 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf25_pairs :
    checkLeafPairs fluxLeaf25 24 [(10, 1295)] [(13, 206)] = true := by
  decide +kernel

theorem refute_leaf25 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 10)
    (hub0 : tagCount crossings 13 ≤ 0)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf25 24 (961 : Int)
    [(10, 1, 1295)] [(13, 0, 206)] ?_ ?_ checkLeaf25_singles checkLeaf25_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x; exact hlb0
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x; exact hub0

def fluxLeaf26 : BitTrie Int :=
  N (N (N (N (N (N (N (N (N (N (L 0) (L (-1))) (N (L 0) (L (-1)))) (L 0)) (N (N (N (L 1) (L 0)) (N (L 1) (L 0))) (N (N (L 2) (L 0)) (N (L 0) (L 11957))))) (N (N (N (N (L 0) (L 1)) (N (L 2) (L 0))) (N (N (L 2) (L 0)) (N (L 0) (L 11959)))) (N (N (N (L 3) (L 0)) (N (L 1) (L 11961))) (N (N (L 2) (L 11963)) (N (L 11964) (L 20872)))))) (N (N (N (L 0) (N (N (L 1) (L 0)) (N (L 0) (L 11961)))) (N (N (N (L 0) (L 1)) (N (L 1) (L 11963))) (N (N (L 2) (L 11965)) (N (L 11968) (L 20873))))) (N (N (N (N (L 0) (L 2)) (N (L 2) (L 11965))) (N (N (L 2) (L 11966)) (N (L 11971) (L 20874)))) (N (N (N (L 3) (L 11967)) (N (L 11973) (L 20875))) (N (N (L 23970) (L 32857)) (N (L 61356) (L 47985))))))) (N (N (N (N (N (N (L 0) (L (-1))) (L 0)) (N (N (L 1) (L 0)) (N (L 1) (L 11963)))) (N (N (N (L 0) (L 1)) (N (L 1) (L 11965))) (N (N (L 2) (L 11968)) (N (L 11972) (L 20874))))) (N (N (N (L 0) (N (L 1) (L 11966))) (N (N (L 0) (L 11969)) (N (L 11975) (L 20875)))) (N (N (N (L 0) (L 11970)) (N (L 11978) (L 20876))) (N (N (L 23976) (L 32858)) (N (L 61357) (L 47986)))))) (N (N (N (N (L 0) (N (L 1) (L 11967))) (N (N (L 0) (L 11970)) (N (L 11976) (L 20876)))) (N (N (N (L 0) (L 11971)) (N (L 11979) (L 20877))) (N (N (L 23978) (L 32859)) (N (L 61358) (L 47988))))) (N (N (N (N (L 0) (L 11972)) (N (L 11980) (L 20878))) (N (N (L 32845) (L 32860)) (N (L 61359) (L 47989)))) (N (N (N (L 54716) (L 30227)) (N (L 59453) (L 47978))) (N (N (L 34954) (L 27176)) (N (L 16811) (L 0)))))))) (N (N (N (N (N (N (L (-1)) (L 0)) (N (N (L 1) (L 0)) (N (L 0) (L 11969)))) (N (N (L 0) (N (L 1) (L 11971))) (N (N (L 2) (L 11972)) (N (L 11973) (L 20875))))) (N (N (N (L 0) (N (L 0) (L 11972))) (N (N (L 0) (L 11974)) (N (L 11976) (L 20876)))) (N (N (N (L 0) (L 11975)) (N (L 11989) (L 20876))) (N (N (L 23988) (L 32859)) (N (L 61358) (L 47988)))))) (N (N (N (N (L 0) (N (L 1) (L 5995))) (N (N (L 0) (L 5996)) (N (L 5997) (L 20877)))) (N (N (L 0) (N (L 1) (L 20877))) (N (N (L 0) (L 32859)) (N (L 61360) (L 47989))))) (N (N (N (L 0) (N (L 0) (L 20878))) (N (N (L 0) (L 32861)) (N (L 61360) (L 47990)))) (N (N (N (L 0) (L 30228)) (N (L 59454) (L 47979))) (N (N (L 34955) (L 27177)) (N (L 16812) (L 2))))))) (N (N (N (N (N (N (L (-3)) (L 0)) (L 0)) (N (N (L 0) (L 1)) (N (L 2) (L 20878)))) (N (N (L 0) (N (L 0) (L 20878))) (N (N (L 0) (L 32860)) (N (L 61361) (L 47990))))) (N (N (N (L 0) (N (L 1) (L 20879))) (N (N (L 0) (L 32862)) (N (L 61361) (L 47992)))) (N (N (N (L 0) (L 32864)) (N (L 59455) (L 47980))) (N (N (L 34956) (L 27178)) (N (L 16813) (L 4)))))) (N (N (N (N (N (L (-5)) (L 0)) (N (L 0) (L 20880))) (N (N (L 0) (L 32863)) (N (L 62912) (L 47993)))) (N (N (N (L 0) (L 47999)) (N (L 51456) (L 47981))) (N (N (L 31999) (L 33174)) (N (L 22809) (L 5))))) (N (N (N (N (L (-17283)) (L 71999)) (N (L 56321) (L 51812))) (N (N (L 2128) (L 34997)) (N (L 11997) (L 0)))) (N (N (N (L 0) (L 41360)) (N (L 11995) (L 0))) (L 0))))))) (N (N (N (N (N (N (N (N (L 0) (L (-2))) (N (L (-1)) (L 0))) (N (L 0) (N (L 0) (L 11981)))) (N (N (N (L (-1)) (L 1)) (N (L 2) (L 11983))) (N (N (L 3) (L 11985)) (N (L 11986) (L 20876))))) (N (N (N (N (L (-1)) (L 0)) (N (L 1) (L 11985))) (N (N (L 0) (L 11986)) (N (L 11989) (L 20877)))) (N (N (N (L 0) (L 11987)) (N (L 11991) (L 20878))) (N (N (L 11992) (L 26874)) (N (L 55365) (L 47989)))))) (N (N (N (N (N (L (-1)) (L 0)) (N (L 0) (L 5995))) (N (N (L 0) (L 5997)) (N (L 8997) (L 20878)))) (N (N (N (L 0) (L 5999)) (N (L 0) (L 20878))) (N (N (L 0) (L 26875)) (N (L 55366) (L 47990))))) (N (N (N (N (L 0) (L 2635)) (N (L 0) (L 20879))) (N (N (L 0) (L 29863)) (N (L 58362) (L 47992)))) (N (N (N (L 0) (L 30229)) (N (L 56820) (L 47980))) (N (N (L 34956) (L 27178)) (N (L 16813) (L 3))))))) (N (N (N (N (N (N (L (-2)) (L 0)) (N (L 1) (L 0))) (N (N (L 0) (L 1)) (N (L 2) (L 26861)))) (N (N (N (L 0) (L 2999)) (N (L 0) (L 26862))) (N (N (L 0) (L 32862)) (N (L 61361) (L 47992))))) (N (N (N (L 0) (N (L 0) (L 32862))) (N (N (L 0) (L 20863)) (N (L 45362) (L 47993)))) (N (N (N (L 0) (L 8866)) (N (L 35456) (L 47982))) (N (N (L 10958) (L 27178)) (N (L 16814) (L 6)))))) (N (N (N (N (N (L (-4)) (L 0)) (N (L 1) (L 32862))) (N (N (L 0) (L 8864)) (N (L 30913) (L 47994)))) (N (N (L 0) (N (L 11457) (L 47982))) (N (N (L 0) (L 33175)) (N (L 22810) (L 7))))) (N (N (N (N (L (-15154)) (L 0)) (N (L 8322) (L 51813))) (N (N (L 0) (L 34998)) (N (L 11998) (L 2)))) (N (N (N (L (-21870)) (L 41361)) (N (L 11996) (L 2))) (N (N (L 0) (L 2)) (L 0))))))) (N (N (N (N (N (N (N (L (-1)) (L (-2))) (N (L (-1)) (L 0))) (N (N (L (-2)) (L 2)) (N (L 3) (L 37674)))) (N (N (N (L (-2)) (L 4)) (N (L 0) (L 37675))) (N (N (L 0) (L 40311)) (N (L 63998) (L 47993))))) (N (N (N (N (L (-1)) (L 2635)) (N (L 0) (L 43674))) (N (N (L 0) (L 19676)) (N (L 31999) (L 47994)))) (N (N (L 0) (N (L 5228) (L 47983))) (N (N (L 77908) (L 27179)) (N (L 16815) (L 7)))))) (N (N (N (N (N (L (-3)) (L 0)) (N (L 0) (L 61040))) (N (N (L 0) (L 13041)) (N (L 0) (L 47996)))) (N (N (L 0) (N (L 0) (L 47995))) (N (N (L 0) (L 36175)) (N (L 22811) (L 7))))) (N (N (N (N (L (-12019)) (L (-19462))) (N (L (-3458)) (L 49183))) (N (N (L (-13870)) (L 37998)) (N (L 15363) (L 4)))) (N (N (N (L (-45869)) (L 41362)) (N (L 11997) (L 3))) (N (N (L 0) (L 4)) (L 0)))))) (N (N (N (N (N (N (L (-2)) (L (-1))) (N (L (-11)) (L 63998))) (N (N (L (-12007)) (L 0)) (N (L 45909) (L 47997)))) (N (N (N (L (-23988)) (L (-25656))) (N (L (-2090)) (L 59994))) (N (N (L (-22270)) (L 36176)) (N (L 17999) (L 8))))) (N (N (N (N (L (-12015)) (L (-78193))) (N (L (-51457)) (L 66953))) (N (N (L (-52499)) (L 45183)) (N (L 15363) (L 8)))) (N (N (N (L (-76499)) (L 23997)) (N (L 11998) (L 5994))) (N (N (L 0) (L 5982)) (N (L 0) (L 1)))))) (N (N (N (N (N (L (-12011)) (L (-150192))) (N (L (-99456)) (L 97584))) (N (N (L (-76499)) (L 46955)) (N (L 1188) (L 0)))) (N (N (N (L (-76498)) (L 3134)) (N (L 0) (L 5994))) (L 0))) (N (N (N (N (L (-76497)) (L 0)) (N (L 0) (L 5994))) (L 0)) (N (N (N (L 0) (L (-1))) (L 0)) (N (N (L 0) (L (-1))) (N (L 0) (L (-2))))))))))) (N (N (N (N (N (N (N (N (N (L 0) (L (-1))) (N (L 0) (L (-1)))) (N (N (L 1) (L (-1))) (L 0))) (N (N (N (L 0) (L (-1))) (N (L 0) (L 2))) (N (N (L 1) (L 4)) (N (L 5) (L 41679))))) (N (N (N (L 0) (N (L 0) (L 3))) (N (N (L 0) (L 5)) (N (L 7) (L 41680)))) (N (N (N (L 0) (L 6)) (N (L 9) (L 41681))) (N (N (L 10) (L 41682)) (N (L 72181) (L 47990)))))) (N (N (N (N (N (L 0) (L (-1))) (L 0)) (N (N (L (-1)) (L 1)) (N (L 14) (L 41681)))) (N (N (L 0) (N (L 0) (L 41683))) (N (N (L (-1)) (L 41683)) (N (L 72182) (L 47991))))) (N (N (N (N (L (-1)) (L 0)) (N (L (-1)) (L 41684))) (N (N (L 0) (L 41684)) (N (L 69547) (L 47992)))) (N (N (N (L (-1)) (L 54047)) (N (L 78591) (L 47993))) (N (N (L 85586) (L 33173)) (N (L 22808) (L 5))))))) (N (N (N (N (N (L (-1)) (L 0)) (N (N (L 0) (L 2)) (N (L 3) (L 41682)))) (N (N (N (L (-1)) (L 2999)) (N (L 0) (L 41683))) (N (N (L 0) (L 41684)) (N (L 69547) (L 47992))))) (N (N (N (L 0) (N (L 0) (L 41684))) (N (N (L 0) (L 25685)) (N (L 45548) (L 47994)))) (N (N (N (L 0) (L 22048)) (N (L 38592) (L 47994))) (N (N (L 37587) (L 33174)) (N (L 22809) (L 7)))))) (N (N (N (N (N (L (-3)) (L 0)) (N (L 1) (L 41685))) (N (N (L 0) (L 9686)) (N (L 6416) (L 47995)))) (N (N (N (L (-1)) (L 0)) (N (L 0) (L 44996))) (N (N (L 15244) (L 36175)) (N (L 22810) (L 8))))) (N (N (N (N (L (-22)) (L (-18092))) (N (L 0) (L 45820))) (N (N (L 0) (L 37634)) (N (L 11999) (L 3)))) (N (N (N (L (-47999)) (L 41362)) (N (L 11997) (L 3))) (N (N (L 0) (L 4)) (L 0))))))) (N (N (N (N (N (N (N (L 0) (L (-1))) (L 0)) (N (N (L (-1)) (L 1)) (N (L 2) (L 39860)))) (N (N (N (L (-1)) (L 12)) (N (L 0) (L 39861))) (N (N (L 0) (L 39862)) (N (L 60542) (L 47993))))) (N (N (N (L 0) (N (L 0) (L 40226))) (N (N (L 0) (L 16227)) (N (L 20543) (L 47994)))) (N (N (L 0) (N (L 0) (L 41996))) (N (N (L 0) (L 33175)) (N (L 22810) (L 8)))))) (N (N (N (N (N (L (-2)) (L 0)) (N (L 1) (L 33042))) (N (L 0) (N (L 0) (L 47995)))) (N (N (L 0) (N (L 0) (L 35997))) (N (N (L 0) (L 20176)) (N (L 10812) (L 9))))) (N (N (N (N (L (-21)) (L (-16724))) (N (L 0) (L 25185))) (N (N (L (-12864)) (L 13999)) (N (L 0) (L 5)))) (N (N (N (L (-52863)) (L 17362)) (N (L 0) (L 5))) (N (N (L 0) (L 5)) (L 0)))))) (N (N (N (N (N (N (L (-1)) (L 0)) (N (L (-10)) (L 41042))) (N (N (L (-8)) (L 0)) (N (L 18090) (L 59994)))) (N (N (N (L (-11990)) (L 0)) (N (L 0) (L 35995))) (N (N (L 0) (L 4177)) (N (L 0) (L 10))))) (N (N (N (N (L (-18)) (L (-47999))) (N (L (-39999)) (L 18955))) (N (N (L (-30636)) (L 6227)) (N (L 0) (L 10)))) (N (N (N (L (-54634)) (L 0)) (N (L 0) (L 5995))) (N (N (L 0) (L 5984)) (N (L 0) (L 1)))))) (N (N (N (N (N (L (-15)) (L (-95998))) (N (L (-79998)) (L 33585))) (N (N (L (-51999)) (L 0)) (N (L 0) (L 1)))) (N (N (N (L (-51998)) (L 0)) (N (L 0) (L 5996))) (N (N (L (-11998)) (L 1)) (L 0)))) (N (N (N (N (L (-51997)) (L (-20864))) (N (L (-11998)) (L 5996))) (N (N (L (-11997)) (L 2)) (L 0))) (N (N (N (L (-11996)) (L 0)) (L 0)) (N (L 0) (N (L 0) (L (-1)))))))))) (N (N (N (N (N (N (N (N (L 0) (L (-1))) (N (L 0) (L (-1)))) (N (N (L 0) (L (-1))) (N (L 0) (L 41766)))) (N (N (N (L (-1)) (L 0)) (N (L (-3)) (L 41767))) (N (N (L (-5997)) (L 41768)) (N (L 71999) (L 47996))))) (N (N (N (L (-1)) (N (L (-2)) (L 41768))) (N (N (L (-5997)) (L 17769)) (N (L 24000) (L 47997)))) (N (N (N (L (-5996)) (L 0)) (N (L (-29909)) (L 45363))) (N (N (L 0) (L 36541)) (N (L 23999) (L 9)))))) (N (N (N (N (L (-1)) (N (L (-11984)) (L 23999))) (N (N (L (-5996)) (L 0)) (N (L 0) (L 47998)))) (N (N (N (L (-5997)) (L (-9729))) (N (L 0) (L 23999))) (N (N (L (-9729)) (L 4542)) (N (L 0) (L 10))))) (N (N (N (N (L (-17)) (L (-10814))) (N (L (-10813)) (L 0))) (N (N (L (-40538)) (L 0)) (N (L (-15133)) (L 6)))) (N (N (N (L (-72537)) (L 0)) (N (L 0) (L 6))) (N (N (L (-10812)) (L 6)) (N (L 0) (L 1))))))) (N (N (N (N (N (L (-1)) (N (L (-8)) (L 8865))) (N (N (L (-7)) (L 0)) (N (L (-39131)) (L 68862)))) (N (N (N (L (-5990)) (L 0)) (N (L (-27456)) (L 20863))) (N (N (L (-31999)) (L 0)) (N (L (-6230)) (L 10))))) (N (N (N (N (L (-15)) (L (-28176))) (N (L (-34812)) (L 0))) (N (N (L (-42362)) (L 0)) (L 0))) (N (N (N (L (-58361)) (L 0)) (N (L 0) (L 2999))) (N (N (L (-12363)) (L 5986)) (N (L 0) (L 2)))))) (N (N (N (N (N (L (-13)) (L (-52176))) (N (L (-58811)) (L 0))) (N (N (L (-55362)) (L 0)) (L 0))) (N (N (N (L (-58360)) (L (-12000))) (N (L 0) (L 2999))) (N (N (L (-12363)) (L 0)) (L 0)))) (N (N (N (N (L (-58359)) (L (-35999))) (N (L (-11999)) (L 5998))) (N (N (L (-9363)) (L 5999)) (N (L 0) (L 1)))) (N (N (N (L (-9362)) (L 0)) (L 0)) (N (L 0) (N (L 1) (L 0)))))))) (N (N (N (N (N (N (L 0) (N (L (-5)) (L (-1)))) (N (N (L (-4)) (L (-15132))) (N (L (-87130)) (L 98734)))) (N (N (N (L (-5986)) (L (-23999))) (N (L (-67455)) (L 26735))) (N (N (L (-63998)) (L 0)) (N (L 0) (L 11))))) (N (N (N (N (L (-13)) (L (-52176))) (N (L (-58811)) (L (-15998)))) (N (N (L (-58361)) (L (-10412))) (N (L 6637) (L 0)))) (N (N (N (L (-58360)) (L (-1190))) (L 0)) (N (N (L (-17999)) (L 5994)) (N (L 0) (L 3)))))) (N (N (N (N (N (L (-10)) (L (-52175))) (N (L (-56175)) (L (-29266)))) (N (N (L (-58360)) (L (-27136))) (L 0))) (N (N (N (L (-58359)) (L (-18959))) (N (L (-1187)) (L 2635))) (N (N (L (-13186)) (L 0)) (L 0)))) (N (N (N (N (L (-58358)) (L (-42957))) (N (L (-13186)) (L 0))) (N (N (L (-13193)) (L 0)) (L 0))) (N (N (N (L (-13192)) (L 0)) (L 0)) (N (L 0) (N (L 0) (L 1))))))) (N (N (N (N (N (N (L (-6)) (L (-52174))) (N (L (-56174)) (L (-101265)))) (N (N (L (-58359)) (L (-75135))) (N (L (-23999)) (L 0)))) (N (N (N (L (-58358)) (L (-42957))) (N (L (-13186)) (L 0))) (N (N (L (-13184)) (L 0)) (L 0)))) (N (N (N (N (L (-58357)) (L (-42956))) (N (L (-13185)) (L 0))) (N (N (L (-13183)) (L 0)) (L 0))) (N (N (N (L (-13183)) (L (-1))) (L 0)) (L 0)))) (N (N (N (N (N (L (-58356)) (L (-42955))) (N (L (-13184)) (L (-3)))) (N (N (L (-13183)) (L (-2))) (N (L (-1)) (L 0)))) (N (N (N (L (-13182)) (L 0)) (L 0)) (N (N (L 0) (L (-1))) (L 0)))) (N (N (N (N (L (-13181)) (L 0)) (N (L 0) (L (-2)))) (N (N (L 0) (L (-1))) (N (L 0) (L (-1))))) (N (N (L 0) (N (L 0) (L (-1)))) (L 0))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checkLeaf26_singles :
    checkLeafSingles fluxLeaf26 2000 (80810 : Int) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkLeaf26_pairs :
    checkLeafPairs fluxLeaf26 2000 [(13, 97586)] [] = true := by
  decide +kernel

theorem refute_leaf26 {singles : List (List Bool)} {crossings : List (List Bool × List Bool)}
    (thirteen : singles.length = 13)
    (hs : ∀ w ∈ singles, w.length = 12)
    (hc : ∀ p ∈ crossings, p.1.length + p.2.length = 9)
    (hbal : ∀ t : BitTrie Int,
      (singles.map (startSum t)).sum + (crossings.map fun p => pairScore t p.1 p.2).sum = 0)
    (hlb0 : 1 ≤ tagCount crossings 13)
    : 576 ≤ (singles.map (ways 4)).sum + (crossings.map fun p => ways 3 (p.1 ++ p.2)).sum := by
  refine leaf_refute thirteen hs hc hbal fluxLeaf26 2000 (80810 : Int)
    [(13, 1, 97586)] [] ?_ ?_ checkLeaf26_singles checkLeaf26_pairs (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x; exact hlb0
  · intro x hx; simp at hx

end SierksmaThirteen
