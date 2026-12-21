import Conjectures.Goldbach.FctLargepair.Block000
import Conjectures.Goldbach.FctLargepair.Block001
import Conjectures.Goldbach.FctLargepair.Block002
import Conjectures.Goldbach.FctLargepair.Block003
import Conjectures.Goldbach.FctLargepair.Block004
import Conjectures.Goldbach.FctLargepair.Block005
import Conjectures.Goldbach.FctLargepair.Block006
import Conjectures.Goldbach.FctLargepair.Block007
import Conjectures.Goldbach.FctLargepair.Block008
import Conjectures.Goldbach.FctLargepair.Block009
import Conjectures.Goldbach.FctLargepair.Block010
import Conjectures.Goldbach.FctLargepair.Block011
import Conjectures.Goldbach.FctLargepair.Block012
import Conjectures.Goldbach.FctLargepair.Block013
import Conjectures.Goldbach.FctLargepair.Block014
import Conjectures.Goldbach.FctLargepair.Block015
import Conjectures.Goldbach.FctLargepair.Block016
import Conjectures.Goldbach.FctLargepair.Block017
import Conjectures.Goldbach.FctLargepair.Block018
import Conjectures.Goldbach.FctLargepair.Block019
import Conjectures.Goldbach.FctLargepair.Block020
import Conjectures.Goldbach.FctLargepair.Block021
import Conjectures.Goldbach.FctLargepair.Block022
import Conjectures.Goldbach.FctLargepair.Block023
import Conjectures.Goldbach.FctLargepair.Block024
import Conjectures.Goldbach.FctLargepair.Block025
import Conjectures.Goldbach.FctLargepair.Block026
import Conjectures.Goldbach.FctLargepair.Block027
import Conjectures.Goldbach.FctLargepair.Block028
import Conjectures.Goldbach.FctLargepair.Block029
import Conjectures.Goldbach.FctLargepair.Block030
import Conjectures.Goldbach.FctLargepair.Block031
import Conjectures.Goldbach.FctLargepair.Block032
import Conjectures.Goldbach.FctLargepair.Block033
import Conjectures.Goldbach.FctLargepair.Block034
import Conjectures.Goldbach.FctLargepair.Block035
import Conjectures.Goldbach.FctLargepair.Block036
import Conjectures.Goldbach.FctLargepair.Block037
import Conjectures.Goldbach.FctLargepair.Block038
import Conjectures.Goldbach.FctLargepair.Block039
import Conjectures.Goldbach.FctLargepair.Block040
import Conjectures.Goldbach.FctLargepair.Block041
import Conjectures.Goldbach.FctLargepair.Block042
import Conjectures.Goldbach.FctLargepair.Block043
import Conjectures.Goldbach.FctLargepair.Block044
import Conjectures.Goldbach.FctLargepair.Block045
import Conjectures.Goldbach.FctLargepair.Block046
import Conjectures.Goldbach.FctLargepair.Block047
import Conjectures.Goldbach.FctLargepair.Block048
import Conjectures.Goldbach.FctLargepair.Block049
import Conjectures.Goldbach.FctLargepair.Block050
import Conjectures.Goldbach.FctLargepair.Block051
import Conjectures.Goldbach.FctLargepair.Block052
import Conjectures.Goldbach.FctLargepair.Block053
import Conjectures.Goldbach.FctLargepair.Block054
import Conjectures.Goldbach.FctLargepair.Block055
import Conjectures.Goldbach.FctLargepair.Block056
import Conjectures.Goldbach.FctLargepair.Block057
import Conjectures.Goldbach.FctLargepair.Block058
import Conjectures.Goldbach.FctLargepair.Block059
import Conjectures.Goldbach.FctLargepair.Block060
import Conjectures.Goldbach.FctLargepair.Block061
import Conjectures.Goldbach.FctLargepair.Block062
import Conjectures.Goldbach.FctLargepair.Block063
import Conjectures.Goldbach.FctLargepair.Block064
import Conjectures.Goldbach.FctLargepair.Block065
import Conjectures.Goldbach.FctLargepair.Block066
import Conjectures.Goldbach.FctLargepair.Block067
import Conjectures.Goldbach.FctLargepair.Block068
import Conjectures.Goldbach.FctLargepair.Block069
import Conjectures.Goldbach.FctLargepair.Block070
import Conjectures.Goldbach.FctLargepair.Block071
import Conjectures.Goldbach.FctLargepair.Block072
import Conjectures.Goldbach.FctLargepair.Block073
import Conjectures.Goldbach.FctLargepair.Block074
import Conjectures.Goldbach.FctLargepair.Block075
import Conjectures.Goldbach.FctLargepair.Block076
import Conjectures.Goldbach.FctLargepair.Block077
import Conjectures.Goldbach.FctLargepair.Block078
import Conjectures.Goldbach.FctLargepair.Block079
import Conjectures.Goldbach.FctLargepair.Block080
import Conjectures.Goldbach.FctLargepair.Block081
import Conjectures.Goldbach.FctLargepair.Block082
import Conjectures.Goldbach.FctLargepair.Block083
import Conjectures.Goldbach.FctLargepair.Block084
import Conjectures.Goldbach.FctLargepair.Block085
import Conjectures.Goldbach.FctLargepair.Block086
import Conjectures.Goldbach.FctLargepair.Block087
import Conjectures.Goldbach.FctLargepair.Block088
import Conjectures.Goldbach.FctLargepair.Block089
import Conjectures.Goldbach.FctLargepair.Block090
import Conjectures.Goldbach.FctLargepair.Block091
import Conjectures.Goldbach.FctLargepair.Block092

/-
SPDX-License-Identifier: Apache-2.0
Bounds and finite certificates for the primitive equation with powers 2,j,k.
The comparison and mask arguments adapt the registered FctQuartic and
OpenAI NumberTheory Beal and OrderTriple constructions to these signatures.
All arithmetic checks use closed natural number expressions.
-/

namespace LargePairReview.FifthMasks
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok9x0 : No rowk9x0 :=
  close (j:=rowk9x0) (by unfold Bounds; decide) cover1jk9x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok9x1 : No rowk9x1 :=
  close (j:=rowk9x1) (by unfold Bounds; decide) cover1jk9x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok9x2 : No rowk9x2 :=
  close (j:=rowk9x2) (by unfold Bounds; decide) cover1jk9x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok11x0 : No rowk11x0 :=
  close (j:=rowk11x0) (by unfold Bounds; decide) (join cover1jk11x0 cover2jk11x0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok11x1 : No rowk11x1 :=
  close (j:=rowk11x1) (by unfold Bounds; decide) cover2jk11x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok11x2 : No rowk11x2 :=
  close (j:=rowk11x2) (by unfold Bounds; decide) cover2jk11x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok12x0 : No rowk12x0 :=
  close (j:=rowk12x0) (by unfold Bounds; decide) cover2jk12x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok12x1 : No rowk12x1 :=
  close (j:=rowk12x1) (by unfold Bounds; decide) cover2jk12x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok12x2 : No rowk12x2 :=
  close (j:=rowk12x2) (by unfold Bounds; decide) cover2jk12x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok13x0 : No rowk13x0 :=
  close (j:=rowk13x0) (by unfold Bounds; decide) cover2jk13x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok13x1 : No rowk13x1 :=
  close (j:=rowk13x1) (by unfold Bounds; decide) cover2jk13x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok13x2 : No rowk13x2 :=
  close (j:=rowk13x2) (by unfold Bounds; decide) cover2jk13x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok14x0 : No rowk14x0 :=
  close (j:=rowk14x0) (by unfold Bounds; decide) cover2jk14x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok14x1 : No rowk14x1 :=
  close (j:=rowk14x1) (by unfold Bounds; decide) cover2jk14x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok14x2 : No rowk14x2 :=
  close (j:=rowk14x2) (by unfold Bounds; decide) cover2jk14x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok15x0 : No rowk15x0 :=
  close (j:=rowk15x0) (by unfold Bounds; decide) cover2jk15x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok15x1 : No rowk15x1 :=
  close (j:=rowk15x1) (by unfold Bounds; decide) cover2jk15x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok15x2 : No rowk15x2 :=
  close (j:=rowk15x2) (by unfold Bounds; decide) cover2jk15x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok16x0 : No rowk16x0 :=
  close (j:=rowk16x0) (by unfold Bounds; decide) cover2jk16x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok16x1 : No rowk16x1 :=
  close (j:=rowk16x1) (by unfold Bounds; decide) cover2jk16x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok16x2 : No rowk16x2 :=
  close (j:=rowk16x2) (by unfold Bounds; decide) cover2jk16x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok17x0 : No rowk17x0 :=
  close (j:=rowk17x0) (by unfold Bounds; decide) cover2jk17x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok17x1 : No rowk17x1 :=
  close (j:=rowk17x1) (by unfold Bounds; decide) cover2jk17x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok17x2 : No rowk17x2 :=
  close (j:=rowk17x2) (by unfold Bounds; decide) cover2jk17x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok18x0 : No rowk18x0 :=
  close (j:=rowk18x0) (by unfold Bounds; decide) cover2jk18x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok18x1 : No rowk18x1 :=
  close (j:=rowk18x1) (by unfold Bounds; decide) cover2jk18x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok18x2 : No rowk18x2 :=
  close (j:=rowk18x2) (by unfold Bounds; decide) cover2jk18x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok19x0 : No rowk19x0 :=
  close (j:=rowk19x0) (by unfold Bounds; decide) cover2jk19x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok19x1 : No rowk19x1 :=
  close (j:=rowk19x1) (by unfold Bounds; decide) cover2jk19x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok19x2 : No rowk19x2 :=
  close (j:=rowk19x2) (by unfold Bounds; decide) cover2jk19x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok20x0 : No rowk20x0 :=
  close (j:=rowk20x0) (by unfold Bounds; decide) cover2jk20x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok20x1 : No rowk20x1 :=
  close (j:=rowk20x1) (by unfold Bounds; decide) cover2jk20x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok20x2 : No rowk20x2 :=
  close (j:=rowk20x2) (by unfold Bounds; decide) cover2jk20x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok21x0 : No rowk21x0 :=
  close (j:=rowk21x0) (by unfold Bounds; decide) cover2jk21x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok21x1 : No rowk21x1 :=
  close (j:=rowk21x1) (by unfold Bounds; decide) cover2jk21x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok21x2 : No rowk21x2 :=
  close (j:=rowk21x2) (by unfold Bounds; decide) cover2jk21x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok22x0 : No rowk22x0 :=
  close (j:=rowk22x0) (by unfold Bounds; decide) cover2jk22x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok22x1 : No rowk22x1 :=
  close (j:=rowk22x1) (by unfold Bounds; decide) cover2jk22x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok22x2 : No rowk22x2 :=
  close (j:=rowk22x2) (by unfold Bounds; decide) cover2jk22x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok23x0 : No rowk23x0 :=
  close (j:=rowk23x0) (by unfold Bounds; decide) cover2jk23x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok23x1 : No rowk23x1 :=
  close (j:=rowk23x1) (by unfold Bounds; decide) cover2jk23x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok23x2 : No rowk23x2 :=
  close (j:=rowk23x2) (by unfold Bounds; decide) cover2jk23x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok24x0 : No rowk24x0 :=
  close (j:=rowk24x0) (by unfold Bounds; decide) cover2jk24x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok24x1 : No rowk24x1 :=
  close (j:=rowk24x1) (by unfold Bounds; decide) cover2jk24x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok24x2 : No rowk24x2 :=
  close (j:=rowk24x2) (by unfold Bounds; decide) cover2jk24x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok25x0 : No rowk25x0 :=
  close (j:=rowk25x0) (by unfold Bounds; decide) cover2jk25x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok25x1 : No rowk25x1 :=
  close (j:=rowk25x1) (by unfold Bounds; decide) cover2jk25x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok25x2 : No rowk25x2 :=
  close (j:=rowk25x2) (by unfold Bounds; decide) cover2jk25x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok26x0 : No rowk26x0 :=
  close (j:=rowk26x0) (by unfold Bounds; decide) cover2jk26x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok26x1 : No rowk26x1 :=
  close (j:=rowk26x1) (by unfold Bounds; decide) cover2jk26x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok26x2 : No rowk26x2 :=
  close (j:=rowk26x2) (by unfold Bounds; decide) cover2jk26x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok27x0 : No rowk27x0 :=
  close (j:=rowk27x0) (by unfold Bounds; decide) cover2jk27x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok27x1 : No rowk27x1 :=
  close (j:=rowk27x1) (by unfold Bounds; decide) cover2jk27x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok27x2 : No rowk27x2 :=
  close (j:=rowk27x2) (by unfold Bounds; decide) cover2jk27x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok28x0 : No rowk28x0 :=
  close (j:=rowk28x0) (by unfold Bounds; decide) cover2jk28x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok28x1 : No rowk28x1 :=
  close (j:=rowk28x1) (by unfold Bounds; decide) cover2jk28x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok28x2 : No rowk28x2 :=
  close (j:=rowk28x2) (by unfold Bounds; decide) cover2jk28x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok29x0 : No rowk29x0 :=
  close (j:=rowk29x0) (by unfold Bounds; decide) cover2jk29x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok29x1 : No rowk29x1 :=
  close (j:=rowk29x1) (by unfold Bounds; decide) cover2jk29x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok29x2 : No rowk29x2 :=
  close (j:=rowk29x2) (by unfold Bounds; decide) cover2jk29x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok30x0 : No rowk30x0 :=
  close (j:=rowk30x0) (by unfold Bounds; decide) cover2jk30x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok30x1 : No rowk30x1 :=
  close (j:=rowk30x1) (by unfold Bounds; decide) cover2jk30x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok30x2 : No rowk30x2 :=
  close (j:=rowk30x2) (by unfold Bounds; decide) cover2jk30x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok31x0 : No rowk31x0 :=
  close (j:=rowk31x0) (by unfold Bounds; decide) cover2jk31x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok31x1 : No rowk31x1 :=
  close (j:=rowk31x1) (by unfold Bounds; decide) cover2jk31x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok31x2 : No rowk31x2 :=
  close (j:=rowk31x2) (by unfold Bounds; decide) cover2jk31x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok32x0 : No rowk32x0 :=
  close (j:=rowk32x0) (by unfold Bounds; decide) cover2jk32x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok32x1 : No rowk32x1 :=
  close (j:=rowk32x1) (by unfold Bounds; decide) cover2jk32x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok32x2 : No rowk32x2 :=
  close (j:=rowk32x2) (by unfold Bounds; decide) cover2jk32x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok33x0 : No rowk33x0 :=
  close (j:=rowk33x0) (by unfold Bounds; decide) cover2jk33x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok33x1 : No rowk33x1 :=
  close (j:=rowk33x1) (by unfold Bounds; decide) cover2jk33x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok33x2 : No rowk33x2 :=
  close (j:=rowk33x2) (by unfold Bounds; decide) cover2jk33x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok34x0 : No rowk34x0 :=
  close (j:=rowk34x0) (by unfold Bounds; decide) cover2jk34x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok34x1 : No rowk34x1 :=
  close (j:=rowk34x1) (by unfold Bounds; decide) cover2jk34x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok34x2 : No rowk34x2 :=
  close (j:=rowk34x2) (by unfold Bounds; decide) cover2jk34x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok35x0 : No rowk35x0 :=
  close (j:=rowk35x0) (by unfold Bounds; decide) cover2jk35x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok35x1 : No rowk35x1 :=
  close (j:=rowk35x1) (by unfold Bounds; decide) cover2jk35x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok35x2 : No rowk35x2 :=
  close (j:=rowk35x2) (by unfold Bounds; decide) cover2jk35x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok36x0 : No rowk36x0 :=
  close (j:=rowk36x0) (by unfold Bounds; decide) cover2jk36x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok36x1 : No rowk36x1 :=
  close (j:=rowk36x1) (by unfold Bounds; decide) cover2jk36x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok36x2 : No rowk36x2 :=
  close (j:=rowk36x2) (by unfold Bounds; decide) cover2jk36x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok37x0 : No rowk37x0 :=
  close (j:=rowk37x0) (by unfold Bounds; decide) cover2jk37x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok37x1 : No rowk37x1 :=
  close (j:=rowk37x1) (by unfold Bounds; decide) cover2jk37x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok37x2 : No rowk37x2 :=
  close (j:=rowk37x2) (by unfold Bounds; decide) cover2jk37x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok38x0 : No rowk38x0 :=
  close (j:=rowk38x0) (by unfold Bounds; decide) cover2jk38x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok38x1 : No rowk38x1 :=
  close (j:=rowk38x1) (by unfold Bounds; decide) cover2jk38x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok38x2 : No rowk38x2 :=
  close (j:=rowk38x2) (by unfold Bounds; decide) cover2jk38x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok39x0 : No rowk39x0 :=
  close (j:=rowk39x0) (by unfold Bounds; decide) cover2jk39x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok39x1 : No rowk39x1 :=
  close (j:=rowk39x1) (by unfold Bounds; decide) cover2jk39x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok39x2 : No rowk39x2 :=
  close (j:=rowk39x2) (by unfold Bounds; decide) cover2jk39x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok40x0 : No rowk40x0 :=
  close (j:=rowk40x0) (by unfold Bounds; decide) cover2jk40x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok40x1 : No rowk40x1 :=
  close (j:=rowk40x1) (by unfold Bounds; decide) cover2jk40x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok40x2 : No rowk40x2 :=
  close (j:=rowk40x2) (by unfold Bounds; decide) cover2jk40x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok41x0 : No rowk41x0 :=
  close (j:=rowk41x0) (by unfold Bounds; decide) cover2jk41x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok41x1 : No rowk41x1 :=
  close (j:=rowk41x1) (by unfold Bounds; decide) cover2jk41x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok41x2 : No rowk41x2 :=
  close (j:=rowk41x2) (by unfold Bounds; decide) cover2jk41x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok42x0 : No rowk42x0 :=
  close (j:=rowk42x0) (by unfold Bounds; decide) cover2jk42x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok42x1 : No rowk42x1 :=
  close (j:=rowk42x1) (by unfold Bounds; decide) cover2jk42x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok42x2 : No rowk42x2 :=
  close (j:=rowk42x2) (by unfold Bounds; decide) cover2jk42x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok43x0 : No rowk43x0 :=
  close (j:=rowk43x0) (by unfold Bounds; decide) cover2jk43x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok43x1 : No rowk43x1 :=
  close (j:=rowk43x1) (by unfold Bounds; decide) cover2jk43x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok43x2 : No rowk43x2 :=
  close (j:=rowk43x2) (by unfold Bounds; decide) cover2jk43x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok44x0 : No rowk44x0 :=
  close (j:=rowk44x0) (by unfold Bounds; decide) cover2jk44x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok44x1 : No rowk44x1 :=
  close (j:=rowk44x1) (by unfold Bounds; decide) cover2jk44x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok44x2 : No rowk44x2 :=
  close (j:=rowk44x2) (by unfold Bounds; decide) cover2jk44x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok45x0 : No rowk45x0 :=
  close (j:=rowk45x0) (by unfold Bounds; decide) cover2jk45x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok45x1 : No rowk45x1 :=
  close (j:=rowk45x1) (by unfold Bounds; decide) cover2jk45x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok45x2 : No rowk45x2 :=
  close (j:=rowk45x2) (by unfold Bounds; decide) cover2jk45x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok46x0 : No rowk46x0 :=
  close (j:=rowk46x0) (by unfold Bounds; decide) cover2jk46x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok46x1 : No rowk46x1 :=
  close (j:=rowk46x1) (by unfold Bounds; decide) cover2jk46x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok46x2 : No rowk46x2 :=
  close (j:=rowk46x2) (by unfold Bounds; decide) cover2jk46x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok47x0 : No rowk47x0 :=
  close (j:=rowk47x0) (by unfold Bounds; decide) cover2jk47x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok47x1 : No rowk47x1 :=
  close (j:=rowk47x1) (by unfold Bounds; decide) cover2jk47x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok47x2 : No rowk47x2 :=
  close (j:=rowk47x2) (by unfold Bounds; decide) cover2jk47x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok48x0 : No rowk48x0 :=
  close (j:=rowk48x0) (by unfold Bounds; decide) cover2jk48x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok48x1 : No rowk48x1 :=
  close (j:=rowk48x1) (by unfold Bounds; decide) cover2jk48x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok48x2 : No rowk48x2 :=
  close (j:=rowk48x2) (by unfold Bounds; decide) cover2jk48x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok49x0 : No rowk49x0 :=
  close (j:=rowk49x0) (by unfold Bounds; decide) cover2jk49x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok49x1 : No rowk49x1 :=
  close (j:=rowk49x1) (by unfold Bounds; decide) cover2jk49x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok49x2 : No rowk49x2 :=
  close (j:=rowk49x2) (by unfold Bounds; decide) cover2jk49x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok50x0 : No rowk50x0 :=
  close (j:=rowk50x0) (by unfold Bounds; decide) cover2jk50x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok50x1 : No rowk50x1 :=
  close (j:=rowk50x1) (by unfold Bounds; decide) cover2jk50x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok50x2 : No rowk50x2 :=
  close (j:=rowk50x2) (by unfold Bounds; decide) cover2jk50x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok51x0 : No rowk51x0 :=
  close (j:=rowk51x0) (by unfold Bounds; decide) cover2jk51x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok51x1 : No rowk51x1 :=
  close (j:=rowk51x1) (by unfold Bounds; decide) cover2jk51x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok51x2 : No rowk51x2 :=
  close (j:=rowk51x2) (by unfold Bounds; decide) cover2jk51x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok52x0 : No rowk52x0 :=
  close (j:=rowk52x0) (by unfold Bounds; decide) cover2jk52x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok52x1 : No rowk52x1 :=
  close (j:=rowk52x1) (by unfold Bounds; decide) cover2jk52x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok52x2 : No rowk52x2 :=
  close (j:=rowk52x2) (by unfold Bounds; decide) cover2jk52x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok53x0 : No rowk53x0 :=
  close (j:=rowk53x0) (by unfold Bounds; decide) cover2jk53x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok53x1 : No rowk53x1 :=
  close (j:=rowk53x1) (by unfold Bounds; decide) cover2jk53x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok53x2 : No rowk53x2 :=
  close (j:=rowk53x2) (by unfold Bounds; decide) cover2jk53x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok54x0 : No rowk54x0 :=
  close (j:=rowk54x0) (by unfold Bounds; decide) cover2jk54x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok54x1 : No rowk54x1 :=
  close (j:=rowk54x1) (by unfold Bounds; decide) cover2jk54x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok54x2 : No rowk54x2 :=
  close (j:=rowk54x2) (by unfold Bounds; decide) cover2jk54x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok55x0 : No rowk55x0 :=
  close (j:=rowk55x0) (by unfold Bounds; decide) cover2jk55x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok55x1 : No rowk55x1 :=
  close (j:=rowk55x1) (by unfold Bounds; decide) cover2jk55x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok55x2 : No rowk55x2 :=
  close (j:=rowk55x2) (by unfold Bounds; decide) cover2jk55x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok56x0 : No rowk56x0 :=
  close (j:=rowk56x0) (by unfold Bounds; decide) cover2jk56x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok56x1 : No rowk56x1 :=
  close (j:=rowk56x1) (by unfold Bounds; decide) cover2jk56x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok56x2 : No rowk56x2 :=
  close (j:=rowk56x2) (by unfold Bounds; decide) cover2jk56x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok57x0 : No rowk57x0 :=
  close (j:=rowk57x0) (by unfold Bounds; decide) cover2jk57x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok57x1 : No rowk57x1 :=
  close (j:=rowk57x1) (by unfold Bounds; decide) cover2jk57x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok57x2 : No rowk57x2 :=
  close (j:=rowk57x2) (by unfold Bounds; decide) cover2jk57x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok58x0 : No rowk58x0 :=
  close (j:=rowk58x0) (by unfold Bounds; decide) cover2jk58x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok58x1 : No rowk58x1 :=
  close (j:=rowk58x1) (by unfold Bounds; decide) cover2jk58x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok58x2 : No rowk58x2 :=
  close (j:=rowk58x2) (by unfold Bounds; decide) cover2jk58x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok59x0 : No rowk59x0 :=
  close (j:=rowk59x0) (by unfold Bounds; decide) cover2jk59x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok59x1 : No rowk59x1 :=
  close (j:=rowk59x1) (by unfold Bounds; decide) cover2jk59x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok59x2 : No rowk59x2 :=
  close (j:=rowk59x2) (by unfold Bounds; decide) cover2jk59x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok60x0 : No rowk60x0 :=
  close (j:=rowk60x0) (by unfold Bounds; decide) cover2jk60x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok60x1 : No rowk60x1 :=
  close (j:=rowk60x1) (by unfold Bounds; decide) cover2jk60x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok60x2 : No rowk60x2 :=
  close (j:=rowk60x2) (by unfold Bounds; decide) cover2jk60x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok61x0 : No rowk61x0 :=
  close (j:=rowk61x0) (by unfold Bounds; decide) cover2jk61x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok61x1 : No rowk61x1 :=
  close (j:=rowk61x1) (by unfold Bounds; decide) cover2jk61x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok61x2 : No rowk61x2 :=
  close (j:=rowk61x2) (by unfold Bounds; decide) cover2jk61x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok62x0 : No rowk62x0 :=
  close (j:=rowk62x0) (by unfold Bounds; decide) cover2jk62x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok62x1 : No rowk62x1 :=
  close (j:=rowk62x1) (by unfold Bounds; decide) cover2jk62x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok62x2 : No rowk62x2 :=
  close (j:=rowk62x2) (by unfold Bounds; decide) cover2jk62x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok63x0 : No rowk63x0 :=
  close (j:=rowk63x0) (by unfold Bounds; decide) cover2jk63x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok63x1 : No rowk63x1 :=
  close (j:=rowk63x1) (by unfold Bounds; decide) cover2jk63x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok63x2 : No rowk63x2 :=
  close (j:=rowk63x2) (by unfold Bounds; decide) cover2jk63x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok64x0 : No rowk64x0 :=
  close (j:=rowk64x0) (by unfold Bounds; decide) cover2jk64x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok64x1 : No rowk64x1 :=
  close (j:=rowk64x1) (by unfold Bounds; decide) cover2jk64x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok64x2 : No rowk64x2 :=
  close (j:=rowk64x2) (by unfold Bounds; decide) cover2jk64x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok65x0 : No rowk65x0 :=
  close (j:=rowk65x0) (by unfold Bounds; decide) cover2jk65x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok65x1 : No rowk65x1 :=
  close (j:=rowk65x1) (by unfold Bounds; decide) cover2jk65x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok65x2 : No rowk65x2 :=
  close (j:=rowk65x2) (by unfold Bounds; decide) cover2jk65x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok66x0 : No rowk66x0 :=
  close (j:=rowk66x0) (by unfold Bounds; decide) cover2jk66x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok66x1 : No rowk66x1 :=
  close (j:=rowk66x1) (by unfold Bounds; decide) cover2jk66x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok66x2 : No rowk66x2 :=
  close (j:=rowk66x2) (by unfold Bounds; decide) cover2jk66x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok67x0 : No rowk67x0 :=
  close (j:=rowk67x0) (by unfold Bounds; decide) cover2jk67x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok67x1 : No rowk67x1 :=
  close (j:=rowk67x1) (by unfold Bounds; decide) cover2jk67x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok67x2 : No rowk67x2 :=
  close (j:=rowk67x2) (by unfold Bounds; decide) cover2jk67x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok68x0 : No rowk68x0 :=
  close (j:=rowk68x0) (by unfold Bounds; decide) cover2jk68x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok68x1 : No rowk68x1 :=
  close (j:=rowk68x1) (by unfold Bounds; decide) cover2jk68x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok68x2 : No rowk68x2 :=
  close (j:=rowk68x2) (by unfold Bounds; decide) cover2jk68x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok69x0 : No rowk69x0 :=
  close (j:=rowk69x0) (by unfold Bounds; decide) cover2jk69x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok69x1 : No rowk69x1 :=
  close (j:=rowk69x1) (by unfold Bounds; decide) cover2jk69x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok69x2 : No rowk69x2 :=
  close (j:=rowk69x2) (by unfold Bounds; decide) cover2jk69x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok70x0 : No rowk70x0 :=
  close (j:=rowk70x0) (by unfold Bounds; decide) cover2jk70x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok70x1 : No rowk70x1 :=
  close (j:=rowk70x1) (by unfold Bounds; decide) cover2jk70x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok70x2 : No rowk70x2 :=
  close (j:=rowk70x2) (by unfold Bounds; decide) cover2jk70x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok71x0 : No rowk71x0 :=
  close (j:=rowk71x0) (by unfold Bounds; decide) cover2jk71x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok71x1 : No rowk71x1 :=
  close (j:=rowk71x1) (by unfold Bounds; decide) cover2jk71x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok71x2 : No rowk71x2 :=
  close (j:=rowk71x2) (by unfold Bounds; decide) cover2jk71x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok72x0 : No rowk72x0 :=
  close (j:=rowk72x0) (by unfold Bounds; decide) cover2jk72x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok72x1 : No rowk72x1 :=
  close (j:=rowk72x1) (by unfold Bounds; decide) cover2jk72x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok72x2 : No rowk72x2 :=
  close (j:=rowk72x2) (by unfold Bounds; decide) cover2jk72x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok73x0 : No rowk73x0 :=
  close (j:=rowk73x0) (by unfold Bounds; decide) cover2jk73x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok73x1 : No rowk73x1 :=
  close (j:=rowk73x1) (by unfold Bounds; decide) cover2jk73x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok73x2 : No rowk73x2 :=
  close (j:=rowk73x2) (by unfold Bounds; decide) cover2jk73x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok74x0 : No rowk74x0 :=
  close (j:=rowk74x0) (by unfold Bounds; decide) cover2jk74x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok74x1 : No rowk74x1 :=
  close (j:=rowk74x1) (by unfold Bounds; decide) cover2jk74x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok74x2 : No rowk74x2 :=
  close (j:=rowk74x2) (by unfold Bounds; decide) cover2jk74x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok75x0 : No rowk75x0 :=
  close (j:=rowk75x0) (by unfold Bounds; decide) cover2jk75x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok75x1 : No rowk75x1 :=
  close (j:=rowk75x1) (by unfold Bounds; decide) cover2jk75x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok75x2 : No rowk75x2 :=
  close (j:=rowk75x2) (by unfold Bounds; decide) cover2jk75x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok76x0 : No rowk76x0 :=
  close (j:=rowk76x0) (by unfold Bounds; decide) cover2jk76x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok76x1 : No rowk76x1 :=
  close (j:=rowk76x1) (by unfold Bounds; decide) cover2jk76x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok76x2 : No rowk76x2 :=
  close (j:=rowk76x2) (by unfold Bounds; decide) cover2jk76x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok77x0 : No rowk77x0 :=
  close (j:=rowk77x0) (by unfold Bounds; decide) cover2jk77x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok77x1 : No rowk77x1 :=
  close (j:=rowk77x1) (by unfold Bounds; decide) cover2jk77x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok77x2 : No rowk77x2 :=
  close (j:=rowk77x2) (by unfold Bounds; decide) cover2jk77x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok78x0 : No rowk78x0 :=
  close (j:=rowk78x0) (by unfold Bounds; decide) cover2jk78x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok78x1 : No rowk78x1 :=
  close (j:=rowk78x1) (by unfold Bounds; decide) cover2jk78x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok78x2 : No rowk78x2 :=
  close (j:=rowk78x2) (by unfold Bounds; decide) cover2jk78x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok79x0 : No rowk79x0 :=
  close (j:=rowk79x0) (by unfold Bounds; decide) cover2jk79x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok79x1 : No rowk79x1 :=
  close (j:=rowk79x1) (by unfold Bounds; decide) cover2jk79x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok79x2 : No rowk79x2 :=
  close (j:=rowk79x2) (by unfold Bounds; decide) cover2jk79x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok80x0 : No rowk80x0 :=
  close (j:=rowk80x0) (by unfold Bounds; decide) cover2jk80x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok80x1 : No rowk80x1 :=
  close (j:=rowk80x1) (by unfold Bounds; decide) cover2jk80x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok80x2 : No rowk80x2 :=
  close (j:=rowk80x2) (by unfold Bounds; decide) cover2jk80x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok81x0 : No rowk81x0 :=
  close (j:=rowk81x0) (by unfold Bounds; decide) cover2jk81x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok81x1 : No rowk81x1 :=
  close (j:=rowk81x1) (by unfold Bounds; decide) cover2jk81x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok81x2 : No rowk81x2 :=
  close (j:=rowk81x2) (by unfold Bounds; decide) cover2jk81x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok82x0 : No rowk82x0 :=
  close (j:=rowk82x0) (by unfold Bounds; decide) cover2jk82x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok82x1 : No rowk82x1 :=
  close (j:=rowk82x1) (by unfold Bounds; decide) cover2jk82x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok82x2 : No rowk82x2 :=
  close (j:=rowk82x2) (by unfold Bounds; decide) cover2jk82x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok83x0 : No rowk83x0 :=
  close (j:=rowk83x0) (by unfold Bounds; decide) cover2jk83x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok83x1 : No rowk83x1 :=
  close (j:=rowk83x1) (by unfold Bounds; decide) cover2jk83x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok83x2 : No rowk83x2 :=
  close (j:=rowk83x2) (by unfold Bounds; decide) cover2jk83x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok84x0 : No rowk84x0 :=
  close (j:=rowk84x0) (by unfold Bounds; decide) cover2jk84x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok84x1 : No rowk84x1 :=
  close (j:=rowk84x1) (by unfold Bounds; decide) cover2jk84x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok84x2 : No rowk84x2 :=
  close (j:=rowk84x2) (by unfold Bounds; decide) cover2jk84x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok85x0 : No rowk85x0 :=
  close (j:=rowk85x0) (by unfold Bounds; decide) cover2jk85x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok85x1 : No rowk85x1 :=
  close (j:=rowk85x1) (by unfold Bounds; decide) cover2jk85x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok85x2 : No rowk85x2 :=
  close (j:=rowk85x2) (by unfold Bounds; decide) cover2jk85x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok86x0 : No rowk86x0 :=
  close (j:=rowk86x0) (by unfold Bounds; decide) cover2jk86x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok86x1 : No rowk86x1 :=
  close (j:=rowk86x1) (by unfold Bounds; decide) cover2jk86x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok86x2 : No rowk86x2 :=
  close (j:=rowk86x2) (by unfold Bounds; decide) cover2jk86x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok87x0 : No rowk87x0 :=
  close (j:=rowk87x0) (by unfold Bounds; decide) cover2jk87x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok87x1 : No rowk87x1 :=
  close (j:=rowk87x1) (by unfold Bounds; decide) cover2jk87x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok87x2 : No rowk87x2 :=
  close (j:=rowk87x2) (by unfold Bounds; decide) cover2jk87x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok88x0 : No rowk88x0 :=
  close (j:=rowk88x0) (by unfold Bounds; decide) cover2jk88x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok88x1 : No rowk88x1 :=
  close (j:=rowk88x1) (by unfold Bounds; decide) cover2jk88x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok88x2 : No rowk88x2 :=
  close (j:=rowk88x2) (by unfold Bounds; decide) cover2jk88x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok89x0 : No rowk89x0 :=
  close (j:=rowk89x0) (by unfold Bounds; decide) cover2jk89x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok89x1 : No rowk89x1 :=
  close (j:=rowk89x1) (by unfold Bounds; decide) cover2jk89x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok89x2 : No rowk89x2 :=
  close (j:=rowk89x2) (by unfold Bounds; decide) cover2jk89x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok90x0 : No rowk90x0 :=
  close (j:=rowk90x0) (by unfold Bounds; decide) cover2jk90x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok90x1 : No rowk90x1 :=
  close (j:=rowk90x1) (by unfold Bounds; decide) cover2jk90x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok90x2 : No rowk90x2 :=
  close (j:=rowk90x2) (by unfold Bounds; decide) cover2jk90x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok91x0 : No rowk91x0 :=
  close (j:=rowk91x0) (by unfold Bounds; decide) cover2jk91x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok91x1 : No rowk91x1 :=
  close (j:=rowk91x1) (by unfold Bounds; decide) cover2jk91x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok91x2 : No rowk91x2 :=
  close (j:=rowk91x2) (by unfold Bounds; decide) cover2jk91x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok92x0 : No rowk92x0 :=
  close (j:=rowk92x0) (by unfold Bounds; decide) cover2jk92x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok92x1 : No rowk92x1 :=
  close (j:=rowk92x1) (by unfold Bounds; decide) cover2jk92x1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok92x2 : No rowk92x2 :=
  close (j:=rowk92x2) (by unfold Bounds; decide) cover2jk92x2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok7x0 : No rowk7x0 :=
  close (j:=rowk7x0) (by unfold Bounds; decide) cover2jk7x0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nok7x1 : No rowk7x1 :=
  close (j:=rowk7x1) (by unfold Bounds; decide) (join cover2jk7x1 cover3jk7x1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noy0 : No rowy0 :=
  close (j:=rowy0) (by unfold Bounds; decide) (join (join cover3jy0 cover4jy0) (join cover5jy0 (join cover6jy0 cover7jy0)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noy4s0 : No rowy4s0 :=
  close (j:=rowy4s0) (by unfold Bounds; decide) cover7jy4s0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz0j0 : No rowz0j0 :=
  close (j:=rowz0j0) (by unfold Bounds; decide) (join cover7jz0j0 cover8jz0j0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz0j1 : No rowz0j1 :=
  close (j:=rowz0j1) (by unfold Bounds; decide) (join (join cover8jz0j1 (join cover9jz0j1 cover10jz0j1)) (join cover11jz0j1 (join cover12jz0j1 cover13jz0j1)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz0j2 : No rowz0j2 :=
  close (j:=rowz0j2) (by unfold Bounds; decide) (join (join cover13jz0j2 (join cover14jz0j2 cover15jz0j2)) (join (join cover16jz0j2 cover17jz0j2) (join cover18jz0j2 cover19jz0j2)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz0j3 : No rowz0j3 :=
  close (j:=rowz0j3) (by unfold Bounds; decide) cover19jz0j3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz0j4 : No rowz0j4 :=
  close (j:=rowz0j4) (by unfold Bounds; decide) (join cover19jz0j4 cover20jz0j4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz0j5 : No rowz0j5 :=
  close (j:=rowz0j5) (by unfold Bounds; decide) (join cover20jz0j5 cover21jz0j5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz0j6 : No rowz0j6 :=
  close (j:=rowz0j6) (by unfold Bounds; decide) cover21jz0j6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz0j7 : No rowz0j7 :=
  close (j:=rowz0j7) (by unfold Bounds; decide) (join cover21jz0j7 cover22jz0j7)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz0j8 : No rowz0j8 :=
  close (j:=rowz0j8) (by unfold Bounds; decide) cover22jz0j8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz4s0 : No rowz4s0 :=
  close (j:=rowz4s0) (by unfold Bounds; decide) (join (join cover22jz4s0 (join cover23jz4s0 cover24jz4s0)) (join (join cover25jz4s0 cover26jz4s0) (join cover27jz4s0 cover28jz4s0)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j0t0 : No rowx0j0t0 :=
  close (j:=rowx0j0t0) (by unfold Bounds; decide) cover28jx0j0t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j0t4 : No rowx0j0t4 :=
  close (j:=rowx0j0t4) (by unfold Bounds; decide) cover28jx0j0t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j0t16 : No rowx0j0t16 :=
  close (j:=rowx0j0t16) (by unfold Bounds; decide) cover28jx0j0t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j0t36 : No rowx0j0t36 :=
  close (j:=rowx0j0t36) (by unfold Bounds; decide) cover28jx0j0t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j1t0 : No rowx0j1t0 :=
  close (j:=rowx0j1t0) (by unfold Bounds; decide) cover28jx0j1t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j1t4 : No rowx0j1t4 :=
  close (j:=rowx0j1t4) (by unfold Bounds; decide) (join cover28jx0j1t4 cover29jx0j1t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j1t16 : No rowx0j1t16 :=
  close (j:=rowx0j1t16) (by unfold Bounds; decide) cover29jx0j1t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j1t36 : No rowx0j1t36 :=
  close (j:=rowx0j1t36) (by unfold Bounds; decide) cover29jx0j1t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j2t0 : No rowx0j2t0 :=
  close (j:=rowx0j2t0) (by unfold Bounds; decide) cover29jx0j2t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j2t4 : No rowx0j2t4 :=
  close (j:=rowx0j2t4) (by unfold Bounds; decide) cover29jx0j2t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j2t16 : No rowx0j2t16 :=
  close (j:=rowx0j2t16) (by unfold Bounds; decide) cover29jx0j2t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j2t36 : No rowx0j2t36 :=
  close (j:=rowx0j2t36) (by unfold Bounds; decide) (join cover29jx0j2t36 cover30jx0j2t36)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j3t0 : No rowx0j3t0 :=
  close (j:=rowx0j3t0) (by unfold Bounds; decide) cover30jx0j3t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j3t4 : No rowx0j3t4 :=
  close (j:=rowx0j3t4) (by unfold Bounds; decide) cover30jx0j3t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j3t16 : No rowx0j3t16 :=
  close (j:=rowx0j3t16) (by unfold Bounds; decide) cover30jx0j3t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j3t36 : No rowx0j3t36 :=
  close (j:=rowx0j3t36) (by unfold Bounds; decide) cover30jx0j3t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j4t0 : No rowx0j4t0 :=
  close (j:=rowx0j4t0) (by unfold Bounds; decide) cover30jx0j4t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j4t4 : No rowx0j4t4 :=
  close (j:=rowx0j4t4) (by unfold Bounds; decide) (join cover30jx0j4t4 cover31jx0j4t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j4t16 : No rowx0j4t16 :=
  close (j:=rowx0j4t16) (by unfold Bounds; decide) cover31jx0j4t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j4t36 : No rowx0j4t36 :=
  close (j:=rowx0j4t36) (by unfold Bounds; decide) cover31jx0j4t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j5t0 : No rowx0j5t0 :=
  close (j:=rowx0j5t0) (by unfold Bounds; decide) cover31jx0j5t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j5t4 : No rowx0j5t4 :=
  close (j:=rowx0j5t4) (by unfold Bounds; decide) cover31jx0j5t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j5t16 : No rowx0j5t16 :=
  close (j:=rowx0j5t16) (by unfold Bounds; decide) cover31jx0j5t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j5t36 : No rowx0j5t36 :=
  close (j:=rowx0j5t36) (by unfold Bounds; decide) cover31jx0j5t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j6t0 : No rowx0j6t0 :=
  close (j:=rowx0j6t0) (by unfold Bounds; decide) (join cover31jx0j6t0 cover32jx0j6t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j6t4 : No rowx0j6t4 :=
  close (j:=rowx0j6t4) (by unfold Bounds; decide) cover32jx0j6t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j6t16 : No rowx0j6t16 :=
  close (j:=rowx0j6t16) (by unfold Bounds; decide) cover32jx0j6t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j6t36 : No rowx0j6t36 :=
  close (j:=rowx0j6t36) (by unfold Bounds; decide) cover32jx0j6t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j7t0 : No rowx0j7t0 :=
  close (j:=rowx0j7t0) (by unfold Bounds; decide) cover32jx0j7t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j7t4 : No rowx0j7t4 :=
  close (j:=rowx0j7t4) (by unfold Bounds; decide) cover32jx0j7t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j7t16 : No rowx0j7t16 :=
  close (j:=rowx0j7t16) (by unfold Bounds; decide) (join cover32jx0j7t16 cover33jx0j7t16)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j7t36 : No rowx0j7t36 :=
  close (j:=rowx0j7t36) (by unfold Bounds; decide) cover33jx0j7t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j8t0 : No rowx0j8t0 :=
  close (j:=rowx0j8t0) (by unfold Bounds; decide) cover33jx0j8t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j8t4 : No rowx0j8t4 :=
  close (j:=rowx0j8t4) (by unfold Bounds; decide) cover33jx0j8t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j8t16 : No rowx0j8t16 :=
  close (j:=rowx0j8t16) (by unfold Bounds; decide) cover33jx0j8t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j8t36 : No rowx0j8t36 :=
  close (j:=rowx0j8t36) (by unfold Bounds; decide) cover33jx0j8t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j9t0 : No rowx0j9t0 :=
  close (j:=rowx0j9t0) (by unfold Bounds; decide) (join cover33jx0j9t0 cover34jx0j9t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j9t4 : No rowx0j9t4 :=
  close (j:=rowx0j9t4) (by unfold Bounds; decide) cover34jx0j9t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j9t16 : No rowx0j9t16 :=
  close (j:=rowx0j9t16) (by unfold Bounds; decide) cover34jx0j9t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j9t36 : No rowx0j9t36 :=
  close (j:=rowx0j9t36) (by unfold Bounds; decide) cover34jx0j9t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j10t0 : No rowx0j10t0 :=
  close (j:=rowx0j10t0) (by unfold Bounds; decide) cover34jx0j10t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j10t4 : No rowx0j10t4 :=
  close (j:=rowx0j10t4) (by unfold Bounds; decide) cover34jx0j10t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j10t16 : No rowx0j10t16 :=
  close (j:=rowx0j10t16) (by unfold Bounds; decide) cover34jx0j10t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j10t36 : No rowx0j10t36 :=
  close (j:=rowx0j10t36) (by unfold Bounds; decide) (join cover34jx0j10t36 cover35jx0j10t36)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j11t0 : No rowx0j11t0 :=
  close (j:=rowx0j11t0) (by unfold Bounds; decide) cover35jx0j11t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j11t4 : No rowx0j11t4 :=
  close (j:=rowx0j11t4) (by unfold Bounds; decide) cover35jx0j11t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j11t16 : No rowx0j11t16 :=
  close (j:=rowx0j11t16) (by unfold Bounds; decide) cover35jx0j11t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j11t36 : No rowx0j11t36 :=
  close (j:=rowx0j11t36) (by unfold Bounds; decide) cover35jx0j11t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j12t0 : No rowx0j12t0 :=
  close (j:=rowx0j12t0) (by unfold Bounds; decide) cover35jx0j12t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j12t4 : No rowx0j12t4 :=
  close (j:=rowx0j12t4) (by unfold Bounds; decide) (join cover35jx0j12t4 cover36jx0j12t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j12t16 : No rowx0j12t16 :=
  close (j:=rowx0j12t16) (by unfold Bounds; decide) cover36jx0j12t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j12t36 : No rowx0j12t36 :=
  close (j:=rowx0j12t36) (by unfold Bounds; decide) cover36jx0j12t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j13t0 : No rowx0j13t0 :=
  close (j:=rowx0j13t0) (by unfold Bounds; decide) cover36jx0j13t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j13t4 : No rowx0j13t4 :=
  close (j:=rowx0j13t4) (by unfold Bounds; decide) cover36jx0j13t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j13t16 : No rowx0j13t16 :=
  close (j:=rowx0j13t16) (by unfold Bounds; decide) cover36jx0j13t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j13t36 : No rowx0j13t36 :=
  close (j:=rowx0j13t36) (by unfold Bounds; decide) (join cover36jx0j13t36 cover37jx0j13t36)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j14t0 : No rowx0j14t0 :=
  close (j:=rowx0j14t0) (by unfold Bounds; decide) cover37jx0j14t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j14t4 : No rowx0j14t4 :=
  close (j:=rowx0j14t4) (by unfold Bounds; decide) cover37jx0j14t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j14t16 : No rowx0j14t16 :=
  close (j:=rowx0j14t16) (by unfold Bounds; decide) cover37jx0j14t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j14t36 : No rowx0j14t36 :=
  close (j:=rowx0j14t36) (by unfold Bounds; decide) cover37jx0j14t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j15t0 : No rowx0j15t0 :=
  close (j:=rowx0j15t0) (by unfold Bounds; decide) cover37jx0j15t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j15t4 : No rowx0j15t4 :=
  close (j:=rowx0j15t4) (by unfold Bounds; decide) (join cover37jx0j15t4 cover38jx0j15t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j15t16 : No rowx0j15t16 :=
  close (j:=rowx0j15t16) (by unfold Bounds; decide) cover38jx0j15t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j15t36 : No rowx0j15t36 :=
  close (j:=rowx0j15t36) (by unfold Bounds; decide) cover38jx0j15t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j16t0 : No rowx0j16t0 :=
  close (j:=rowx0j16t0) (by unfold Bounds; decide) cover38jx0j16t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j16t4 : No rowx0j16t4 :=
  close (j:=rowx0j16t4) (by unfold Bounds; decide) cover38jx0j16t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j16t16 : No rowx0j16t16 :=
  close (j:=rowx0j16t16) (by unfold Bounds; decide) cover38jx0j16t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j16t36 : No rowx0j16t36 :=
  close (j:=rowx0j16t36) (by unfold Bounds; decide) cover38jx0j16t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j17t0 : No rowx0j17t0 :=
  close (j:=rowx0j17t0) (by unfold Bounds; decide) (join cover38jx0j17t0 cover39jx0j17t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j17t4 : No rowx0j17t4 :=
  close (j:=rowx0j17t4) (by unfold Bounds; decide) cover39jx0j17t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j17t16 : No rowx0j17t16 :=
  close (j:=rowx0j17t16) (by unfold Bounds; decide) cover39jx0j17t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j17t36 : No rowx0j17t36 :=
  close (j:=rowx0j17t36) (by unfold Bounds; decide) cover39jx0j17t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j18t0 : No rowx0j18t0 :=
  close (j:=rowx0j18t0) (by unfold Bounds; decide) cover39jx0j18t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j18t4 : No rowx0j18t4 :=
  close (j:=rowx0j18t4) (by unfold Bounds; decide) cover39jx0j18t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j18t16 : No rowx0j18t16 :=
  close (j:=rowx0j18t16) (by unfold Bounds; decide) (join cover39jx0j18t16 cover40jx0j18t16)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j18t36 : No rowx0j18t36 :=
  close (j:=rowx0j18t36) (by unfold Bounds; decide) cover40jx0j18t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j19t0 : No rowx0j19t0 :=
  close (j:=rowx0j19t0) (by unfold Bounds; decide) cover40jx0j19t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j19t4 : No rowx0j19t4 :=
  close (j:=rowx0j19t4) (by unfold Bounds; decide) cover40jx0j19t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j19t16 : No rowx0j19t16 :=
  close (j:=rowx0j19t16) (by unfold Bounds; decide) cover40jx0j19t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j19t36 : No rowx0j19t36 :=
  close (j:=rowx0j19t36) (by unfold Bounds; decide) cover40jx0j19t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j20t0 : No rowx0j20t0 :=
  close (j:=rowx0j20t0) (by unfold Bounds; decide) (join cover40jx0j20t0 cover41jx0j20t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j20t4 : No rowx0j20t4 :=
  close (j:=rowx0j20t4) (by unfold Bounds; decide) cover41jx0j20t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j20t16 : No rowx0j20t16 :=
  close (j:=rowx0j20t16) (by unfold Bounds; decide) cover41jx0j20t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j20t36 : No rowx0j20t36 :=
  close (j:=rowx0j20t36) (by unfold Bounds; decide) cover41jx0j20t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j21t0 : No rowx0j21t0 :=
  close (j:=rowx0j21t0) (by unfold Bounds; decide) cover41jx0j21t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j21t4 : No rowx0j21t4 :=
  close (j:=rowx0j21t4) (by unfold Bounds; decide) cover41jx0j21t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j21t16 : No rowx0j21t16 :=
  close (j:=rowx0j21t16) (by unfold Bounds; decide) (join cover41jx0j21t16 cover42jx0j21t16)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j21t36 : No rowx0j21t36 :=
  close (j:=rowx0j21t36) (by unfold Bounds; decide) cover42jx0j21t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j22t0 : No rowx0j22t0 :=
  close (j:=rowx0j22t0) (by unfold Bounds; decide) cover42jx0j22t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j22t4 : No rowx0j22t4 :=
  close (j:=rowx0j22t4) (by unfold Bounds; decide) cover42jx0j22t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j22t16 : No rowx0j22t16 :=
  close (j:=rowx0j22t16) (by unfold Bounds; decide) cover42jx0j22t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j22t36 : No rowx0j22t36 :=
  close (j:=rowx0j22t36) (by unfold Bounds; decide) cover42jx0j22t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j23t0 : No rowx0j23t0 :=
  close (j:=rowx0j23t0) (by unfold Bounds; decide) cover42jx0j23t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j23t4 : No rowx0j23t4 :=
  close (j:=rowx0j23t4) (by unfold Bounds; decide) (join cover42jx0j23t4 cover43jx0j23t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j23t16 : No rowx0j23t16 :=
  close (j:=rowx0j23t16) (by unfold Bounds; decide) cover43jx0j23t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j23t36 : No rowx0j23t36 :=
  close (j:=rowx0j23t36) (by unfold Bounds; decide) cover43jx0j23t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j24t0 : No rowx0j24t0 :=
  close (j:=rowx0j24t0) (by unfold Bounds; decide) cover43jx0j24t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j24t4 : No rowx0j24t4 :=
  close (j:=rowx0j24t4) (by unfold Bounds; decide) cover43jx0j24t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j24t16 : No rowx0j24t16 :=
  close (j:=rowx0j24t16) (by unfold Bounds; decide) cover43jx0j24t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j24t36 : No rowx0j24t36 :=
  close (j:=rowx0j24t36) (by unfold Bounds; decide) (join cover43jx0j24t36 cover44jx0j24t36)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j25t0 : No rowx0j25t0 :=
  close (j:=rowx0j25t0) (by unfold Bounds; decide) cover44jx0j25t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j25t4 : No rowx0j25t4 :=
  close (j:=rowx0j25t4) (by unfold Bounds; decide) cover44jx0j25t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j25t16 : No rowx0j25t16 :=
  close (j:=rowx0j25t16) (by unfold Bounds; decide) cover44jx0j25t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j25t36 : No rowx0j25t36 :=
  close (j:=rowx0j25t36) (by unfold Bounds; decide) cover44jx0j25t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j26t0 : No rowx0j26t0 :=
  close (j:=rowx0j26t0) (by unfold Bounds; decide) cover44jx0j26t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j26t4 : No rowx0j26t4 :=
  close (j:=rowx0j26t4) (by unfold Bounds; decide) (join cover44jx0j26t4 cover45jx0j26t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j26t16 : No rowx0j26t16 :=
  close (j:=rowx0j26t16) (by unfold Bounds; decide) cover45jx0j26t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j26t36 : No rowx0j26t36 :=
  close (j:=rowx0j26t36) (by unfold Bounds; decide) cover45jx0j26t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j27t0 : No rowx0j27t0 :=
  close (j:=rowx0j27t0) (by unfold Bounds; decide) cover45jx0j27t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j27t4 : No rowx0j27t4 :=
  close (j:=rowx0j27t4) (by unfold Bounds; decide) cover45jx0j27t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j27t16 : No rowx0j27t16 :=
  close (j:=rowx0j27t16) (by unfold Bounds; decide) cover45jx0j27t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j27t36 : No rowx0j27t36 :=
  close (j:=rowx0j27t36) (by unfold Bounds; decide) cover45jx0j27t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j28t0 : No rowx0j28t0 :=
  close (j:=rowx0j28t0) (by unfold Bounds; decide) (join cover45jx0j28t0 cover46jx0j28t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j28t4 : No rowx0j28t4 :=
  close (j:=rowx0j28t4) (by unfold Bounds; decide) cover46jx0j28t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j28t16 : No rowx0j28t16 :=
  close (j:=rowx0j28t16) (by unfold Bounds; decide) cover46jx0j28t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j28t36 : No rowx0j28t36 :=
  close (j:=rowx0j28t36) (by unfold Bounds; decide) cover46jx0j28t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j29t0 : No rowx0j29t0 :=
  close (j:=rowx0j29t0) (by unfold Bounds; decide) cover46jx0j29t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j29t4 : No rowx0j29t4 :=
  close (j:=rowx0j29t4) (by unfold Bounds; decide) cover46jx0j29t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j29t16 : No rowx0j29t16 :=
  close (j:=rowx0j29t16) (by unfold Bounds; decide) (join cover46jx0j29t16 cover47jx0j29t16)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j29t36 : No rowx0j29t36 :=
  close (j:=rowx0j29t36) (by unfold Bounds; decide) cover47jx0j29t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j30t0 : No rowx0j30t0 :=
  close (j:=rowx0j30t0) (by unfold Bounds; decide) cover47jx0j30t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j30t4 : No rowx0j30t4 :=
  close (j:=rowx0j30t4) (by unfold Bounds; decide) cover47jx0j30t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j30t16 : No rowx0j30t16 :=
  close (j:=rowx0j30t16) (by unfold Bounds; decide) cover47jx0j30t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j30t36 : No rowx0j30t36 :=
  close (j:=rowx0j30t36) (by unfold Bounds; decide) cover47jx0j30t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j31t0 : No rowx0j31t0 :=
  close (j:=rowx0j31t0) (by unfold Bounds; decide) (join cover47jx0j31t0 cover48jx0j31t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j31t4 : No rowx0j31t4 :=
  close (j:=rowx0j31t4) (by unfold Bounds; decide) cover48jx0j31t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j31t16 : No rowx0j31t16 :=
  close (j:=rowx0j31t16) (by unfold Bounds; decide) cover48jx0j31t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox0j31t36 : No rowx0j31t36 :=
  close (j:=rowx0j31t36) (by unfold Bounds; decide) cover48jx0j31t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noy1 : No rowy1 :=
  close (j:=rowy1) (by unfold Bounds; decide) (join (join cover48jy1 (join cover49jy1 cover50jy1)) (join cover51jy1 (join cover52jy1 cover53jy1)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noy4s1 : No rowy4s1 :=
  close (j:=rowy4s1) (by unfold Bounds; decide) cover53jy4s1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz1j0 : No rowz1j0 :=
  close (j:=rowz1j0) (by unfold Bounds; decide) cover53jz1j0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz1j1 : No rowz1j1 :=
  close (j:=rowz1j1) (by unfold Bounds; decide) (join (join cover53jz1j1 (join cover54jz1j1 cover55jz1j1)) (join (join cover56jz1j1 cover57jz1j1) (join cover58jz1j1 cover59jz1j1)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz1j2 : No rowz1j2 :=
  close (j:=rowz1j2) (by unfold Bounds; decide) (join (join cover59jz1j2 (join cover60jz1j2 cover61jz1j2)) (join cover62jz1j2 (join cover63jz1j2 cover64jz1j2)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz1j3 : No rowz1j3 :=
  close (j:=rowz1j3) (by unfold Bounds; decide) (join cover64jz1j3 cover65jz1j3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz1j4 : No rowz1j4 :=
  close (j:=rowz1j4) (by unfold Bounds; decide) cover65jz1j4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz1j5 : No rowz1j5 :=
  close (j:=rowz1j5) (by unfold Bounds; decide) (join cover65jz1j5 cover66jz1j5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz1j6 : No rowz1j6 :=
  close (j:=rowz1j6) (by unfold Bounds; decide) (join cover66jz1j6 cover67jz1j6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz1j7 : No rowz1j7 :=
  close (j:=rowz1j7) (by unfold Bounds; decide) cover67jz1j7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz1j8 : No rowz1j8 :=
  close (j:=rowz1j8) (by unfold Bounds; decide) (join cover67jz1j8 cover68jz1j8)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem noz4s1 : No rowz4s1 :=
  close (j:=rowz4s1) (by unfold Bounds; decide) (join (join cover68jz4s1 (join cover69jz4s1 cover70jz4s1)) (join cover71jz4s1 (join cover72jz4s1 cover73jz4s1)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j0t0 : No rowx1j0t0 :=
  close (j:=rowx1j0t0) (by unfold Bounds; decide) cover73jx1j0t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j0t4 : No rowx1j0t4 :=
  close (j:=rowx1j0t4) (by unfold Bounds; decide) cover73jx1j0t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j0t16 : No rowx1j0t16 :=
  close (j:=rowx1j0t16) (by unfold Bounds; decide) cover73jx1j0t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j0t36 : No rowx1j0t36 :=
  close (j:=rowx1j0t36) (by unfold Bounds; decide) (join cover73jx1j0t36 cover74jx1j0t36)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j1t0 : No rowx1j1t0 :=
  close (j:=rowx1j1t0) (by unfold Bounds; decide) cover74jx1j1t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j1t4 : No rowx1j1t4 :=
  close (j:=rowx1j1t4) (by unfold Bounds; decide) cover74jx1j1t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j1t16 : No rowx1j1t16 :=
  close (j:=rowx1j1t16) (by unfold Bounds; decide) cover74jx1j1t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j1t36 : No rowx1j1t36 :=
  close (j:=rowx1j1t36) (by unfold Bounds; decide) cover74jx1j1t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j2t0 : No rowx1j2t0 :=
  close (j:=rowx1j2t0) (by unfold Bounds; decide) cover74jx1j2t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j2t4 : No rowx1j2t4 :=
  close (j:=rowx1j2t4) (by unfold Bounds; decide) (join cover74jx1j2t4 cover75jx1j2t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j2t16 : No rowx1j2t16 :=
  close (j:=rowx1j2t16) (by unfold Bounds; decide) cover75jx1j2t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j2t36 : No rowx1j2t36 :=
  close (j:=rowx1j2t36) (by unfold Bounds; decide) cover75jx1j2t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j3t0 : No rowx1j3t0 :=
  close (j:=rowx1j3t0) (by unfold Bounds; decide) cover75jx1j3t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j3t4 : No rowx1j3t4 :=
  close (j:=rowx1j3t4) (by unfold Bounds; decide) cover75jx1j3t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j3t16 : No rowx1j3t16 :=
  close (j:=rowx1j3t16) (by unfold Bounds; decide) cover75jx1j3t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j3t36 : No rowx1j3t36 :=
  close (j:=rowx1j3t36) (by unfold Bounds; decide) (join cover75jx1j3t36 cover76jx1j3t36)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j4t0 : No rowx1j4t0 :=
  close (j:=rowx1j4t0) (by unfold Bounds; decide) cover76jx1j4t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j4t4 : No rowx1j4t4 :=
  close (j:=rowx1j4t4) (by unfold Bounds; decide) cover76jx1j4t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j4t16 : No rowx1j4t16 :=
  close (j:=rowx1j4t16) (by unfold Bounds; decide) cover76jx1j4t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j4t36 : No rowx1j4t36 :=
  close (j:=rowx1j4t36) (by unfold Bounds; decide) cover76jx1j4t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j5t0 : No rowx1j5t0 :=
  close (j:=rowx1j5t0) (by unfold Bounds; decide) cover76jx1j5t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j5t4 : No rowx1j5t4 :=
  close (j:=rowx1j5t4) (by unfold Bounds; decide) (join cover76jx1j5t4 cover77jx1j5t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j5t16 : No rowx1j5t16 :=
  close (j:=rowx1j5t16) (by unfold Bounds; decide) cover77jx1j5t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j5t36 : No rowx1j5t36 :=
  close (j:=rowx1j5t36) (by unfold Bounds; decide) cover77jx1j5t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j6t0 : No rowx1j6t0 :=
  close (j:=rowx1j6t0) (by unfold Bounds; decide) cover77jx1j6t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j6t4 : No rowx1j6t4 :=
  close (j:=rowx1j6t4) (by unfold Bounds; decide) cover77jx1j6t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j6t16 : No rowx1j6t16 :=
  close (j:=rowx1j6t16) (by unfold Bounds; decide) cover77jx1j6t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j6t36 : No rowx1j6t36 :=
  close (j:=rowx1j6t36) (by unfold Bounds; decide) cover77jx1j6t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j7t0 : No rowx1j7t0 :=
  close (j:=rowx1j7t0) (by unfold Bounds; decide) (join cover77jx1j7t0 cover78jx1j7t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j7t4 : No rowx1j7t4 :=
  close (j:=rowx1j7t4) (by unfold Bounds; decide) cover78jx1j7t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j7t16 : No rowx1j7t16 :=
  close (j:=rowx1j7t16) (by unfold Bounds; decide) cover78jx1j7t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j7t36 : No rowx1j7t36 :=
  close (j:=rowx1j7t36) (by unfold Bounds; decide) cover78jx1j7t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j8t0 : No rowx1j8t0 :=
  close (j:=rowx1j8t0) (by unfold Bounds; decide) cover78jx1j8t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j8t4 : No rowx1j8t4 :=
  close (j:=rowx1j8t4) (by unfold Bounds; decide) cover78jx1j8t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j8t16 : No rowx1j8t16 :=
  close (j:=rowx1j8t16) (by unfold Bounds; decide) (join cover78jx1j8t16 cover79jx1j8t16)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j8t36 : No rowx1j8t36 :=
  close (j:=rowx1j8t36) (by unfold Bounds; decide) cover79jx1j8t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j9t0 : No rowx1j9t0 :=
  close (j:=rowx1j9t0) (by unfold Bounds; decide) cover79jx1j9t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j9t4 : No rowx1j9t4 :=
  close (j:=rowx1j9t4) (by unfold Bounds; decide) cover79jx1j9t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j9t16 : No rowx1j9t16 :=
  close (j:=rowx1j9t16) (by unfold Bounds; decide) cover79jx1j9t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j9t36 : No rowx1j9t36 :=
  close (j:=rowx1j9t36) (by unfold Bounds; decide) cover79jx1j9t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j10t0 : No rowx1j10t0 :=
  close (j:=rowx1j10t0) (by unfold Bounds; decide) (join cover79jx1j10t0 cover80jx1j10t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j10t4 : No rowx1j10t4 :=
  close (j:=rowx1j10t4) (by unfold Bounds; decide) cover80jx1j10t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j10t16 : No rowx1j10t16 :=
  close (j:=rowx1j10t16) (by unfold Bounds; decide) cover80jx1j10t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j10t36 : No rowx1j10t36 :=
  close (j:=rowx1j10t36) (by unfold Bounds; decide) cover80jx1j10t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j11t0 : No rowx1j11t0 :=
  close (j:=rowx1j11t0) (by unfold Bounds; decide) cover80jx1j11t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j11t4 : No rowx1j11t4 :=
  close (j:=rowx1j11t4) (by unfold Bounds; decide) cover80jx1j11t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j11t16 : No rowx1j11t16 :=
  close (j:=rowx1j11t16) (by unfold Bounds; decide) cover80jx1j11t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j11t36 : No rowx1j11t36 :=
  close (j:=rowx1j11t36) (by unfold Bounds; decide) (join cover80jx1j11t36 cover81jx1j11t36)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j12t0 : No rowx1j12t0 :=
  close (j:=rowx1j12t0) (by unfold Bounds; decide) cover81jx1j12t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j12t4 : No rowx1j12t4 :=
  close (j:=rowx1j12t4) (by unfold Bounds; decide) cover81jx1j12t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j12t16 : No rowx1j12t16 :=
  close (j:=rowx1j12t16) (by unfold Bounds; decide) cover81jx1j12t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j12t36 : No rowx1j12t36 :=
  close (j:=rowx1j12t36) (by unfold Bounds; decide) cover81jx1j12t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j13t0 : No rowx1j13t0 :=
  close (j:=rowx1j13t0) (by unfold Bounds; decide) cover81jx1j13t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j13t4 : No rowx1j13t4 :=
  close (j:=rowx1j13t4) (by unfold Bounds; decide) (join cover81jx1j13t4 cover82jx1j13t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j13t16 : No rowx1j13t16 :=
  close (j:=rowx1j13t16) (by unfold Bounds; decide) cover82jx1j13t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j13t36 : No rowx1j13t36 :=
  close (j:=rowx1j13t36) (by unfold Bounds; decide) cover82jx1j13t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j14t0 : No rowx1j14t0 :=
  close (j:=rowx1j14t0) (by unfold Bounds; decide) cover82jx1j14t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j14t4 : No rowx1j14t4 :=
  close (j:=rowx1j14t4) (by unfold Bounds; decide) cover82jx1j14t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j14t16 : No rowx1j14t16 :=
  close (j:=rowx1j14t16) (by unfold Bounds; decide) cover82jx1j14t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j14t36 : No rowx1j14t36 :=
  close (j:=rowx1j14t36) (by unfold Bounds; decide) (join cover82jx1j14t36 cover83jx1j14t36)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j15t0 : No rowx1j15t0 :=
  close (j:=rowx1j15t0) (by unfold Bounds; decide) cover83jx1j15t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j15t4 : No rowx1j15t4 :=
  close (j:=rowx1j15t4) (by unfold Bounds; decide) cover83jx1j15t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j15t16 : No rowx1j15t16 :=
  close (j:=rowx1j15t16) (by unfold Bounds; decide) cover83jx1j15t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j15t36 : No rowx1j15t36 :=
  close (j:=rowx1j15t36) (by unfold Bounds; decide) cover83jx1j15t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j16t0 : No rowx1j16t0 :=
  close (j:=rowx1j16t0) (by unfold Bounds; decide) cover83jx1j16t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j16t4 : No rowx1j16t4 :=
  close (j:=rowx1j16t4) (by unfold Bounds; decide) (join cover83jx1j16t4 cover84jx1j16t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j16t16 : No rowx1j16t16 :=
  close (j:=rowx1j16t16) (by unfold Bounds; decide) cover84jx1j16t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j16t36 : No rowx1j16t36 :=
  close (j:=rowx1j16t36) (by unfold Bounds; decide) cover84jx1j16t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j17t0 : No rowx1j17t0 :=
  close (j:=rowx1j17t0) (by unfold Bounds; decide) cover84jx1j17t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j17t4 : No rowx1j17t4 :=
  close (j:=rowx1j17t4) (by unfold Bounds; decide) cover84jx1j17t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j17t16 : No rowx1j17t16 :=
  close (j:=rowx1j17t16) (by unfold Bounds; decide) cover84jx1j17t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j17t36 : No rowx1j17t36 :=
  close (j:=rowx1j17t36) (by unfold Bounds; decide) cover84jx1j17t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j18t0 : No rowx1j18t0 :=
  close (j:=rowx1j18t0) (by unfold Bounds; decide) (join cover84jx1j18t0 cover85jx1j18t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j18t4 : No rowx1j18t4 :=
  close (j:=rowx1j18t4) (by unfold Bounds; decide) cover85jx1j18t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j18t16 : No rowx1j18t16 :=
  close (j:=rowx1j18t16) (by unfold Bounds; decide) cover85jx1j18t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j18t36 : No rowx1j18t36 :=
  close (j:=rowx1j18t36) (by unfold Bounds; decide) cover85jx1j18t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j19t0 : No rowx1j19t0 :=
  close (j:=rowx1j19t0) (by unfold Bounds; decide) cover85jx1j19t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j19t4 : No rowx1j19t4 :=
  close (j:=rowx1j19t4) (by unfold Bounds; decide) cover85jx1j19t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j19t16 : No rowx1j19t16 :=
  close (j:=rowx1j19t16) (by unfold Bounds; decide) (join cover85jx1j19t16 cover86jx1j19t16)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j19t36 : No rowx1j19t36 :=
  close (j:=rowx1j19t36) (by unfold Bounds; decide) cover86jx1j19t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j20t0 : No rowx1j20t0 :=
  close (j:=rowx1j20t0) (by unfold Bounds; decide) cover86jx1j20t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j20t4 : No rowx1j20t4 :=
  close (j:=rowx1j20t4) (by unfold Bounds; decide) cover86jx1j20t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j20t16 : No rowx1j20t16 :=
  close (j:=rowx1j20t16) (by unfold Bounds; decide) cover86jx1j20t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j20t36 : No rowx1j20t36 :=
  close (j:=rowx1j20t36) (by unfold Bounds; decide) cover86jx1j20t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j21t0 : No rowx1j21t0 :=
  close (j:=rowx1j21t0) (by unfold Bounds; decide) (join cover86jx1j21t0 cover87jx1j21t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j21t4 : No rowx1j21t4 :=
  close (j:=rowx1j21t4) (by unfold Bounds; decide) cover87jx1j21t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j21t16 : No rowx1j21t16 :=
  close (j:=rowx1j21t16) (by unfold Bounds; decide) cover87jx1j21t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j21t36 : No rowx1j21t36 :=
  close (j:=rowx1j21t36) (by unfold Bounds; decide) cover87jx1j21t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j22t0 : No rowx1j22t0 :=
  close (j:=rowx1j22t0) (by unfold Bounds; decide) cover87jx1j22t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j22t4 : No rowx1j22t4 :=
  close (j:=rowx1j22t4) (by unfold Bounds; decide) cover87jx1j22t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j22t16 : No rowx1j22t16 :=
  close (j:=rowx1j22t16) (by unfold Bounds; decide) (join cover87jx1j22t16 cover88jx1j22t16)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j22t36 : No rowx1j22t36 :=
  close (j:=rowx1j22t36) (by unfold Bounds; decide) cover88jx1j22t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j23t0 : No rowx1j23t0 :=
  close (j:=rowx1j23t0) (by unfold Bounds; decide) cover88jx1j23t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j23t4 : No rowx1j23t4 :=
  close (j:=rowx1j23t4) (by unfold Bounds; decide) cover88jx1j23t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j23t16 : No rowx1j23t16 :=
  close (j:=rowx1j23t16) (by unfold Bounds; decide) cover88jx1j23t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j23t36 : No rowx1j23t36 :=
  close (j:=rowx1j23t36) (by unfold Bounds; decide) cover88jx1j23t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j24t0 : No rowx1j24t0 :=
  close (j:=rowx1j24t0) (by unfold Bounds; decide) cover88jx1j24t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j24t4 : No rowx1j24t4 :=
  close (j:=rowx1j24t4) (by unfold Bounds; decide) (join cover88jx1j24t4 cover89jx1j24t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j24t16 : No rowx1j24t16 :=
  close (j:=rowx1j24t16) (by unfold Bounds; decide) cover89jx1j24t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j24t36 : No rowx1j24t36 :=
  close (j:=rowx1j24t36) (by unfold Bounds; decide) cover89jx1j24t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j25t0 : No rowx1j25t0 :=
  close (j:=rowx1j25t0) (by unfold Bounds; decide) cover89jx1j25t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j25t4 : No rowx1j25t4 :=
  close (j:=rowx1j25t4) (by unfold Bounds; decide) cover89jx1j25t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j25t16 : No rowx1j25t16 :=
  close (j:=rowx1j25t16) (by unfold Bounds; decide) cover89jx1j25t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j25t36 : No rowx1j25t36 :=
  close (j:=rowx1j25t36) (by unfold Bounds; decide) (join cover89jx1j25t36 cover90jx1j25t36)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j26t0 : No rowx1j26t0 :=
  close (j:=rowx1j26t0) (by unfold Bounds; decide) cover90jx1j26t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j26t4 : No rowx1j26t4 :=
  close (j:=rowx1j26t4) (by unfold Bounds; decide) cover90jx1j26t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j26t16 : No rowx1j26t16 :=
  close (j:=rowx1j26t16) (by unfold Bounds; decide) cover90jx1j26t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j26t36 : No rowx1j26t36 :=
  close (j:=rowx1j26t36) (by unfold Bounds; decide) cover90jx1j26t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j27t0 : No rowx1j27t0 :=
  close (j:=rowx1j27t0) (by unfold Bounds; decide) cover90jx1j27t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j27t4 : No rowx1j27t4 :=
  close (j:=rowx1j27t4) (by unfold Bounds; decide) (join cover90jx1j27t4 cover91jx1j27t4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j27t16 : No rowx1j27t16 :=
  close (j:=rowx1j27t16) (by unfold Bounds; decide) cover91jx1j27t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j27t36 : No rowx1j27t36 :=
  close (j:=rowx1j27t36) (by unfold Bounds; decide) cover91jx1j27t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j28t0 : No rowx1j28t0 :=
  close (j:=rowx1j28t0) (by unfold Bounds; decide) cover91jx1j28t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j28t4 : No rowx1j28t4 :=
  close (j:=rowx1j28t4) (by unfold Bounds; decide) cover91jx1j28t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j28t16 : No rowx1j28t16 :=
  close (j:=rowx1j28t16) (by unfold Bounds; decide) cover91jx1j28t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j28t36 : No rowx1j28t36 :=
  close (j:=rowx1j28t36) (by unfold Bounds; decide) cover91jx1j28t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j29t0 : No rowx1j29t0 :=
  close (j:=rowx1j29t0) (by unfold Bounds; decide) (join cover91jx1j29t0 cover92jx1j29t0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j29t4 : No rowx1j29t4 :=
  close (j:=rowx1j29t4) (by unfold Bounds; decide) cover92jx1j29t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j29t16 : No rowx1j29t16 :=
  close (j:=rowx1j29t16) (by unfold Bounds; decide) cover92jx1j29t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j29t36 : No rowx1j29t36 :=
  close (j:=rowx1j29t36) (by unfold Bounds; decide) cover92jx1j29t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j30t0 : No rowx1j30t0 :=
  close (j:=rowx1j30t0) (by unfold Bounds; decide) cover92jx1j30t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j30t4 : No rowx1j30t4 :=
  close (j:=rowx1j30t4) (by unfold Bounds; decide) cover92jx1j30t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j30t16 : No rowx1j30t16 :=
  close (j:=rowx1j30t16) (by unfold Bounds; decide) (join cover92jx1j30t16 cover93jx1j30t16)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j30t36 : No rowx1j30t36 :=
  close (j:=rowx1j30t36) (by unfold Bounds; decide) cover93jx1j30t36
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j31t0 : No rowx1j31t0 :=
  close (j:=rowx1j31t0) (by unfold Bounds; decide) cover93jx1j31t0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j31t4 : No rowx1j31t4 :=
  close (j:=rowx1j31t4) (by unfold Bounds; decide) cover93jx1j31t4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j31t16 : No rowx1j31t16 :=
  close (j:=rowx1j31t16) (by unfold Bounds; decide) cover93jx1j31t16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem nox1j31t36 : No rowx1j31t36 :=
  close (j:=rowx1j31t36) (by unfold Bounds; decide) cover93jx1j31t36
theorem zc0 : ZRows false := by
  intro j hj
  interval_cases j
  · exact noz0j0
  · exact noz0j1
  · exact noz0j2
  · exact noz0j3
  · exact noz0j4
  · exact noz0j5
  · exact noz0j6
  · exact noz0j7
  · exact noz0j8
theorem xc0 : XRows false := by
  intro j hj
  interval_cases j
  · exact ⟨nox0j0t0,nox0j0t4,nox0j0t16,nox0j0t36⟩
  · exact ⟨nox0j1t0,nox0j1t4,nox0j1t16,nox0j1t36⟩
  · exact ⟨nox0j2t0,nox0j2t4,nox0j2t16,nox0j2t36⟩
  · exact ⟨nox0j3t0,nox0j3t4,nox0j3t16,nox0j3t36⟩
  · exact ⟨nox0j4t0,nox0j4t4,nox0j4t16,nox0j4t36⟩
  · exact ⟨nox0j5t0,nox0j5t4,nox0j5t16,nox0j5t36⟩
  · exact ⟨nox0j6t0,nox0j6t4,nox0j6t16,nox0j6t36⟩
  · exact ⟨nox0j7t0,nox0j7t4,nox0j7t16,nox0j7t36⟩
  · exact ⟨nox0j8t0,nox0j8t4,nox0j8t16,nox0j8t36⟩
  · exact ⟨nox0j9t0,nox0j9t4,nox0j9t16,nox0j9t36⟩
  · exact ⟨nox0j10t0,nox0j10t4,nox0j10t16,nox0j10t36⟩
  · exact ⟨nox0j11t0,nox0j11t4,nox0j11t16,nox0j11t36⟩
  · exact ⟨nox0j12t0,nox0j12t4,nox0j12t16,nox0j12t36⟩
  · exact ⟨nox0j13t0,nox0j13t4,nox0j13t16,nox0j13t36⟩
  · exact ⟨nox0j14t0,nox0j14t4,nox0j14t16,nox0j14t36⟩
  · exact ⟨nox0j15t0,nox0j15t4,nox0j15t16,nox0j15t36⟩
  · exact ⟨nox0j16t0,nox0j16t4,nox0j16t16,nox0j16t36⟩
  · exact ⟨nox0j17t0,nox0j17t4,nox0j17t16,nox0j17t36⟩
  · exact ⟨nox0j18t0,nox0j18t4,nox0j18t16,nox0j18t36⟩
  · exact ⟨nox0j19t0,nox0j19t4,nox0j19t16,nox0j19t36⟩
  · exact ⟨nox0j20t0,nox0j20t4,nox0j20t16,nox0j20t36⟩
  · exact ⟨nox0j21t0,nox0j21t4,nox0j21t16,nox0j21t36⟩
  · exact ⟨nox0j22t0,nox0j22t4,nox0j22t16,nox0j22t36⟩
  · exact ⟨nox0j23t0,nox0j23t4,nox0j23t16,nox0j23t36⟩
  · exact ⟨nox0j24t0,nox0j24t4,nox0j24t16,nox0j24t36⟩
  · exact ⟨nox0j25t0,nox0j25t4,nox0j25t16,nox0j25t36⟩
  · exact ⟨nox0j26t0,nox0j26t4,nox0j26t16,nox0j26t36⟩
  · exact ⟨nox0j27t0,nox0j27t4,nox0j27t16,nox0j27t36⟩
  · exact ⟨nox0j28t0,nox0j28t4,nox0j28t16,nox0j28t36⟩
  · exact ⟨nox0j29t0,nox0j29t4,nox0j29t16,nox0j29t36⟩
  · exact ⟨nox0j30t0,nox0j30t4,nox0j30t16,nox0j30t36⟩
  · exact ⟨nox0j31t0,nox0j31t4,nox0j31t16,nox0j31t36⟩
theorem zc1 : ZRows true := by
  intro j hj
  interval_cases j
  · exact noz1j0
  · exact noz1j1
  · exact noz1j2
  · exact noz1j3
  · exact noz1j4
  · exact noz1j5
  · exact noz1j6
  · exact noz1j7
  · exact noz1j8
theorem xc1 : XRows true := by
  intro j hj
  interval_cases j
  · exact ⟨nox1j0t0,nox1j0t4,nox1j0t16,nox1j0t36⟩
  · exact ⟨nox1j1t0,nox1j1t4,nox1j1t16,nox1j1t36⟩
  · exact ⟨nox1j2t0,nox1j2t4,nox1j2t16,nox1j2t36⟩
  · exact ⟨nox1j3t0,nox1j3t4,nox1j3t16,nox1j3t36⟩
  · exact ⟨nox1j4t0,nox1j4t4,nox1j4t16,nox1j4t36⟩
  · exact ⟨nox1j5t0,nox1j5t4,nox1j5t16,nox1j5t36⟩
  · exact ⟨nox1j6t0,nox1j6t4,nox1j6t16,nox1j6t36⟩
  · exact ⟨nox1j7t0,nox1j7t4,nox1j7t16,nox1j7t36⟩
  · exact ⟨nox1j8t0,nox1j8t4,nox1j8t16,nox1j8t36⟩
  · exact ⟨nox1j9t0,nox1j9t4,nox1j9t16,nox1j9t36⟩
  · exact ⟨nox1j10t0,nox1j10t4,nox1j10t16,nox1j10t36⟩
  · exact ⟨nox1j11t0,nox1j11t4,nox1j11t16,nox1j11t36⟩
  · exact ⟨nox1j12t0,nox1j12t4,nox1j12t16,nox1j12t36⟩
  · exact ⟨nox1j13t0,nox1j13t4,nox1j13t16,nox1j13t36⟩
  · exact ⟨nox1j14t0,nox1j14t4,nox1j14t16,nox1j14t36⟩
  · exact ⟨nox1j15t0,nox1j15t4,nox1j15t16,nox1j15t36⟩
  · exact ⟨nox1j16t0,nox1j16t4,nox1j16t16,nox1j16t36⟩
  · exact ⟨nox1j17t0,nox1j17t4,nox1j17t16,nox1j17t36⟩
  · exact ⟨nox1j18t0,nox1j18t4,nox1j18t16,nox1j18t36⟩
  · exact ⟨nox1j19t0,nox1j19t4,nox1j19t16,nox1j19t36⟩
  · exact ⟨nox1j20t0,nox1j20t4,nox1j20t16,nox1j20t36⟩
  · exact ⟨nox1j21t0,nox1j21t4,nox1j21t16,nox1j21t36⟩
  · exact ⟨nox1j22t0,nox1j22t4,nox1j22t16,nox1j22t36⟩
  · exact ⟨nox1j23t0,nox1j23t4,nox1j23t16,nox1j23t36⟩
  · exact ⟨nox1j24t0,nox1j24t4,nox1j24t16,nox1j24t36⟩
  · exact ⟨nox1j25t0,nox1j25t4,nox1j25t16,nox1j25t36⟩
  · exact ⟨nox1j26t0,nox1j26t4,nox1j26t16,nox1j26t36⟩
  · exact ⟨nox1j27t0,nox1j27t4,nox1j27t16,nox1j27t36⟩
  · exact ⟨nox1j28t0,nox1j28t4,nox1j28t16,nox1j28t36⟩
  · exact ⟨nox1j29t0,nox1j29t4,nox1j29t16,nox1j29t36⟩
  · exact ⟨nox1j30t0,nox1j30t4,nox1j30t16,nox1j30t36⟩
  · exact ⟨nox1j31t0,nox1j31t4,nox1j31t16,nox1j31t36⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 900000000 in
theorem wideDone : WideRows := by
  have aux : ∀ k : ℕ, 9 ≤ k → k ≤ 92 → k=10 ∨
      (No (rectangular k (width k) false false) ∧
       No (rectangular k (width k) false true) ∧
       No (rectangular k (width k) true false)) := by
    intro k h₁ h₂
    interval_cases k
    · exact .inr ⟨nok9x0, nok9x1, nok9x2⟩
    · exact .inl rfl
    · exact .inr ⟨nok11x0, nok11x1, nok11x2⟩
    · exact .inr ⟨nok12x0, nok12x1, nok12x2⟩
    · exact .inr ⟨nok13x0, nok13x1, nok13x2⟩
    · exact .inr ⟨nok14x0, nok14x1, nok14x2⟩
    · exact .inr ⟨nok15x0, nok15x1, nok15x2⟩
    · exact .inr ⟨nok16x0, nok16x1, nok16x2⟩
    · exact .inr ⟨nok17x0, nok17x1, nok17x2⟩
    · exact .inr ⟨nok18x0, nok18x1, nok18x2⟩
    · exact .inr ⟨nok19x0, nok19x1, nok19x2⟩
    · exact .inr ⟨nok20x0, nok20x1, nok20x2⟩
    · exact .inr ⟨nok21x0, nok21x1, nok21x2⟩
    · exact .inr ⟨nok22x0, nok22x1, nok22x2⟩
    · exact .inr ⟨nok23x0, nok23x1, nok23x2⟩
    · exact .inr ⟨nok24x0, nok24x1, nok24x2⟩
    · exact .inr ⟨nok25x0, nok25x1, nok25x2⟩
    · exact .inr ⟨nok26x0, nok26x1, nok26x2⟩
    · exact .inr ⟨nok27x0, nok27x1, nok27x2⟩
    · exact .inr ⟨nok28x0, nok28x1, nok28x2⟩
    · exact .inr ⟨nok29x0, nok29x1, nok29x2⟩
    · exact .inr ⟨nok30x0, nok30x1, nok30x2⟩
    · exact .inr ⟨nok31x0, nok31x1, nok31x2⟩
    · exact .inr ⟨nok32x0, nok32x1, nok32x2⟩
    · exact .inr ⟨nok33x0, nok33x1, nok33x2⟩
    · exact .inr ⟨nok34x0, nok34x1, nok34x2⟩
    · exact .inr ⟨nok35x0, nok35x1, nok35x2⟩
    · exact .inr ⟨nok36x0, nok36x1, nok36x2⟩
    · exact .inr ⟨nok37x0, nok37x1, nok37x2⟩
    · exact .inr ⟨nok38x0, nok38x1, nok38x2⟩
    · exact .inr ⟨nok39x0, nok39x1, nok39x2⟩
    · exact .inr ⟨nok40x0, nok40x1, nok40x2⟩
    · exact .inr ⟨nok41x0, nok41x1, nok41x2⟩
    · exact .inr ⟨nok42x0, nok42x1, nok42x2⟩
    · exact .inr ⟨nok43x0, nok43x1, nok43x2⟩
    · exact .inr ⟨nok44x0, nok44x1, nok44x2⟩
    · exact .inr ⟨nok45x0, nok45x1, nok45x2⟩
    · exact .inr ⟨nok46x0, nok46x1, nok46x2⟩
    · exact .inr ⟨nok47x0, nok47x1, nok47x2⟩
    · exact .inr ⟨nok48x0, nok48x1, nok48x2⟩
    · exact .inr ⟨nok49x0, nok49x1, nok49x2⟩
    · exact .inr ⟨nok50x0, nok50x1, nok50x2⟩
    · exact .inr ⟨nok51x0, nok51x1, nok51x2⟩
    · exact .inr ⟨nok52x0, nok52x1, nok52x2⟩
    · exact .inr ⟨nok53x0, nok53x1, nok53x2⟩
    · exact .inr ⟨nok54x0, nok54x1, nok54x2⟩
    · exact .inr ⟨nok55x0, nok55x1, nok55x2⟩
    · exact .inr ⟨nok56x0, nok56x1, nok56x2⟩
    · exact .inr ⟨nok57x0, nok57x1, nok57x2⟩
    · exact .inr ⟨nok58x0, nok58x1, nok58x2⟩
    · exact .inr ⟨nok59x0, nok59x1, nok59x2⟩
    · exact .inr ⟨nok60x0, nok60x1, nok60x2⟩
    · exact .inr ⟨nok61x0, nok61x1, nok61x2⟩
    · exact .inr ⟨nok62x0, nok62x1, nok62x2⟩
    · exact .inr ⟨nok63x0, nok63x1, nok63x2⟩
    · exact .inr ⟨nok64x0, nok64x1, nok64x2⟩
    · exact .inr ⟨nok65x0, nok65x1, nok65x2⟩
    · exact .inr ⟨nok66x0, nok66x1, nok66x2⟩
    · exact .inr ⟨nok67x0, nok67x1, nok67x2⟩
    · exact .inr ⟨nok68x0, nok68x1, nok68x2⟩
    · exact .inr ⟨nok69x0, nok69x1, nok69x2⟩
    · exact .inr ⟨nok70x0, nok70x1, nok70x2⟩
    · exact .inr ⟨nok71x0, nok71x1, nok71x2⟩
    · exact .inr ⟨nok72x0, nok72x1, nok72x2⟩
    · exact .inr ⟨nok73x0, nok73x1, nok73x2⟩
    · exact .inr ⟨nok74x0, nok74x1, nok74x2⟩
    · exact .inr ⟨nok75x0, nok75x1, nok75x2⟩
    · exact .inr ⟨nok76x0, nok76x1, nok76x2⟩
    · exact .inr ⟨nok77x0, nok77x1, nok77x2⟩
    · exact .inr ⟨nok78x0, nok78x1, nok78x2⟩
    · exact .inr ⟨nok79x0, nok79x1, nok79x2⟩
    · exact .inr ⟨nok80x0, nok80x1, nok80x2⟩
    · exact .inr ⟨nok81x0, nok81x1, nok81x2⟩
    · exact .inr ⟨nok82x0, nok82x1, nok82x2⟩
    · exact .inr ⟨nok83x0, nok83x1, nok83x2⟩
    · exact .inr ⟨nok84x0, nok84x1, nok84x2⟩
    · exact .inr ⟨nok85x0, nok85x1, nok85x2⟩
    · exact .inr ⟨nok86x0, nok86x1, nok86x2⟩
    · exact .inr ⟨nok87x0, nok87x1, nok87x2⟩
    · exact .inr ⟨nok88x0, nok88x1, nok88x2⟩
    · exact .inr ⟨nok89x0, nok89x1, nok89x2⟩
    · exact .inr ⟨nok90x0, nok90x1, nok90x2⟩
    · exact .inr ⟨nok91x0, nok91x1, nok91x2⟩
    · exact .inr ⟨nok92x0, nok92x1, nok92x2⟩
  intro k h₁ hne h₂
  exact (aux k h₁ h₂).resolve_left hne

theorem coreDone : Core7 := ⟨nok7x0,nok7x1⟩

theorem edgeDone : Edge7 := by
  intro s
  cases s
  · exact ⟨noy0,noy4s0,zc0,noz4s0,xc0⟩
  · exact ⟨noy1,noy4s1,zc1,noz4s1,xc1⟩

end LargePairReview.FifthMasks
