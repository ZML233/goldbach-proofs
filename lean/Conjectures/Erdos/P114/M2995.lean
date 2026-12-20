import Conjectures.Erdos.P114.M2854
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_448Parts : List Piece :=
  [⟨8790016,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩,⟨⟨46,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩,⟨⟨40,48⟩,true,0⟩],[⟨⟨0,67⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_448 : Block grid 35 8 448 449 107 :=
  single grid 35 8 448 107 ⟨1310720000,⟨-960360000,-926740000⟩,⟨-926860000,-892000000⟩,⟨-192099000,-188478000⟩,⟨-170475000,-164130000⟩,⟨97944000,108231000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_448Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_449Parts : List Piece :=
  [⟨8790016,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,46⟩,true,0⟩,⟨⟨46,47⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,40⟩,true,0⟩,⟨⟨40,48⟩,true,0⟩],[⟨⟨0,68⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_449 : Block grid 35 8 449 450 110 :=
  single grid 35 8 449 110 ⟨1310720000,⟨-992540000,-960240000⟩,⟨-892120000,-856060000⟩,⟨-191013000,-187050000⟩,⟨-169260000,-162789000⟩,⟨100029000,110238000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_449Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_450Parts : List Piece :=
  [⟨8790016,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩],[⟨⟨0,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_450 : Block grid 35 8 450 451 111 :=
  single grid 35 8 450 111 ⟨1310720000,⟨-1023380000,-992420000⟩,⟨-856180000,-818940000⟩,⟨-189813000,-185508000⟩,⟨-168021000,-161424000⟩,⟨102099000,112227000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_450Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_451Parts : List Piece :=
  [⟨8790016,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,63⟩,true,0⟩,⟨⟨63,64⟩,true,0⟩,⟨⟨64,65⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩,⟨⟨63,64⟩,true,0⟩,⟨⟨64,66⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩],[⟨⟨0,71⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_451 : Block grid 35 8 451 452 114 :=
  single grid 35 8 451 114 ⟨1310720000,⟨-1052840000,-1023260000⟩,⟨-819060000,-780720000⟩,⟨-188496000,-183855000⟩,⟨-166755000,-160035000⟩,⟨104154000,114201000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_451Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_452Parts : List Piece :=
  [⟨8790016,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,63⟩,true,0⟩,⟨⟨63,64⟩,true,0⟩,⟨⟨64,65⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩,⟨⟨64,67⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩],[⟨⟨0,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_452 : Block grid 35 8 452 453 116 :=
  single grid 35 8 452 116 ⟨1310720000,⟨-1080860000,-1052720000⟩,⟨-780840000,-741440000⟩,⟨-187068000,-182091000⟩,⟨-165465000,-158622000⟩,⟨106191000,116157000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_452Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_453Parts : List Piece :=
  [⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩,⟨⟨63,64⟩,true,0⟩,⟨⟨64,66⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨64,66⟩,true,0⟩,⟨⟨66,67⟩,true,0⟩,⟨⟨67,68⟩,true,0⟩,⟨⟨68,69⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩],[⟨⟨0,73⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_453 : Block grid 35 8 453 454 118 :=
  single grid 35 8 453 118 ⟨1310720000,⟨-1107420000,-1080740000⟩,⟨-741560000,-701160000⟩,⟨-185526000,-180216000⟩,⟨-164148000,-157185000⟩,⟨108213000,118095000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_453Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_454Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩,⟨⟨46,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩,⟨⟨64,67⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩,⟨⟨67,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_454 : Block grid 35 8 454 455 120 :=
  single grid 35 8 454 120 ⟨1310720000,⟨-1132480000,-1107300000⟩,⟨-701280000,-659920000⟩,⟨-183873000,-178233000⟩,⟨-162807000,-155724000⟩,⟨110220000,120015000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_454Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_455Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨65,68⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨68,71⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_455 : Block grid 35 8 455 456 120 :=
  single grid 35 8 455 120 ⟨1310720000,⟨-1156000000,-1132360000⟩,⟨-660040000,-617800000⟩,⟨-182109000,-176145000⟩,⟨-161442000,-154239000⟩,⟨112209000,121917000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_455Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_456Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩,⟨⟨63,66⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩,⟨⟨67,68⟩,true,0⟩,⟨⟨68,69⟩,true,0⟩,⟨⟨69,70⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨68,70⟩,true,0⟩,⟨⟨70,71⟩,true,0⟩,⟨⟨71,72⟩,true,0⟩,⟨⟨72,73⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_456 : Block grid 35 8 456 457 123 :=
  single grid 35 8 456 123 ⟨1310720000,⟨-1177960000,-1155880000⟩,⟨-617920000,-574840000⟩,⟨-180234000,-173949000⟩,⟨-160053000,-152733000⟩,⟨114183000,123798000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_456Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_457Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨64,67⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨69,71⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,71⟩,true,0⟩,⟨⟨71,72⟩,true,0⟩,⟨⟨72,74⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_457 : Block grid 35 8 457 458 124 :=
  single grid 35 8 457 124 ⟨1310720000,⟨-1198320000,-1177840000⟩,⟨-574960000,-531080000⟩,⟨-178251000,-171648000⟩,⟨-158640000,-151200000⟩,⟨116139000,125664000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_457Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_458Parts : List Piece :=
  [⟨17580032,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨65,68⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,72⟩,true,0⟩,⟨⟨72,75⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_458 : Block grid 35 8 458 459 125 :=
  single grid 35 8 458 125 ⟨1310720000,⟨-1217060000,-1198200000⟩,⟨-531200000,-486620000⟩,⟨-176163000,-169242000⟩,⟨-157203000,-149649000⟩,⟨118077000,127512000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_458Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_459Parts : List Piece :=
  [⟨17580032,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨64,66⟩,true,0⟩,⟨⟨66,69⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨71,73⟩,true,0⟩,⟨⟨73,76⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_459 : Block grid 35 8 459 460 126 :=
  single grid 35 8 459 126 ⟨1310720000,⟨-1234160000,-1216940000⟩,⟨-486740000,-441500000⟩,⟨-173967000,-166737000⟩,⟨-155742000,-148071000⟩,⟨119997000,129339000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_459Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_460Parts : List Piece :=
  [⟨17580032,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩,⟨⟨67,70⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨72,74⟩,true,0⟩,⟨⟨74,77⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_460 : Block grid 35 8 460 461 126 :=
  single grid 35 8 460 126 ⟨1310720000,⟨-1249560000,-1234040000⟩,⟨-441620000,-395780000⟩,⟨-171666000,-164130000⟩,⟨-154257000,-146475000⟩,⟨121899000,131145000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_460Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_461Parts : List Piece :=
  [⟨17580032,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨68,71⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩,⟨⟨46,49⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,77⟩,true,0⟩,⟨⟨77,80⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_461 : Block grid 35 8 461 462 130 :=
  single grid 35 8 461 130 ⟨1310720000,⟨-1263300000,-1249440000⟩,⟨-395900000,-349520000⟩,⟨-169260000,-161424000⟩,⟨-152751000,-144855000⟩,⟨123780000,132933000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_461Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_462Parts : List Piece :=
  [⟨17580032,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,69⟩,true,0⟩,⟨⟨69,72⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,77⟩,true,0⟩,⟨⟨77,78⟩,true,0⟩,⟨⟨78,79⟩,true,0⟩,⟨⟨79,80⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩,⟨⟨77,80⟩,true,0⟩,⟨⟨82,83⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_462 : Block grid 35 8 462 463 131 :=
  single grid 35 8 462 131 ⟨1310720000,⟨-1275300000,-1263180000⟩,⟨-349640000,-302780000⟩,⟨-166755000,-158622000⟩,⟨-151218000,-143211000⟩,⟨125646000,134700000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_462Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_463Parts : List Piece :=
  [⟨17580032,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨68,70⟩,true,0⟩,⟨⟨70,73⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩,⟨⟨79,80⟩,true,0⟩,⟨⟨80,81⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩,⟨⟨76,79⟩,true,0⟩,⟨⟨79,82⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩,⟨⟨82,84⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_463 : Block grid 35 8 463 464 132 :=
  single grid 35 8 463 132 ⟨1310720000,⟨-1285580000,-1275180000⟩,⟨-302900000,-255640000⟩,⟨-164148000,-155724000⟩,⟨-149667000,-141549000⟩,⟨127494000,136449000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_463Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_464Parts : List Piece :=
  [⟨17580032,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,71⟩,true,0⟩,⟨⟨71,74⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩,⟨⟨76,79⟩,true,0⟩,⟨⟨79,80⟩,true,0⟩,⟨⟨80,82⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_464 : Block grid 35 8 464 465 131 :=
  single grid 35 8 464 131 ⟨1310720000,⟨-1294120000,-1285460000⟩,⟨-255760000,-208140000⟩,⟨-161442000,-152733000⟩,⟨-148089000,-139863000⟩,⟨129321000,138174000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_464Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_465Parts : List Piece :=
  [⟨17580032,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,72⟩,true,0⟩,⟨⟨72,75⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩,⟨⟨77,80⟩,true,0⟩,⟨⟨81,83⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩,⟨⟨81,84⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩,⟨⟨80,83⟩,true,0⟩,⟨⟨84,86⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,83⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_465 : Block grid 35 8 465 466 133 :=
  single grid 35 8 465 133 ⟨1310720000,⟨-1300920000,-1294000000⟩,⟨-208260000,-160380000⟩,⟨-158640000,-149649000⟩,⟨-146493000,-138156000⟩,⟨131127000,139881000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_465Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_466Parts : List Piece :=
  [⟨17580032,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨71,73⟩,true,0⟩,⟨⟨74,76⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,50⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩,⟨⟨82,84⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩,⟨⟨79,82⟩,true,0⟩,⟨⟨82,85⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩,⟨⟨76,81⟩,true,0⟩,⟨⟨81,84⟩,true,0⟩,⟨⟨84,87⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_466 : Block grid 35 8 466 467 134 :=
  single grid 35 8 466 134 ⟨1310720000,⟨-1305940000,-1300800000⟩,⟨-160500000,-112380000⟩,⟨-155742000,-146475000⟩,⟨-144873000,-136431000⟩,⟨132915000,141567000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_466Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_467Parts : List Piece :=
  [⟨17580032,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨75,77⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩,⟨⟨79,82⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩,⟨⟨80,83⟩,true,0⟩,⟨⟨83,86⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩,⟨⟨82,85⟩,true,0⟩,⟨⟨85,88⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_467 : Block grid 35 8 467 468 134 :=
  single grid 35 8 467 134 ⟨1310720000,⟨-1309200000,-1305820000⟩,⟨-112500000,-64240000⟩,⟨-152751000,-143211000⟩,⟨-143229000,-134682000⟩,⟨134682000,143229000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_467Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_468Parts : List Piece :=
  [⟨17580032,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨73,75⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩,⟨⟨80,83⟩,true,0⟩,⟨⟨83,84⟩,true,0⟩,⟨⟨84,85⟩,true,0⟩,⟨⟨85,86⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_468 : Block grid 35 8 468 469 134 :=
  single grid 35 8 468 134 ⟨1310720000,⟨-1310680000,-1309080000⟩,⟨-64360000,-16020000⟩,⟨-149667000,-139863000⟩,⟨-141567000,-132915000⟩,⟨136431000,144873000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_468Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_469Parts : List Piece :=
  [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨41,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨48,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩,⟨⟨76,81⟩,true,0⟩,⟨⟨81,84⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩,⟨⟨82,85⟩,true,0⟩,⟨⟨85,88⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,true,0⟩,⟨⟨84,87⟩,true,0⟩,⟨⟨88,90⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_469 : Block grid 35 8 469 470 135 :=
  single grid 35 8 469 135 ⟨1310720000,⟨-1310720000,-1310260000⟩,⟨-16140000,32220000⟩,⟨-146493000,-136431000⟩,⟨-139881000,-131127000⟩,⟨138156000,146493000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_469Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_470Parts : List Piece :=
  [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨41,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩,⟨⟨76,79⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩,⟨⟨76,81⟩,true,0⟩,⟨⟨81,87⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,83⟩,true,0⟩,⟨⟨83,86⟩,true,0⟩,⟨⟨86,89⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,true,0⟩,⟨⟨85,88⟩,true,0⟩,⟨⟨90,91⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_470 : Block grid 35 8 470 471 136 :=
  single grid 35 8 470 136 ⟨1310720000,⟨-1310380000,-1308180000⟩,⟨32100000,80420000⟩,⟨-143229000,-132915000⟩,⟨-138174000,-129321000⟩,⟨139863000,148089000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_470Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_471Parts : List Piece :=
  [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨41,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩]⟩,
   ⟨21975040,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,true,0⟩,⟨⟨84,87⟩,true,0⟩,⟨⟨87,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,true,0⟩,⟨⟨85,91⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_471 : Block grid 35 8 471 472 136 :=
  single grid 35 8 471 136 ⟨1310720000,⟨-1308300000,-1304340000⟩,⟨80300000,128520000⟩,⟨-139881000,-129321000⟩,⟨-136449000,-127494000⟩,⟨141549000,149667000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_471Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_472Parts : List Piece :=
  [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨41,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,80⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,83⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,true,0⟩,⟨⟨85,88⟩,true,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩,⟨⟨86,92⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_472 : Block grid 35 8 472 473 135 :=
  single grid 35 8 472 135 ⟨1310720000,⟨-1304460000,-1298720000⟩,⟨128400000,176440000⟩,⟨-136449000,-125646000⟩,⟨-134700000,-125646000⟩,⟨143211000,151218000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_472Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_473Parts : List Piece :=
  [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨41,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,81⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,37⟩,true,0⟩,⟨⟨37,41⟩,true,0⟩,⟨⟨45,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,true,0⟩,⟨⟨87,90⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩,⟨⟨86,89⟩,true,0⟩,⟨⟨89,90⟩,true,0⟩,⟨⟨90,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩,⟨⟨81,87⟩,true,0⟩,⟨⟨87,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_473 : Block grid 35 8 473 474 136 :=
  single grid 35 8 473 136 ⟨1310720000,⟨-1298840000,-1291360000⟩,⟨176320000,224140000⟩,⟨-132933000,-121899000⟩,⟨-132933000,-123780000⟩,⟨144855000,152751000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_473Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_474Parts : List Piece :=
  [⟨17580032,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨42,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,82⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,38⟩,true,0⟩,⟨⟨38,42⟩,true,0⟩,⟨⟨46,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,true,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩,⟨⟨81,87⟩,true,0⟩,⟨⟨87,90⟩,true,0⟩,⟨⟨90,91⟩,true,0⟩,⟨⟨91,92⟩,true,0⟩,⟨⟨92,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩,⟨⟨82,88⟩,true,0⟩,⟨⟨88,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩,⟨⟨73,85⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_474 : Block grid 35 8 474 475 136 :=
  single grid 35 8 474 136 ⟨1310720000,⟨-1291480000,-1282240000⟩,⟨224020000,271520000⟩,⟨-129339000,-118077000⟩,⟨-131145000,-121899000⟩,⟨146475000,154257000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_474Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_475Parts : List Piece :=
  [⟨17580032,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨42,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,83⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,38⟩,true,0⟩,⟨⟨38,42⟩,true,0⟩,⟨⟨46,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩]⟩,
   ⟨26370048,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩,⟨⟨81,87⟩,true,0⟩,⟨⟨87,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,true,0⟩,⟨⟨83,89⟩,true,0⟩,⟨⟨89,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩,⟨⟨73,85⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_475 : Block grid 35 8 475 476 135 :=
  single grid 35 8 475 135 ⟨1310720000,⟨-1282360000,-1271360000⟩,⟨271400000,318520000⟩,⟨-125664000,-114183000⟩,⟨-129339000,-119997000⟩,⟨148071000,155742000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_475Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_476Parts : List Piece :=
  [⟨17580032,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨42,51⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,84⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,38⟩,true,0⟩,⟨⟨46,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩,⟨⟨86,92⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩,⟨⟨82,88⟩,true,0⟩,⟨⟨88,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩,⟨⟨84,90⟩,true,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,true,0⟩,⟨⟨74,86⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_476 : Block grid 35 8 476 477 135 :=
  single grid 35 8 476 135 ⟨1310720000,⟨-1271480000,-1258780000⟩,⟨318400000,365120000⟩,⟨-121917000,-110220000⟩,⟨-127512000,-118077000⟩,⟨149649000,157203000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_476Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_477Parts : List Piece :=
  [⟨17580032,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨42,51⟩,true,0⟩],[⟨⟨0,42⟩,false,0⟩,⟨⟨42,84⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,40⟩,true,0⟩,⟨⟨53,56⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩,⟨⟨81,87⟩,true,0⟩,⟨⟨87,93⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,true,0⟩,⟨⟨83,89⟩,true,0⟩,⟨⟨89,92⟩,true,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩,⟨⟨84,90⟩,true,0⟩,⟨⟨90,93⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,87⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_477 : Block grid 35 8 477 478 135 :=
  single grid 35 8 477 135 ⟨1310720000,⟨-1258900000,-1244500000⟩,⟨365000000,411200000⟩,⟨-118095000,-106191000⟩,⟨-125664000,-116139000⟩,⟨151200000,158640000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_477Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_478Parts : List Piece :=
  [⟨17580032,[⟨⟨0,34⟩,true,0⟩,⟨⟨42,51⟩,true,0⟩,⟨⟨55,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩],[⟨⟨0,42⟩,false,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,39⟩,true,0⟩,⟨⟨53,56⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩,⟨⟨82,88⟩,true,0⟩,⟨⟨88,91⟩,true,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩,⟨⟨84,90⟩,true,0⟩,⟨⟨90,93⟩,true,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩,⟨⟨73,85⟩,true,0⟩,⟨⟨85,91⟩,true,0⟩,⟨⟨91,94⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,88⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_478 : Block grid 35 8 478 479 135 :=
  single grid 35 8 478 135 ⟨1310720000,⟨-1244620000,-1228520000⟩,⟨411080000,456720000⟩,⟨-114201000,-102099000⟩,⟨-123798000,-114183000⟩,⟨152733000,160053000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_478Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_479Parts : List Piece :=
  [⟨17580032,[⟨⟨0,34⟩,true,0⟩,⟨⟨46,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩],[⟨⟨0,43⟩,false,0⟩,⟨⟨43,86⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,38⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,true,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩,⟨⟨84,90⟩,true,0⟩,⟨⟨90,93⟩,true,0⟩,⟨⟨93,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,true,0⟩,⟨⟨74,86⟩,true,0⟩,⟨⟨86,92⟩,true,0⟩,⟨⟨92,95⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,true,0⟩,⟨⟨76,89⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_479 : Block grid 35 8 479 480 135 :=
  single grid 35 8 479 135 ⟨1310720000,⟨-1228640000,-1210880000⟩,⟨456600000,501640000⟩,⟨-110238000,-97944000⟩,⟨-121917000,-112209000⟩,⟨154239000,161442000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_479Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_0 : Block grid 35 8 448 450 217 :=
  SexticBands.join (i:=448) (j:=449) (k:=450) (u:=107) (v:=110) r035_008_448 r035_008_449
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_1 : Block grid 35 8 450 452 225 :=
  SexticBands.join (i:=450) (j:=451) (k:=452) (u:=111) (v:=114) r035_008_450 r035_008_451
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_2 : Block grid 35 8 452 454 234 :=
  SexticBands.join (i:=452) (j:=453) (k:=454) (u:=116) (v:=118) r035_008_452 r035_008_453
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_3 : Block grid 35 8 454 456 240 :=
  SexticBands.join (i:=454) (j:=455) (k:=456) (u:=120) (v:=120) r035_008_454 r035_008_455
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_4 : Block grid 35 8 456 458 247 :=
  SexticBands.join (i:=456) (j:=457) (k:=458) (u:=123) (v:=124) r035_008_456 r035_008_457
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_5 : Block grid 35 8 458 460 251 :=
  SexticBands.join (i:=458) (j:=459) (k:=460) (u:=125) (v:=126) r035_008_458 r035_008_459
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_6 : Block grid 35 8 460 462 256 :=
  SexticBands.join (i:=460) (j:=461) (k:=462) (u:=126) (v:=130) r035_008_460 r035_008_461
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_7 : Block grid 35 8 462 464 263 :=
  SexticBands.join (i:=462) (j:=463) (k:=464) (u:=131) (v:=132) r035_008_462 r035_008_463
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_8 : Block grid 35 8 464 466 264 :=
  SexticBands.join (i:=464) (j:=465) (k:=466) (u:=131) (v:=133) r035_008_464 r035_008_465
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_9 : Block grid 35 8 466 468 268 :=
  SexticBands.join (i:=466) (j:=467) (k:=468) (u:=134) (v:=134) r035_008_466 r035_008_467
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_10 : Block grid 35 8 468 470 269 :=
  SexticBands.join (i:=468) (j:=469) (k:=470) (u:=134) (v:=135) r035_008_468 r035_008_469
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_11 : Block grid 35 8 470 472 272 :=
  SexticBands.join (i:=470) (j:=471) (k:=472) (u:=136) (v:=136) r035_008_470 r035_008_471
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_12 : Block grid 35 8 472 474 271 :=
  SexticBands.join (i:=472) (j:=473) (k:=474) (u:=135) (v:=136) r035_008_472 r035_008_473
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_13 : Block grid 35 8 474 476 271 :=
  SexticBands.join (i:=474) (j:=475) (k:=476) (u:=136) (v:=135) r035_008_474 r035_008_475
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_14 : Block grid 35 8 476 478 270 :=
  SexticBands.join (i:=476) (j:=477) (k:=478) (u:=135) (v:=135) r035_008_476 r035_008_477
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_0_15 : Block grid 35 8 478 480 270 :=
  SexticBands.join (i:=478) (j:=479) (k:=480) (u:=135) (v:=135) r035_008_478 r035_008_479
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_1_0 : Block grid 35 8 448 452 442 :=
  SexticBands.join (i:=448) (j:=450) (k:=452) (u:=217) (v:=225) partA035W008R448_0_0 partA035W008R448_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_1_1 : Block grid 35 8 452 456 474 :=
  SexticBands.join (i:=452) (j:=454) (k:=456) (u:=234) (v:=240) partA035W008R448_0_2 partA035W008R448_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_1_2 : Block grid 35 8 456 460 498 :=
  SexticBands.join (i:=456) (j:=458) (k:=460) (u:=247) (v:=251) partA035W008R448_0_4 partA035W008R448_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_1_3 : Block grid 35 8 460 464 519 :=
  SexticBands.join (i:=460) (j:=462) (k:=464) (u:=256) (v:=263) partA035W008R448_0_6 partA035W008R448_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_1_4 : Block grid 35 8 464 468 532 :=
  SexticBands.join (i:=464) (j:=466) (k:=468) (u:=264) (v:=268) partA035W008R448_0_8 partA035W008R448_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_1_5 : Block grid 35 8 468 472 541 :=
  SexticBands.join (i:=468) (j:=470) (k:=472) (u:=269) (v:=272) partA035W008R448_0_10 partA035W008R448_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_1_6 : Block grid 35 8 472 476 542 :=
  SexticBands.join (i:=472) (j:=474) (k:=476) (u:=271) (v:=271) partA035W008R448_0_12 partA035W008R448_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_1_7 : Block grid 35 8 476 480 540 :=
  SexticBands.join (i:=476) (j:=478) (k:=480) (u:=270) (v:=270) partA035W008R448_0_14 partA035W008R448_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_2_0 : Block grid 35 8 448 456 916 :=
  SexticBands.join (i:=448) (j:=452) (k:=456) (u:=442) (v:=474) partA035W008R448_1_0 partA035W008R448_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_2_1 : Block grid 35 8 456 464 1017 :=
  SexticBands.join (i:=456) (j:=460) (k:=464) (u:=498) (v:=519) partA035W008R448_1_2 partA035W008R448_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_2_2 : Block grid 35 8 464 472 1073 :=
  SexticBands.join (i:=464) (j:=468) (k:=472) (u:=532) (v:=541) partA035W008R448_1_4 partA035W008R448_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_2_3 : Block grid 35 8 472 480 1082 :=
  SexticBands.join (i:=472) (j:=476) (k:=480) (u:=542) (v:=540) partA035W008R448_1_6 partA035W008R448_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_3_0 : Block grid 35 8 448 464 1933 :=
  SexticBands.join (i:=448) (j:=456) (k:=464) (u:=916) (v:=1017) partA035W008R448_2_0 partA035W008R448_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_3_1 : Block grid 35 8 464 480 2155 :=
  SexticBands.join (i:=464) (j:=472) (k:=480) (u:=1073) (v:=1082) partA035W008R448_2_2 partA035W008R448_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R448_4_0 : Block grid 35 8 448 480 4088 :=
  SexticBands.join (i:=448) (j:=464) (k:=480) (u:=1933) (v:=2155) partA035W008R448_3_0 partA035W008R448_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA035W008R448 : Block grid 35 8 448 480 4088 := partA035W008R448_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_416Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_416 : Block grid 35 8 416 417 0 :=
  single grid 35 8 416 0 ⟨1310720000,⟨456600000,501640000⟩,⟨-1228640000,-1210880000⟩,⟨-172827000,-165447000⟩,⟨-194985000,-193050000⟩,⟨25254000,37179000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_416Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_417Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_417 : Block grid 35 8 417 418 0 :=
  single grid 35 8 417 0 ⟨1310720000,⟨411080000,456720000⟩,⟨-1244620000,-1228520000⟩,⟨-175077000,-168003000⟩,⟨-194661000,-192582000⟩,⟨27645000,39546000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_417Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_418Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_418 : Block grid 35 8 418 419 0 :=
  single grid 35 8 418 0 ⟨1310720000,⟨365000000,411200000⟩,⟨-1258900000,-1244500000⟩,⟨-177219000,-170457000⟩,⟨-194307000,-192081000⟩,⟨30030000,41907000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_418Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_419Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_419 : Block grid 35 8 419 420 0 :=
  single grid 35 8 419 0 ⟨1310720000,⟨318400000,365120000⟩,⟨-1271480000,-1258780000⟩,⟨-179256000,-172809000⟩,⟨-193923000,-191553000⟩,⟨32412000,44262000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_419Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_420Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_420 : Block grid 35 8 420 421 0 :=
  single grid 35 8 420 0 ⟨1310720000,⟨271400000,318520000⟩,⟨-1282360000,-1271360000⟩,⟨-181185000,-175059000⟩,⟨-193512000,-190995000⟩,⟨34791000,46608000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_420Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_421Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_421 : Block grid 35 8 421 422 0 :=
  single grid 35 8 421 0 ⟨1310720000,⟨224020000,271520000⟩,⟨-1291480000,-1282240000⟩,⟨-183003000,-177201000⟩,⟨-193068000,-190410000⟩,⟨37161000,48948000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_421Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_422Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_422 : Block grid 35 8 422 423 0 :=
  single grid 35 8 422 0 ⟨1310720000,⟨176320000,224140000⟩,⟨-1298840000,-1291360000⟩,⟨-184713000,-179238000⟩,⟨-192600000,-189795000⟩,⟨39528000,51282000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_422Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_423Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_423 : Block grid 35 8 423 424 0 :=
  single grid 35 8 423 0 ⟨1310720000,⟨128400000,176440000⟩,⟨-1304460000,-1298720000⟩,⟨-186309000,-181167000⟩,⟨-192099000,-189150000⟩,⟨41889000,53607000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_423Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_424Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_424 : Block grid 35 8 424 425 0 :=
  single grid 35 8 424 0 ⟨1310720000,⟨80300000,128520000⟩,⟨-1308300000,-1304340000⟩,⟨-187797000,-182985000⟩,⟨-191571000,-188478000⟩,⟨44244000,55923000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_424Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_425Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_425 : Block grid 35 8 425 426 0 :=
  single grid 35 8 425 0 ⟨1310720000,⟨32100000,80420000⟩,⟨-1310380000,-1308180000⟩,⟨-189168000,-184695000⟩,⟨-191013000,-187779000⟩,⟨46590000,58233000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_425Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_426Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_426 : Block grid 35 8 426 427 0 :=
  single grid 35 8 426 0 ⟨1310720000,⟨-16140000,32220000⟩,⟨-1310720000,-1310260000⟩,⟨-190428000,-186291000⟩,⟨-190428000,-187050000⟩,⟨48930000,60534000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_426Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_427Parts : List Piece :=
  [⟨70320128,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_427 : Block grid 35 8 427 428 12 :=
  single grid 35 8 427 12 ⟨1310720000,⟨-64360000,-16020000⟩,⟨-1310680000,-1309080000⟩,⟨-191571000,-187779000⟩,⟨-189813000,-186291000⟩,⟨51264000,62823000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_427Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_428Parts : List Piece :=
  [⟨8790016,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_428 : Block grid 35 8 428 429 26 :=
  single grid 35 8 428 26 ⟨1310720000,⟨-112500000,-64240000⟩,⟨-1309200000,-1305820000⟩,⟨-192600000,-189150000⟩,⟨-189168000,-185508000⟩,⟨53589000,65106000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_428Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_429Parts : List Piece :=
  [⟨8790016,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_429 : Block grid 35 8 429 430 35 :=
  single grid 35 8 429 35 ⟨1310720000,⟨-160500000,-112380000⟩,⟨-1305940000,-1300800000⟩,⟨-193512000,-190410000⟩,⟨-188496000,-184695000⟩,⟨55905000,67377000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_429Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_430Parts : List Piece :=
  [⟨70320128,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_430 : Block grid 35 8 430 431 41 :=
  single grid 35 8 430 41 ⟨1310720000,⟨-208260000,-160380000⟩,⟨-1300920000,-1294000000⟩,⟨-194307000,-191553000⟩,⟨-187797000,-183855000⟩,⟨58215000,69639000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_430Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_431Parts : List Piece :=
  [⟨70320128,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_431 : Block grid 35 8 431 432 47 :=
  single grid 35 8 431 47 ⟨1310720000,⟨-255760000,-208140000⟩,⟨-1294120000,-1285460000⟩,⟨-194985000,-192582000⟩,⟨-187068000,-182985000⟩,⟨60516000,71889000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_431Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_432Parts : List Piece :=
  [⟨8790016,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_432 : Block grid 35 8 432 433 54 :=
  single grid 35 8 432 54 ⟨1310720000,⟨-302900000,-255640000⟩,⟨-1285580000,-1275180000⟩,⟨-195546000,-193494000⟩,⟨-186309000,-182091000⟩,⟨62805000,74130000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_432Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_433Parts : List Piece :=
  [⟨8790016,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_433 : Block grid 35 8 433 434 59 :=
  single grid 35 8 433 59 ⟨1310720000,⟨-349640000,-302780000⟩,⟨-1275300000,-1263180000⟩,⟨-195990000,-194289000⟩,⟨-185526000,-181167000⟩,⟨65088000,76359000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_433Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_434Parts : List Piece :=
  [⟨8790016,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_434 : Block grid 35 8 434 435 63 :=
  single grid 35 8 434 63 ⟨1310720000,⟨-395900000,-349520000⟩,⟨-1263300000,-1249440000⟩,⟨-196317000,-194967000⟩,⟨-184713000,-180216000⟩,⟨67359000,78576000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_434Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_435Parts : List Piece :=
  [⟨8790016,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_435 : Block grid 35 8 435 436 68 :=
  single grid 35 8 435 68 ⟨1310720000,⟨-441620000,-395780000⟩,⟨-1249560000,-1234040000⟩,⟨-196524000,-195528000⟩,⟨-183873000,-179238000⟩,⟨69621000,80784000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_435Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_436Parts : List Piece :=
  [⟨8790016,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨55,59⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_436 : Block grid 35 8 436 437 72 :=
  single grid 35 8 436 72 ⟨1310720000,⟨-486740000,-441500000⟩,⟨-1234160000,-1216940000⟩,⟨-196608000,-195972000⟩,⟨-183003000,-178233000⟩,⟨71871000,82977000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_436Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_437Parts : List Piece :=
  [⟨8790016,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,45⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_437 : Block grid 35 8 437 438 75 :=
  single grid 35 8 437 75 ⟨1310720000,⟨-531200000,-486620000⟩,⟨-1217060000,-1198200000⟩,⟨-196608000,-196299000⟩,⟨-182109000,-177201000⟩,⟨74112000,85158000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_437Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_438Parts : List Piece :=
  [⟨8790016,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,45⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_438 : Block grid 35 8 438 439 79 :=
  single grid 35 8 438 79 ⟨1310720000,⟨-574960000,-531080000⟩,⟨-1198320000,-1177840000⟩,⟨-196608000,-196416000⟩,⟨-181185000,-176145000⟩,⟨76341000,87324000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_438Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_439Parts : List Piece :=
  [⟨8790016,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,44⟩,true,0⟩,⟨⟨44,48⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_439 : Block grid 35 8 439 440 81 :=
  single grid 35 8 439 81 ⟨1310720000,⟨-617920000,-574840000⟩,⟨-1177960000,-1155880000⟩,⟨-196608000,-196149000⟩,⟨-180234000,-175059000⟩,⟨78558000,89481000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_439Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_440Parts : List Piece :=
  [⟨8790016,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,44⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_440 : Block grid 35 8 440 441 86 :=
  single grid 35 8 440 86 ⟨1310720000,⟨-660040000,-617800000⟩,⟨-1156000000,-1132360000⟩,⟨-196581000,-195765000⟩,⟨-179256000,-173949000⟩,⟨80766000,91623000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_440Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_441Parts : List Piece :=
  [⟨8790016,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩,⟨⟨44,46⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩,⟨⟨39,41⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_441 : Block grid 35 8 441 442 89 :=
  single grid 35 8 441 89 ⟨1310720000,⟨-701280000,-659920000⟩,⟨-1132480000,-1107300000⟩,⟨-196434000,-195264000⟩,⟨-178251000,-172809000⟩,⟨82959000,93750000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_441Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_442Parts : List Piece :=
  [⟨8790016,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩,⟨⟨44,45⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,46⟩,true,0⟩,⟨⟨46,47⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨41,42⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_442 : Block grid 35 8 442 443 92 :=
  single grid 35 8 442 92 ⟨1310720000,⟨-741560000,-701160000⟩,⟨-1107420000,-1080740000⟩,⟨-196167000,-194643000⟩,⟨-177219000,-171648000⟩,⟨85140000,95865000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_442Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_443Parts : List Piece :=
  [⟨8790016,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨44,46⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨42,43⟩,true,0⟩,⟨⟨43,44⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,51⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_443 : Block grid 35 8 443 444 94 :=
  single grid 35 8 443 94 ⟨1310720000,⟨-780840000,-741440000⟩,⟨-1080860000,-1052720000⟩,⟨-195783000,-193905000⟩,⟨-176163000,-170457000⟩,⟨87306000,97962000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_443Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_444Parts : List Piece :=
  [⟨8790016,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨43,45⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩,⟨⟨46,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,55⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_444 : Block grid 35 8 444 445 97 :=
  single grid 35 8 444 97 ⟨1310720000,⟨-819060000,-780720000⟩,⟨-1052840000,-1023260000⟩,⟨-195282000,-193050000⟩,⟨-175077000,-169242000⟩,⟨89463000,100047000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_444Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_445Parts : List Piece :=
  [⟨8790016,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,37⟩,true,0⟩],[⟨⟨0,63⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_445 : Block grid 35 8 445 446 99 :=
  single grid 35 8 445 99 ⟨1310720000,⟨-856180000,-818940000⟩,⟨-1023380000,-992420000⟩,⟨-194661000,-192081000⟩,⟨-173967000,-168003000⟩,⟨91605000,102117000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_445Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_446Parts : List Piece :=
  [⟨8790016,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,58⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨38,46⟩,true,0⟩],[⟨⟨0,64⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_446 : Block grid 35 8 446 447 102 :=
  single grid 35 8 446 102 ⟨1310720000,⟨-892120000,-856060000⟩,⟨-992540000,-960240000⟩,⟨-193923000,-190995000⟩,⟨-172827000,-166737000⟩,⟨93732000,104172000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_446Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_447Parts : List Piece :=
  [⟨8790016,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩,⟨⟨40,48⟩,true,0⟩],[⟨⟨0,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_447 : Block grid 35 8 447 448 105 :=
  single grid 35 8 447 105 ⟨1310720000,⟨-926860000,-892000000⟩,⟨-960360000,-926740000⟩,⟨-193068000,-189795000⟩,⟨-171666000,-165447000⟩,⟨95847000,106209000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_447Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_0 : Block grid 35 8 416 418 0 :=
  SexticBands.join (i:=416) (j:=417) (k:=418) (u:=0) (v:=0) r035_008_416 r035_008_417
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_1 : Block grid 35 8 418 420 0 :=
  SexticBands.join (i:=418) (j:=419) (k:=420) (u:=0) (v:=0) r035_008_418 r035_008_419
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_2 : Block grid 35 8 420 422 0 :=
  SexticBands.join (i:=420) (j:=421) (k:=422) (u:=0) (v:=0) r035_008_420 r035_008_421
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_3 : Block grid 35 8 422 424 0 :=
  SexticBands.join (i:=422) (j:=423) (k:=424) (u:=0) (v:=0) r035_008_422 r035_008_423
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_4 : Block grid 35 8 424 426 0 :=
  SexticBands.join (i:=424) (j:=425) (k:=426) (u:=0) (v:=0) r035_008_424 r035_008_425
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_5 : Block grid 35 8 426 428 12 :=
  SexticBands.join (i:=426) (j:=427) (k:=428) (u:=0) (v:=12) r035_008_426 r035_008_427
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_6 : Block grid 35 8 428 430 61 :=
  SexticBands.join (i:=428) (j:=429) (k:=430) (u:=26) (v:=35) r035_008_428 r035_008_429
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_7 : Block grid 35 8 430 432 88 :=
  SexticBands.join (i:=430) (j:=431) (k:=432) (u:=41) (v:=47) r035_008_430 r035_008_431
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_8 : Block grid 35 8 432 434 113 :=
  SexticBands.join (i:=432) (j:=433) (k:=434) (u:=54) (v:=59) r035_008_432 r035_008_433
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_9 : Block grid 35 8 434 436 131 :=
  SexticBands.join (i:=434) (j:=435) (k:=436) (u:=63) (v:=68) r035_008_434 r035_008_435
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_10 : Block grid 35 8 436 438 147 :=
  SexticBands.join (i:=436) (j:=437) (k:=438) (u:=72) (v:=75) r035_008_436 r035_008_437
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_11 : Block grid 35 8 438 440 160 :=
  SexticBands.join (i:=438) (j:=439) (k:=440) (u:=79) (v:=81) r035_008_438 r035_008_439
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_12 : Block grid 35 8 440 442 175 :=
  SexticBands.join (i:=440) (j:=441) (k:=442) (u:=86) (v:=89) r035_008_440 r035_008_441
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_13 : Block grid 35 8 442 444 186 :=
  SexticBands.join (i:=442) (j:=443) (k:=444) (u:=92) (v:=94) r035_008_442 r035_008_443
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_14 : Block grid 35 8 444 446 196 :=
  SexticBands.join (i:=444) (j:=445) (k:=446) (u:=97) (v:=99) r035_008_444 r035_008_445
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_0_15 : Block grid 35 8 446 448 207 :=
  SexticBands.join (i:=446) (j:=447) (k:=448) (u:=102) (v:=105) r035_008_446 r035_008_447
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_1_0 : Block grid 35 8 416 420 0 :=
  SexticBands.join (i:=416) (j:=418) (k:=420) (u:=0) (v:=0) partA035W008R416_0_0 partA035W008R416_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_1_1 : Block grid 35 8 420 424 0 :=
  SexticBands.join (i:=420) (j:=422) (k:=424) (u:=0) (v:=0) partA035W008R416_0_2 partA035W008R416_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_1_2 : Block grid 35 8 424 428 12 :=
  SexticBands.join (i:=424) (j:=426) (k:=428) (u:=0) (v:=12) partA035W008R416_0_4 partA035W008R416_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_1_3 : Block grid 35 8 428 432 149 :=
  SexticBands.join (i:=428) (j:=430) (k:=432) (u:=61) (v:=88) partA035W008R416_0_6 partA035W008R416_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_1_4 : Block grid 35 8 432 436 244 :=
  SexticBands.join (i:=432) (j:=434) (k:=436) (u:=113) (v:=131) partA035W008R416_0_8 partA035W008R416_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_1_5 : Block grid 35 8 436 440 307 :=
  SexticBands.join (i:=436) (j:=438) (k:=440) (u:=147) (v:=160) partA035W008R416_0_10 partA035W008R416_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_1_6 : Block grid 35 8 440 444 361 :=
  SexticBands.join (i:=440) (j:=442) (k:=444) (u:=175) (v:=186) partA035W008R416_0_12 partA035W008R416_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_1_7 : Block grid 35 8 444 448 403 :=
  SexticBands.join (i:=444) (j:=446) (k:=448) (u:=196) (v:=207) partA035W008R416_0_14 partA035W008R416_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_2_0 : Block grid 35 8 416 424 0 :=
  SexticBands.join (i:=416) (j:=420) (k:=424) (u:=0) (v:=0) partA035W008R416_1_0 partA035W008R416_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_2_1 : Block grid 35 8 424 432 161 :=
  SexticBands.join (i:=424) (j:=428) (k:=432) (u:=12) (v:=149) partA035W008R416_1_2 partA035W008R416_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_2_2 : Block grid 35 8 432 440 551 :=
  SexticBands.join (i:=432) (j:=436) (k:=440) (u:=244) (v:=307) partA035W008R416_1_4 partA035W008R416_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_2_3 : Block grid 35 8 440 448 764 :=
  SexticBands.join (i:=440) (j:=444) (k:=448) (u:=361) (v:=403) partA035W008R416_1_6 partA035W008R416_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_3_0 : Block grid 35 8 416 432 161 :=
  SexticBands.join (i:=416) (j:=424) (k:=432) (u:=0) (v:=161) partA035W008R416_2_0 partA035W008R416_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_3_1 : Block grid 35 8 432 448 1315 :=
  SexticBands.join (i:=432) (j:=440) (k:=448) (u:=551) (v:=764) partA035W008R416_2_2 partA035W008R416_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R416_4_0 : Block grid 35 8 416 448 1476 :=
  SexticBands.join (i:=416) (j:=432) (k:=448) (u:=161) (v:=1315) partA035W008R416_3_0 partA035W008R416_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA035W008R416 : Block grid 35 8 416 448 1476 := partA035W008R416_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
