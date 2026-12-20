import Conjectures.Erdos.P114.M2854
import Conjectures.Erdos.P114.M3016
import Conjectures.Erdos.P114.M3018
import Conjectures.Erdos.P114.M3021
import Conjectures.Erdos.P114.M3025
import Conjectures.Erdos.P114.M3028
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_032Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,76⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩,⟨⟨76,82⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,64⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_032 : Block grid 50 7 32 33 133 :=
  single grid 50 7 32 133 ⟨1310720000,⟨1210880000,1228640000⟩,⟨456600000,501640000⟩,⟨174507000,180234000⟩,⟨8433000,19278000⟩,⟨195651000,196434000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_032Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_033Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,75⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩,⟨⟨76,79⟩,true,0⟩,⟨⟨79,80⟩,true,0⟩,⟨⟨80,81⟩,false,0⟩,⟨⟨81,82⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩,⟨⟨76,81⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,65⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_033 : Block grid 50 7 33 34 134 :=
  single grid 50 7 33 134 ⟨1310720000,⟨1228520000,1244620000⟩,⟨411080000,456720000⟩,⟨176676000,182109000⟩,⟨10842000,21678000⟩,⟨195399000,196317000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_033Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_034Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,73⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩,⟨⟨79,80⟩,false,0⟩,⟨⟨80,81⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,67⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_034 : Block grid 50 7 34 35 133 :=
  single grid 50 7 34 133 ⟨1310720000,⟨1244500000,1258900000⟩,⟨365000000,411200000⟩,⟨178740000,183873000⟩,⟨13251000,24075000⟩,⟨195120000,196167000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_034Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_035Parts : List Piece :=
  [⟨4395008,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,72⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨71,76⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,77⟩,true,0⟩,⟨⟨77,78⟩,true,0⟩,⟨⟨78,79⟩,true,0⟩,⟨⟨79,80⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,58⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,68⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_035 : Block grid 50 7 35 36 133 :=
  single grid 50 7 35 133 ⟨1310720000,⟨1258780000,1271480000⟩,⟨318400000,365120000⟩,⟨180696000,185526000⟩,⟨15657000,26466000⟩,⟨194808000,195990000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_035Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_036Parts : List Piece :=
  [⟨4395008,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,71⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,75⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩,⟨⟨74,76⟩,true,0⟩,⟨⟨76,77⟩,true,0⟩,⟨⟨77,78⟩,true,0⟩,⟨⟨78,79⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,59⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,69⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_036 : Block grid 50 7 36 37 133 :=
  single grid 50 7 36 133 ⟨1310720000,⟨1271360000,1282360000⟩,⟨271400000,318520000⟩,⟨182541000,187068000⟩,⟨18060000,28857000⟩,⟨194469000,195783000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_036Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_037Parts : List Piece :=
  [⟨4395008,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,74⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨72,77⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,60⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,70⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_037 : Block grid 50 7 37 38 128 :=
  single grid 50 7 37 128 ⟨1310720000,⟨1282240000,1291480000⟩,⟨224020000,271520000⟩,⟨184278000,188496000⟩,⟨20460000,31239000⟩,⟨194100000,195546000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_037Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_038Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩,⟨⟨68,70⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,71⟩,true,0⟩,⟨⟨71,72⟩,true,0⟩,⟨⟨72,73⟩,true,0⟩,⟨⟨73,74⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨72,74⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,61⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,71⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_038 : Block grid 50 7 38 39 129 :=
  single grid 50 7 38 129 ⟨1310720000,⟨1291360000,1298840000⟩,⟨176320000,224140000⟩,⟨185904000,189813000⟩,⟨22860000,33621000⟩,⟨193704000,195282000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_038Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_039Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨64,66⟩,true,0⟩,⟨⟨66,69⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨68,70⟩,true,0⟩,⟨⟨70,71⟩,true,0⟩,⟨⟨71,73⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨73,76⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,62⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,72⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_039 : Block grid 50 7 39 40 128 :=
  single grid 50 7 39 128 ⟨1310720000,⟨1298720000,1304460000⟩,⟨128400000,176440000⟩,⟨187416000,191013000⟩,⟨25254000,35994000⟩,⟨193275000,194985000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_039Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_040Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨64,66⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,69⟩,true,0⟩,⟨⟨69,72⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,63⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,73⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_040 : Block grid 50 7 40 41 127 :=
  single grid 50 7 40 127 ⟨1310720000,⟨1304340000,1308300000⟩,⟨80300000,128520000⟩,⟨188817000,192099000⟩,⟨27645000,38364000⟩,⟨192819000,194661000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_040Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_041Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,64⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨69,79⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,74⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_041 : Block grid 50 7 41 42 127 :=
  single grid 50 7 41 127 ⟨1310720000,⟨1308180000,1310380000⟩,⟨32100000,80420000⟩,⟨190104000,193068000⟩,⟨30030000,40728000⟩,⟨192336000,194307000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_041Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_042Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩,⟨⟨64,67⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨68,69⟩,true,0⟩,⟨⟨69,70⟩,true,0⟩,⟨⟨70,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨72,74⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,65⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,76⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_042 : Block grid 50 7 42 43 127 :=
  single grid 50 7 42 127 ⟨1310720000,⟨1310260000,1310720000⟩,⟨-16140000,32220000⟩,⟨191277000,193923000⟩,⟨32412000,43086000⟩,⟨191820000,193923000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_042Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_043Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩,⟨⟨63,66⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩,⟨⟨67,68⟩,true,0⟩,⟨⟨68,70⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨71,73⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,76⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_043 : Block grid 50 7 43 44 126 :=
  single grid 50 7 43 126 ⟨1310720000,⟨1309080000,1310680000⟩,⟨-64360000,-16020000⟩,⟨192336000,194661000⟩,⟨34791000,45435000⟩,⟨191277000,193512000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_043Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_044Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,65⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨64,66⟩,true,0⟩,⟨⟨66,67⟩,true,0⟩,⟨⟨67,69⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨70,72⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨73,84⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_044 : Block grid 50 7 44 45 125 :=
  single grid 50 7 44 125 ⟨1310720000,⟨1305820000,1309200000⟩,⟨-112500000,-64240000⟩,⟨193275000,195282000⟩,⟨37161000,47778000⟩,⟨190704000,193068000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_044Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_045Parts : List Piece :=
  [⟨4395008,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_045 : Block grid 50 7 45 46 122 :=
  single grid 50 7 45 122 ⟨1310720000,⟨1300800000,1305940000⟩,⟨-160500000,-112380000⟩,⟨194100000,195783000⟩,⟨39528000,50115000⟩,⟨190104000,192600000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_045Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_046Parts : List Piece :=
  [⟨4395008,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨68,70⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,82⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_046 : Block grid 50 7 46 47 120 :=
  single grid 50 7 46 120 ⟨1310720000,⟨1294000000,1300920000⟩,⟨-208260000,-160380000⟩,⟨194808000,196167000⟩,⟨41889000,52446000⟩,⟨189477000,192099000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_046Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_047Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_047 : Block grid 50 7 47 48 118 :=
  single grid 50 7 47 118 ⟨1310720000,⟨1285460000,1294120000⟩,⟨-255760000,-208140000⟩,⟨195399000,196434000⟩,⟨44244000,54768000⟩,⟨188817000,191571000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_047Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_048Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_048 : Block grid 50 7 48 49 117 :=
  single grid 50 7 48 117 ⟨1310720000,⟨1275180000,1285580000⟩,⟨-302900000,-255640000⟩,⟨195873000,196581000⟩,⟨46590000,57081000⟩,⟨188133000,191013000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_048Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_049Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_049 : Block grid 50 7 49 50 116 :=
  single grid 50 7 49 116 ⟨1310720000,⟨1263180000,1275300000⟩,⟨-349640000,-302780000⟩,⟨196227000,196608000⟩,⟨48930000,59385000⟩,⟨187416000,190428000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_049Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_050Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_050 : Block grid 50 7 50 51 114 :=
  single grid 50 7 50 114 ⟨1310720000,⟨1249440000,1263300000⟩,⟨-395900000,-349520000⟩,⟨196464000,196608000⟩,⟨51264000,61680000⟩,⟨186675000,189813000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_050Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_051Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_051 : Block grid 50 7 51 52 112 :=
  single grid 50 7 51 112 ⟨1310720000,⟨1234040000,1249560000⟩,⟨-441620000,-395780000⟩,⟨196299000,196608000⟩,⟨53589000,63966000⟩,⟨185904000,189168000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_051Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_052Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_052 : Block grid 50 7 52 53 112 :=
  single grid 50 7 52 112 ⟨1310720000,⟨1216940000,1234160000⟩,⟨-486740000,-441500000⟩,⟨195972000,196602000⟩,⟨55905000,66243000⟩,⟨185106000,188496000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_052Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_053Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_053 : Block grid 50 7 53 54 110 :=
  single grid 50 7 53 110 ⟨1310720000,⟨1198200000,1217060000⟩,⟨-531200000,-486620000⟩,⟨195528000,196482000⟩,⟨58215000,68508000⟩,⟨184278000,187797000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_053Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_054Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_054 : Block grid 50 7 54 55 108 :=
  single grid 50 7 54 108 ⟨1310720000,⟨1177840000,1198320000⟩,⟨-574960000,-531080000⟩,⟨194967000,196245000⟩,⟨60516000,70767000⟩,⟨183423000,187068000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_054Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_055Parts : List Piece :=
  [⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_055 : Block grid 50 7 55 56 106 :=
  single grid 50 7 55 106 ⟨1310720000,⟨1155880000,1177960000⟩,⟨-617920000,-574840000⟩,⟨194289000,195891000⟩,⟨62805000,73011000⟩,⟨182541000,186309000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_055Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_056Parts : List Piece :=
  [⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_056 : Block grid 50 7 56 57 104 :=
  single grid 50 7 56 104 ⟨1310720000,⟨1132360000,1156000000⟩,⟨-660040000,-617800000⟩,⟨193494000,195417000⟩,⟨65088000,75246000⟩,⟨181632000,185526000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_056Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_057Parts : List Piece :=
  [⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_057 : Block grid 50 7 57 58 104 :=
  single grid 50 7 57 104 ⟨1310720000,⟨1107300000,1132480000⟩,⟨-701280000,-659920000⟩,⟨192582000,194826000⟩,⟨67359000,77469000⟩,⟨180696000,184713000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_057Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_058Parts : List Piece :=
  [⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_058 : Block grid 50 7 58 59 102 :=
  single grid 50 7 58 102 ⟨1310720000,⟨1080740000,1107420000⟩,⟨-741560000,-701160000⟩,⟨191553000,194118000⟩,⟨69621000,79680000⟩,⟨179730000,183873000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_058Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_059Parts : List Piece :=
  [⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_059 : Block grid 50 7 59 60 100 :=
  single grid 50 7 59 100 ⟨1310720000,⟨1052720000,1080860000⟩,⟨-780840000,-741440000⟩,⟨190410000,193293000⟩,⟨71871000,81882000⟩,⟨178740000,183003000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_059Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_060Parts : List Piece :=
  [⟨70320128,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_060 : Block grid 50 7 60 61 98 :=
  single grid 50 7 60 98 ⟨1310720000,⟨1023260000,1052840000⟩,⟨-819060000,-780720000⟩,⟨189150000,192354000⟩,⟨74112000,84069000⟩,⟨177720000,182109000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_060Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_061Parts : List Piece :=
  [⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_061 : Block grid 50 7 61 62 96 :=
  single grid 50 7 61 96 ⟨1310720000,⟨992420000,1023380000⟩,⟨-856180000,-818940000⟩,⟨187779000,191295000⟩,⟨76341000,86244000⟩,⟨176676000,181185000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_061Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_062Parts : List Piece :=
  [⟨70320128,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_062 : Block grid 50 7 62 63 94 :=
  single grid 50 7 62 94 ⟨1310720000,⟨960240000,992540000⟩,⟨-892120000,-856060000⟩,⟨186291000,190122000⟩,⟨78558000,88404000⟩,⟨175605000,180234000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_062Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_063Parts : List Piece :=
  [⟨70320128,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_063 : Block grid 50 7 63 64 92 :=
  single grid 50 7 63 92 ⟨1310720000,⟨926740000,960360000⟩,⟨-926860000,-892000000⟩,⟨184695000,188835000⟩,⟨80766000,90552000⟩,⟨174507000,179256000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_063Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_0 : Block grid 50 7 32 34 267 :=
  SexticBands.join (i:=32) (j:=33) (k:=34) (u:=133) (v:=134) r050_007_032 r050_007_033
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_1 : Block grid 50 7 34 36 266 :=
  SexticBands.join (i:=34) (j:=35) (k:=36) (u:=133) (v:=133) r050_007_034 r050_007_035
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_2 : Block grid 50 7 36 38 261 :=
  SexticBands.join (i:=36) (j:=37) (k:=38) (u:=133) (v:=128) r050_007_036 r050_007_037
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_3 : Block grid 50 7 38 40 257 :=
  SexticBands.join (i:=38) (j:=39) (k:=40) (u:=129) (v:=128) r050_007_038 r050_007_039
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_4 : Block grid 50 7 40 42 254 :=
  SexticBands.join (i:=40) (j:=41) (k:=42) (u:=127) (v:=127) r050_007_040 r050_007_041
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_5 : Block grid 50 7 42 44 253 :=
  SexticBands.join (i:=42) (j:=43) (k:=44) (u:=127) (v:=126) r050_007_042 r050_007_043
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_6 : Block grid 50 7 44 46 247 :=
  SexticBands.join (i:=44) (j:=45) (k:=46) (u:=125) (v:=122) r050_007_044 r050_007_045
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_7 : Block grid 50 7 46 48 238 :=
  SexticBands.join (i:=46) (j:=47) (k:=48) (u:=120) (v:=118) r050_007_046 r050_007_047
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_8 : Block grid 50 7 48 50 233 :=
  SexticBands.join (i:=48) (j:=49) (k:=50) (u:=117) (v:=116) r050_007_048 r050_007_049
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_9 : Block grid 50 7 50 52 226 :=
  SexticBands.join (i:=50) (j:=51) (k:=52) (u:=114) (v:=112) r050_007_050 r050_007_051
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_10 : Block grid 50 7 52 54 222 :=
  SexticBands.join (i:=52) (j:=53) (k:=54) (u:=112) (v:=110) r050_007_052 r050_007_053
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_11 : Block grid 50 7 54 56 214 :=
  SexticBands.join (i:=54) (j:=55) (k:=56) (u:=108) (v:=106) r050_007_054 r050_007_055
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_12 : Block grid 50 7 56 58 208 :=
  SexticBands.join (i:=56) (j:=57) (k:=58) (u:=104) (v:=104) r050_007_056 r050_007_057
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_13 : Block grid 50 7 58 60 202 :=
  SexticBands.join (i:=58) (j:=59) (k:=60) (u:=102) (v:=100) r050_007_058 r050_007_059
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_14 : Block grid 50 7 60 62 194 :=
  SexticBands.join (i:=60) (j:=61) (k:=62) (u:=98) (v:=96) r050_007_060 r050_007_061
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_0_15 : Block grid 50 7 62 64 186 :=
  SexticBands.join (i:=62) (j:=63) (k:=64) (u:=94) (v:=92) r050_007_062 r050_007_063
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_1_0 : Block grid 50 7 32 36 533 :=
  SexticBands.join (i:=32) (j:=34) (k:=36) (u:=267) (v:=266) partA050W007R032_0_0 partA050W007R032_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_1_1 : Block grid 50 7 36 40 518 :=
  SexticBands.join (i:=36) (j:=38) (k:=40) (u:=261) (v:=257) partA050W007R032_0_2 partA050W007R032_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_1_2 : Block grid 50 7 40 44 507 :=
  SexticBands.join (i:=40) (j:=42) (k:=44) (u:=254) (v:=253) partA050W007R032_0_4 partA050W007R032_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_1_3 : Block grid 50 7 44 48 485 :=
  SexticBands.join (i:=44) (j:=46) (k:=48) (u:=247) (v:=238) partA050W007R032_0_6 partA050W007R032_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_1_4 : Block grid 50 7 48 52 459 :=
  SexticBands.join (i:=48) (j:=50) (k:=52) (u:=233) (v:=226) partA050W007R032_0_8 partA050W007R032_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_1_5 : Block grid 50 7 52 56 436 :=
  SexticBands.join (i:=52) (j:=54) (k:=56) (u:=222) (v:=214) partA050W007R032_0_10 partA050W007R032_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_1_6 : Block grid 50 7 56 60 410 :=
  SexticBands.join (i:=56) (j:=58) (k:=60) (u:=208) (v:=202) partA050W007R032_0_12 partA050W007R032_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_1_7 : Block grid 50 7 60 64 380 :=
  SexticBands.join (i:=60) (j:=62) (k:=64) (u:=194) (v:=186) partA050W007R032_0_14 partA050W007R032_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_2_0 : Block grid 50 7 32 40 1051 :=
  SexticBands.join (i:=32) (j:=36) (k:=40) (u:=533) (v:=518) partA050W007R032_1_0 partA050W007R032_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_2_1 : Block grid 50 7 40 48 992 :=
  SexticBands.join (i:=40) (j:=44) (k:=48) (u:=507) (v:=485) partA050W007R032_1_2 partA050W007R032_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_2_2 : Block grid 50 7 48 56 895 :=
  SexticBands.join (i:=48) (j:=52) (k:=56) (u:=459) (v:=436) partA050W007R032_1_4 partA050W007R032_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_2_3 : Block grid 50 7 56 64 790 :=
  SexticBands.join (i:=56) (j:=60) (k:=64) (u:=410) (v:=380) partA050W007R032_1_6 partA050W007R032_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_3_0 : Block grid 50 7 32 48 2043 :=
  SexticBands.join (i:=32) (j:=40) (k:=48) (u:=1051) (v:=992) partA050W007R032_2_0 partA050W007R032_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_3_1 : Block grid 50 7 48 64 1685 :=
  SexticBands.join (i:=48) (j:=56) (k:=64) (u:=895) (v:=790) partA050W007R032_2_2 partA050W007R032_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R032_4_0 : Block grid 50 7 32 64 3728 :=
  SexticBands.join (i:=32) (j:=48) (k:=64) (u:=2043) (v:=1685) partA050W007R032_3_0 partA050W007R032_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA050W007R032 : Block grid 50 7 32 64 3728 := partA050W007R032_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_000Parts : List Piece :=
  [⟨17580032,[⟨⟨53,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,67⟩,false,17580032⟩,⟨⟨67,71⟩,false,17580032⟩],[⟨⟨16,94⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨63,64⟩,false,21975040⟩],[⟨⟨11,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,34⟩,false,0⟩,⟨⟨34,58⟩,false,0⟩,⟨⟨58,81⟩,false,0⟩,⟨⟨81,93⟩,false,0⟩,⟨⟨93,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨102,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩]⟩,
   ⟨26370048,[],[⟨⟨11,35⟩,false,0⟩,⟨⟨35,59⟩,false,0⟩,⟨⟨59,83⟩,false,0⟩,⟨⟨83,95⟩,false,0⟩,⟨⟨95,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨105,107⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨11,35⟩,false,0⟩,⟨⟨35,60⟩,false,0⟩,⟨⟨60,84⟩,false,0⟩,⟨⟨84,96⟩,false,0⟩,⟨⟨96,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨107,109⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨10,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,35⟩,false,0⟩,⟨⟨35,61⟩,false,0⟩,⟨⟨61,87⟩,false,0⟩,⟨⟨87,100⟩,false,0⟩,⟨⟨100,106⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_000 : Block grid 50 7 0 1 95 :=
  single grid 50 7 0 95 ⟨1310720000,⟨-60000,48300000⟩,⟨1309760000,1310720000⟩,⟨59367000,71889000⟩,⟨-67377000,-57063000⟩,⟨184695000,188151000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_000Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_001Parts : List Piece :=
  [⟨17580032,[⟨⟨0,6⟩,true,0⟩,⟨⟨53,55⟩,false,17580032⟩,⟨⟨55,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,67⟩,false,17580032⟩,⟨⟨67,71⟩,false,17580032⟩,⟨⟨71,73⟩,false,17580032⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨18,94⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,6⟩,true,0⟩,⟨⟨58,59⟩,false,21975040⟩,⟨⟨59,60⟩,false,21975040⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨14,59⟩,false,0⟩,⟨⟨59,82⟩,false,0⟩,⟨⟨82,93⟩,false,0⟩,⟨⟨93,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨102,103⟩,false,0⟩,⟨⟨103,104⟩,false,0⟩,⟨⟨104,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨13,60⟩,false,0⟩,⟨⟨60,83⟩,false,0⟩,⟨⟨83,95⟩,false,0⟩,⟨⟨95,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨105,107⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨13,61⟩,false,0⟩,⟨⟨61,85⟩,false,0⟩,⟨⟨85,97⟩,false,0⟩,⟨⟨97,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨13,63⟩,false,0⟩,⟨⟨63,88⟩,false,0⟩,⟨⟨88,100⟩,false,0⟩,⟨⟨100,106⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_001 : Block grid 50 7 1 2 107 :=
  single grid 50 7 1 107 ⟨1310720000,⟨48180000,96480000⟩,⟨1307100000,1309880000⟩,⟨63948000,76359000⟩,⟨-65106000,-54750000⟩,⟨185508000,188835000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_001Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_002Parts : List Piece :=
  [⟨17580032,[⟨⟨0,9⟩,true,0⟩,⟨⟨54,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,66⟩,false,17580032⟩,⟨⟨66,70⟩,false,17580032⟩,⟨⟨73,75⟩,false,17580032⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨20,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨16,60⟩,false,0⟩,⟨⟨60,82⟩,false,0⟩,⟨⟨82,93⟩,false,0⟩,⟨⟨93,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_002 : Block grid 50 7 2 3 109 :=
  single grid 50 7 2 109 ⟨1310720000,⟨96360000,144520000⟩,⟨1302660000,1307220000⟩,⟨68490000,80784000⟩,⟨-62823000,-52428000⟩,⟨186291000,189495000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_002Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_003Parts : List Piece :=
  [⟨17580032,[⟨⟨0,11⟩,true,0⟩,⟨⟨53,55⟩,false,17580032⟩,⟨⟨55,59⟩,false,17580032⟩,⟨⟨59,63⟩,false,17580032⟩,⟨⟨63,67⟩,false,17580032⟩,⟨⟨67,71⟩,false,17580032⟩,⟨⟨71,73⟩,false,17580032⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨22,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨17,60⟩,false,0⟩,⟨⟨60,82⟩,false,0⟩,⟨⟨82,93⟩,false,0⟩,⟨⟨93,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,109⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_003 : Block grid 50 7 3 4 114 :=
  single grid 50 7 3 114 ⟨1310720000,⟨144400000,192380000⟩,⟨1296460000,1302780000⟩,⟨72993000,85158000⟩,⟨-60534000,-50097000⟩,⟨187050000,190122000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_003Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_004Parts : List Piece :=
  [⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨48,50⟩,false,17580032⟩,⟨⟨50,52⟩,false,17580032⟩,⟨⟨52,55⟩,false,17580032⟩,⟨⟨55,57⟩,false,17580032⟩,⟨⟨57,59⟩,false,17580032⟩,⟨⟨59,62⟩,false,17580032⟩,⟨⟨62,66⟩,false,17580032⟩,⟨⟨66,68⟩,false,17580032⟩,⟨⟨68,70⟩,false,17580032⟩,⟨⟨70,72⟩,false,17580032⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨23,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_004 : Block grid 50 7 4 5 120 :=
  single grid 50 7 4 120 ⟨1310720000,⟨192260000,239960000⟩,⟨1288500000,1296580000⟩,⟨77451000,89481000⟩,⟨-58233000,-47760000⟩,⟨187779000,190722000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_004Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_005Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨49,50⟩,false,17580032⟩,⟨⟨50,52⟩,false,17580032⟩,⟨⟨52,53⟩,false,17580032⟩,⟨⟨53,55⟩,false,17580032⟩,⟨⟨55,57⟩,false,17580032⟩,⟨⟨57,59⟩,false,17580032⟩,⟨⟨59,62⟩,false,17580032⟩,⟨⟨62,64⟩,false,17580032⟩,⟨⟨64,66⟩,false,17580032⟩,⟨⟨66,69⟩,false,17580032⟩,⟨⟨69,71⟩,false,17580032⟩,⟨⟨71,72⟩,false,17580032⟩,⟨⟨72,73⟩,false,17580032⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨25,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩,⟨⟨102,103⟩,false,0⟩,⟨⟨103,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_005 : Block grid 50 7 5 6 122 :=
  single grid 50 7 5 122 ⟨1310720000,⟨239840000,287240000⟩,⟨1278800000,1288620000⟩,⟨81864000,93750000⟩,⟨-55923000,-45417000⟩,⟨188478000,191295000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_005Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_006Parts : List Piece :=
  [⟨17580032,[⟨⟨0,17⟩,true,0⟩,⟨⟨50,51⟩,false,17580032⟩,⟨⟨51,52⟩,false,17580032⟩,⟨⟨52,54⟩,false,17580032⟩,⟨⟨54,55⟩,false,17580032⟩,⟨⟨55,57⟩,false,17580032⟩,⟨⟨57,60⟩,false,17580032⟩,⟨⟨60,63⟩,false,17580032⟩,⟨⟨63,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩,⟨⟨70,71⟩,false,17580032⟩,⟨⟨71,72⟩,false,17580032⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨26,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_006 : Block grid 50 7 6 7 123 :=
  single grid 50 7 6 123 ⟨1310720000,⟨287120000,334100000⟩,⟨1267360000,1278920000⟩,⟨86226000,97962000⟩,⟨-53607000,-43068000⟩,⟨189150000,191838000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_006Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_007Parts : List Piece :=
  [⟨17580032,[⟨⟨0,19⟩,true,0⟩,⟨⟨53,54⟩,false,17580032⟩,⟨⟨54,55⟩,false,17580032⟩,⟨⟨55,57⟩,false,17580032⟩,⟨⟨57,58⟩,false,17580032⟩,⟨⟨58,60⟩,false,17580032⟩,⟨⟨60,62⟩,false,17580032⟩,⟨⟨62,63⟩,false,17580032⟩,⟨⟨63,65⟩,false,17580032⟩,⟨⟨65,66⟩,false,17580032⟩,⟨⟨66,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩,⟨⟨70,71⟩,false,17580032⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,40⟩,false,0⟩,⟨⟨40,57⟩,false,0⟩,⟨⟨57,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_007 : Block grid 50 7 7 8 125 :=
  single grid 50 7 7 125 ⟨1310720000,⟨333980000,380540000⟩,⟨1254220000,1267480000⟩,⟨90534000,102117000⟩,⟨-51282000,-40710000⟩,⟨189795000,192354000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_007Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_008Parts : List Piece :=
  [⟨17580032,[⟨⟨0,21⟩,true,0⟩,⟨⟨55,56⟩,false,17580032⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨58,59⟩,false,17580032⟩,⟨⟨59,61⟩,false,17580032⟩,⟨⟨61,63⟩,false,17580032⟩,⟨⟨63,65⟩,false,17580032⟩,⟨⟨65,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,39⟩,false,0⟩,⟨⟨39,57⟩,false,0⟩,⟨⟨57,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩,⟨⟨101,102⟩,false,0⟩,⟨⟨102,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_008 : Block grid 50 7 8 9 127 :=
  single grid 50 7 8 127 ⟨1310720000,⟨380420000,426440000⟩,⟨1239360000,1254340000⟩,⟨94791000,106209000⟩,⟨-48948000,-38346000⟩,⟨190410000,192837000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_008Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_009Parts : List Piece :=
  [⟨17580032,[⟨⟨0,23⟩,true,0⟩,⟨⟨55,56⟩,false,17580032⟩,⟨⟨56,57⟩,false,17580032⟩,⟨⟨57,58⟩,false,17580032⟩,⟨⟨58,59⟩,false,17580032⟩,⟨⟨59,60⟩,false,17580032⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,63⟩,false,17580032⟩,⟨⟨63,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩,⟨⟨65,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨98,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_009 : Block grid 50 7 9 10 128 :=
  single grid 50 7 9 128 ⟨1310720000,⟨426320000,471780000⟩,⟨1222820000,1239480000⟩,⟨98988000,110238000⟩,⟨-46608000,-35976000⟩,⟨190995000,193293000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_009Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_010Parts : List Piece :=
  [⟨8790016,[⟨⟨0,24⟩,true,0⟩,⟨⟨55,61⟩,false,8790016⟩,⟨⟨61,72⟩,false,8790016⟩,⟨⟨72,83⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨33,45⟩,false,0⟩,⟨⟨45,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,24⟩,true,0⟩,⟨⟨57,58⟩,false,17580032⟩,⟨⟨58,59⟩,false,17580032⟩,⟨⟨59,60⟩,false,17580032⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,63⟩,false,17580032⟩,⟨⟨63,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩,⟨⟨65,66⟩,false,17580032⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_010 : Block grid 50 7 10 11 130 :=
  single grid 50 7 10 130 ⟨1310720000,⟨471660000,516460000⟩,⟨1204640000,1222940000⟩,⟨103128000,114201000⟩,⟨-44262000,-33603000⟩,⟨191553000,193722000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_010Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_011Parts : List Piece :=
  [⟨8790016,[⟨⟨0,26⟩,true,0⟩,⟨⟨61,71⟩,false,8790016⟩,⟨⟨71,82⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨33,45⟩,false,0⟩,⟨⟨45,91⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,26⟩,true,0⟩,⟨⟨58,62⟩,false,13185024⟩,⟨⟨65,69⟩,false,13185024⟩,⟨⟨69,73⟩,false,13185024⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,33⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_011 : Block grid 50 7 11 12 127 :=
  single grid 50 7 11 127 ⟨1310720000,⟨516340000,560460000⟩,⟨1184800000,1204760000⟩,⟨107205000,118095000⟩,⟨-41907000,-31221000⟩,⟨192081000,194118000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_011Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_012Parts : List Piece :=
  [⟨8790016,[⟨⟨0,28⟩,true,0⟩,⟨⟨57,62⟩,false,8790016⟩,⟨⟨62,72⟩,false,8790016⟩,⟨⟨72,82⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,27⟩,true,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,28⟩,true,0⟩,⟨⟨58,62⟩,false,13185024⟩,⟨⟨65,69⟩,false,13185024⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,35⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_012 : Block grid 50 7 12 13 128 :=
  single grid 50 7 12 128 ⟨1310720000,⟨560340000,603680000⟩,⟨1163380000,1184920000⟩,⟨111216000,121917000⟩,⟨-39546000,-28839000⟩,⟨192582000,194487000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_012Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_013Parts : List Piece :=
  [⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨53,59⟩,false,8790016⟩,⟨⟨59,70⟩,false,8790016⟩,⟨⟨70,81⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨39,45⟩,false,0⟩,⟨⟨45,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,29⟩,true,0⟩,⟨⟨65,68⟩,false,13185024⟩,⟨⟨68,71⟩,false,13185024⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,32⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,37⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_013 : Block grid 50 7 13 14 128 :=
  single grid 50 7 13 128 ⟨1310720000,⟨603560000,646100000⟩,⟨1140380000,1163500000⟩,⟨115161000,125664000⟩,⟨-37179000,-26448000⟩,⟨193050000,194826000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_013Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_014Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨59,70⟩,false,8790016⟩,⟨⟨70,81⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨27,33⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,31⟩,true,0⟩,⟨⟨65,68⟩,false,13185024⟩,⟨⟨68,71⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_014 : Block grid 50 7 14 15 130 :=
  single grid 50 7 14 130 ⟨1310720000,⟨645980000,687640000⟩,⟨1115820000,1140500000⟩,⟨119037000,129339000⟩,⟨-34809000,-24057000⟩,⟨193494000,195138000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_014Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_015Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨52,58⟩,false,8790016⟩,⟨⟨63,69⟩,false,8790016⟩,⟨⟨69,80⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨27,33⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,32⟩,true,0⟩,⟨⟨60,63⟩,false,13185024⟩,⟨⟨65,68⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,40⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_015 : Block grid 50 7 15 16 130 :=
  single grid 50 7 15 130 ⟨1310720000,⟨687520000,728240000⟩,⟨1089760000,1115940000⟩,⟨122841000,132933000⟩,⟨-32430000,-21660000⟩,⟨193905000,195417000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_015Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_016Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨68,79⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,34⟩,true,0⟩,⟨⟨65,67⟩,false,13185024⟩,⟨⟨67,69⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,36⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,42⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_016 : Block grid 50 7 16 17 131 :=
  single grid 50 7 16 131 ⟨1310720000,⟨728120000,767860000⟩,⟨1062220000,1089880000⟩,⟨126573000,136449000⟩,⟨-30048000,-19260000⟩,⟨194289000,195669000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_016Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_017Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨67,72⟩,false,8790016⟩,⟨⟨72,78⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,35⟩,true,0⟩,⟨⟨64,66⟩,false,13185024⟩,⟨⟨66,68⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_017 : Block grid 50 7 17 18 130 :=
  single grid 50 7 17 130 ⟨1310720000,⟨767740000,806440000⟩,⟨1033240000,1062340000⟩,⟨130227000,139881000⟩,⟨-27663000,-16857000⟩,⟨194643000,195891000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_017Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_018Parts : List Piece :=
  [⟨8790016,[⟨⟨0,37⟩,true,0⟩,⟨⟨68,73⟩,false,8790016⟩,⟨⟨73,78⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,87⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,37⟩,true,0⟩,⟨⟨65,66⟩,false,13185024⟩,⟨⟨66,67⟩,false,13185024⟩,⟨⟨67,68⟩,false,13185024⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩,⟨⟨94,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,39⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,45⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_018 : Block grid 50 7 18 19 133 :=
  single grid 50 7 18 133 ⟨1310720000,⟨806320000,843940000⟩,⟨1002860000,1033360000⟩,⟨133800000,143229000⟩,⟨-25272000,-14454000⟩,⟨194967000,196083000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_018Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_019Parts : List Piece :=
  [⟨8790016,[⟨⟨0,38⟩,true,0⟩,⟨⟨67,72⟩,false,8790016⟩,⟨⟨72,77⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,43⟩,true,0⟩,⟨⟨43,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,40⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_019 : Block grid 50 7 19 20 130 :=
  single grid 50 7 19 130 ⟨1310720000,⟨843820000,880280000⟩,⟨971100000,1002980000⟩,⟨137295000,146493000⟩,⟨-22878000,-12045000⟩,⟨195264000,196245000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_019Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_020Parts : List Piece :=
  [⟨8790016,[⟨⟨0,38⟩,true,0⟩,⟨⟨66,71⟩,false,8790016⟩,⟨⟨71,76⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,43⟩,true,0⟩,⟨⟨43,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩,⟨⟨89,90⟩,false,0⟩,⟨⟨90,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,41⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,48⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_020 : Block grid 50 7 20 21 131 :=
  single grid 50 7 20 131 ⟨1310720000,⟨880160000,915420000⟩,⟨938060000,971220000⟩,⟨140709000,149667000⟩,⟨-20478000,-9636000⟩,⟨195528000,196380000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_020Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_021Parts : List Piece :=
  [⟨8790016,[⟨⟨0,37⟩,true,0⟩,⟨⟨65,70⟩,false,8790016⟩,⟨⟨70,75⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,42⟩,true,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,50⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_021 : Block grid 50 7 21 22 131 :=
  single grid 50 7 21 131 ⟨1310720000,⟨915300000,949340000⟩,⟨903720000,938180000⟩,⟨144036000,152751000⟩,⟨-18078000,-7227000⟩,⟨195765000,196482000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_021Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_022Parts : List Piece :=
  [⟨8790016,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,41⟩,true,0⟩,⟨⟨64,69⟩,false,8790016⟩,⟨⟨71,74⟩,false,8790016⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨88,89⟩,false,0⟩,⟨⟨89,90⟩,false,0⟩,⟨⟨90,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,44⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_022 : Block grid 50 7 22 23 133 :=
  single grid 50 7 22 133 ⟨1310720000,⟨949220000,981960000⟩,⟨868180000,903840000⟩,⟨147276000,155742000⟩,⟨-15675000,-4815000⟩,⟨195972000,196557000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_022Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_023Parts : List Piece :=
  [⟨8790016,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,40⟩,true,0⟩,⟨⟨60,63⟩,false,8790016⟩,⟨⟨65,68⟩,false,8790016⟩,⟨⟨70,73⟩,false,8790016⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,52⟩,true,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_023 : Block grid 50 7 23 24 133 :=
  single grid 50 7 23 133 ⟨1310720000,⟨981840000,1013260000⟩,⟨831440000,868300000⟩,⟨150429000,158640000⟩,⟨-13269000,-2403000⟩,⟨196149000,196602000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_023Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_024Parts : List Piece :=
  [⟨8790016,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,40⟩,true,0⟩,⟨⟨45,49⟩,true,0⟩,⟨⟨51,54⟩,true,0⟩,⟨⟨65,67⟩,false,8790016⟩,⟨⟨67,69⟩,false,8790016⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,51⟩,true,0⟩,⟨⟨51,62⟩,false,0⟩,⟨⟨62,83⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_024 : Block grid 50 7 24 25 133 :=
  single grid 50 7 24 133 ⟨1310720000,⟨1013140000,1043160000⟩,⟨793580000,831560000⟩,⟨153489000,161442000⟩,⟨-10860000,9000⟩,⟨196299000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_024Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_025Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,43⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩,⟨⟨63,65⟩,false,8790016⟩,⟨⟨65,67⟩,false,8790016⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,51⟩,true,0⟩,⟨⟨51,61⟩,false,0⟩,⟨⟨61,82⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_025 : Block grid 50 7 25 26 133 :=
  single grid 50 7 25 133 ⟨1310720000,⟨1043040000,1071680000⟩,⟨754660000,793700000⟩,⟨156456000,164148000⟩,⟨-8451000,2421000⟩,⟨196416000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_025Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_026Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨41,45⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,true,0⟩,⟨⟨60,81⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩,⟨⟨85,86⟩,false,0⟩,⟨⟨86,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,88⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_026 : Block grid 50 7 26 27 134 :=
  single grid 50 7 26 134 ⟨1310720000,⟨1071560000,1098720000⟩,⟨714700000,754780000⟩,⟨159333000,166755000⟩,⟨-6039000,4833000⟩,⟨196506000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_026Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_027Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,40⟩,true,0⟩,⟨⟨40,44⟩,true,0⟩,⟨⟨48,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,true,0⟩,⟨⟨60,81⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,false,0⟩,⟨⟨65,76⟩,false,0⟩,⟨⟨76,81⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,58⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,87⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_027 : Block grid 50 7 27 28 134 :=
  single grid 50 7 27 134 ⟨1310720000,⟨1098600000,1124300000⟩,⟨673780000,714820000⟩,⟨162111000,169260000⟩,⟨-3627000,7245000⟩,⟨196464000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_027Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_028Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,true,0⟩,⟨⟨60,80⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,false,0⟩,⟨⟨75,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,59⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_028 : Block grid 50 7 28 29 134 :=
  single grid 50 7 28 134 ⟨1310720000,⟨1124180000,1148340000⟩,⟨631940000,673900000⟩,⟨164790000,171666000⟩,⟨-1215000,9654000⟩,⟨196362000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_028Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_029Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,49⟩,true,0⟩,⟨⟨49,59⟩,true,0⟩,⟨⟨59,79⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩,⟨⟨79,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,61⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_029 : Block grid 50 7 29 30 134 :=
  single grid 50 7 29 134 ⟨1310720000,⟨1148220000,1170820000⟩,⟨589240000,632060000⟩,⟨167373000,173967000⟩,⟨1197000,12063000⟩,⟨196227000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_029Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_030Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,78⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩,⟨⟨78,84⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,62⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_030 : Block grid 50 7 30 31 134 :=
  single grid 50 7 30 134 ⟨1310720000,⟨1170700000,1191720000⟩,⟨545760000,589360000⟩,⟨169854000,176163000⟩,⟨3609000,14472000⟩,⟨196065000,196581000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_030Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r050_007_031Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,77⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩,⟨⟨77,83⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,83⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,63⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r050_007_031 : Block grid 50 7 31 32 134 :=
  single grid 50 7 31 134 ⟨1310720000,⟨1191600000,1211000000⟩,⟨501520000,545880000⟩,⟨172233000,178251000⟩,⟨6021000,16875000⟩,⟨195873000,196524000⟩,⟨0,0⟩⟩
    (by rfl) r050_007_031Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_0 : Block grid 50 7 0 2 202 :=
  SexticBands.join (i:=0) (j:=1) (k:=2) (u:=95) (v:=107) r050_007_000 r050_007_001
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_1 : Block grid 50 7 2 4 223 :=
  SexticBands.join (i:=2) (j:=3) (k:=4) (u:=109) (v:=114) r050_007_002 r050_007_003
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_2 : Block grid 50 7 4 6 242 :=
  SexticBands.join (i:=4) (j:=5) (k:=6) (u:=120) (v:=122) r050_007_004 r050_007_005
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_3 : Block grid 50 7 6 8 248 :=
  SexticBands.join (i:=6) (j:=7) (k:=8) (u:=123) (v:=125) r050_007_006 r050_007_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_4 : Block grid 50 7 8 10 255 :=
  SexticBands.join (i:=8) (j:=9) (k:=10) (u:=127) (v:=128) r050_007_008 r050_007_009
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_5 : Block grid 50 7 10 12 257 :=
  SexticBands.join (i:=10) (j:=11) (k:=12) (u:=130) (v:=127) r050_007_010 r050_007_011
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_6 : Block grid 50 7 12 14 256 :=
  SexticBands.join (i:=12) (j:=13) (k:=14) (u:=128) (v:=128) r050_007_012 r050_007_013
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_7 : Block grid 50 7 14 16 260 :=
  SexticBands.join (i:=14) (j:=15) (k:=16) (u:=130) (v:=130) r050_007_014 r050_007_015
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_8 : Block grid 50 7 16 18 261 :=
  SexticBands.join (i:=16) (j:=17) (k:=18) (u:=131) (v:=130) r050_007_016 r050_007_017
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_9 : Block grid 50 7 18 20 263 :=
  SexticBands.join (i:=18) (j:=19) (k:=20) (u:=133) (v:=130) r050_007_018 r050_007_019
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_10 : Block grid 50 7 20 22 262 :=
  SexticBands.join (i:=20) (j:=21) (k:=22) (u:=131) (v:=131) r050_007_020 r050_007_021
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_11 : Block grid 50 7 22 24 266 :=
  SexticBands.join (i:=22) (j:=23) (k:=24) (u:=133) (v:=133) r050_007_022 r050_007_023
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_12 : Block grid 50 7 24 26 266 :=
  SexticBands.join (i:=24) (j:=25) (k:=26) (u:=133) (v:=133) r050_007_024 r050_007_025
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_13 : Block grid 50 7 26 28 268 :=
  SexticBands.join (i:=26) (j:=27) (k:=28) (u:=134) (v:=134) r050_007_026 r050_007_027
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_14 : Block grid 50 7 28 30 268 :=
  SexticBands.join (i:=28) (j:=29) (k:=30) (u:=134) (v:=134) r050_007_028 r050_007_029
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_0_15 : Block grid 50 7 30 32 268 :=
  SexticBands.join (i:=30) (j:=31) (k:=32) (u:=134) (v:=134) r050_007_030 r050_007_031
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_1_0 : Block grid 50 7 0 4 425 :=
  SexticBands.join (i:=0) (j:=2) (k:=4) (u:=202) (v:=223) partA050W007R000_0_0 partA050W007R000_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_1_1 : Block grid 50 7 4 8 490 :=
  SexticBands.join (i:=4) (j:=6) (k:=8) (u:=242) (v:=248) partA050W007R000_0_2 partA050W007R000_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_1_2 : Block grid 50 7 8 12 512 :=
  SexticBands.join (i:=8) (j:=10) (k:=12) (u:=255) (v:=257) partA050W007R000_0_4 partA050W007R000_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_1_3 : Block grid 50 7 12 16 516 :=
  SexticBands.join (i:=12) (j:=14) (k:=16) (u:=256) (v:=260) partA050W007R000_0_6 partA050W007R000_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_1_4 : Block grid 50 7 16 20 524 :=
  SexticBands.join (i:=16) (j:=18) (k:=20) (u:=261) (v:=263) partA050W007R000_0_8 partA050W007R000_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_1_5 : Block grid 50 7 20 24 528 :=
  SexticBands.join (i:=20) (j:=22) (k:=24) (u:=262) (v:=266) partA050W007R000_0_10 partA050W007R000_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_1_6 : Block grid 50 7 24 28 534 :=
  SexticBands.join (i:=24) (j:=26) (k:=28) (u:=266) (v:=268) partA050W007R000_0_12 partA050W007R000_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_1_7 : Block grid 50 7 28 32 536 :=
  SexticBands.join (i:=28) (j:=30) (k:=32) (u:=268) (v:=268) partA050W007R000_0_14 partA050W007R000_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_2_0 : Block grid 50 7 0 8 915 :=
  SexticBands.join (i:=0) (j:=4) (k:=8) (u:=425) (v:=490) partA050W007R000_1_0 partA050W007R000_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_2_1 : Block grid 50 7 8 16 1028 :=
  SexticBands.join (i:=8) (j:=12) (k:=16) (u:=512) (v:=516) partA050W007R000_1_2 partA050W007R000_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_2_2 : Block grid 50 7 16 24 1052 :=
  SexticBands.join (i:=16) (j:=20) (k:=24) (u:=524) (v:=528) partA050W007R000_1_4 partA050W007R000_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_2_3 : Block grid 50 7 24 32 1070 :=
  SexticBands.join (i:=24) (j:=28) (k:=32) (u:=534) (v:=536) partA050W007R000_1_6 partA050W007R000_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_3_0 : Block grid 50 7 0 16 1943 :=
  SexticBands.join (i:=0) (j:=8) (k:=16) (u:=915) (v:=1028) partA050W007R000_2_0 partA050W007R000_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_3_1 : Block grid 50 7 16 32 2122 :=
  SexticBands.join (i:=16) (j:=24) (k:=32) (u:=1052) (v:=1070) partA050W007R000_2_2 partA050W007R000_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA050W007R000_4_0 : Block grid 50 7 0 32 4065 :=
  SexticBands.join (i:=0) (j:=16) (k:=32) (u:=1943) (v:=2122) partA050W007R000_3_0 partA050W007R000_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA050W007R000 : Block grid 50 7 0 32 4065 := partA050W007R000_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_0_0 : Block grid 50 7 0 64 7793 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4065) (v:=3728) blockA050W007R000 blockA050W007R032
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_0_1 : Block grid 50 7 64 128 6037 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=2576) (v:=3461) blockA050W007R064 blockA050W007R096
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_0_2 : Block grid 50 7 128 192 3876 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3380) (v:=496) blockA050W007R128 blockA050W007R160
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_0_3 : Block grid 50 7 192 256 470 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=470) blockA050W007R192 blockA050W007R224
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_0_4 : Block grid 50 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA050W007R256 blockA050W007R288
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_0_5 : Block grid 50 7 320 384 2404 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=383) (v:=2021) blockA050W007R320 blockA050W007R352
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_0_6 : Block grid 50 7 384 448 1917 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=429) (v:=1488) blockA050W007R384 blockA050W007R416
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_0_7 : Block grid 50 7 448 512 7960 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4065) (v:=3895) blockA050W007R448 blockA050W007R480
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_1_0 : Block grid 50 7 0 128 13830 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7793) (v:=6037) Leaf050W007Join_0_0 Leaf050W007Join_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_1_1 : Block grid 50 7 128 256 4346 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3876) (v:=470) Leaf050W007Join_0_2 Leaf050W007Join_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_1_2 : Block grid 50 7 256 384 2404 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2404) Leaf050W007Join_0_4 Leaf050W007Join_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_1_3 : Block grid 50 7 384 512 9877 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=1917) (v:=7960) Leaf050W007Join_0_6 Leaf050W007Join_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_2_0 : Block grid 50 7 0 256 18176 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=13830) (v:=4346) Leaf050W007Join_1_0 Leaf050W007Join_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_2_1 : Block grid 50 7 256 512 12281 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2404) (v:=9877) Leaf050W007Join_1_2 Leaf050W007Join_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf050W007Join_3_0 : Block grid 50 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=18176) (v:=12281) Leaf050W007Join_2_0 Leaf050W007Join_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem leaf050_007 : Covered grid 30457 50 7 :=
  .leaf 50 7 30457 (by decide) (by decide) Leaf050W007Join_3_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
