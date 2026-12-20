import Conjectures.Erdos.P114.M2854
import Conjectures.Erdos.P114.M3064
import Conjectures.Erdos.P114.M3066
import Conjectures.Erdos.P114.M3069
import Conjectures.Erdos.P114.M3073
import Conjectures.Erdos.P114.M3076
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_032Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,72⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨71,76⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨78,80⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,58⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,67⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_032 : Block grid 64 7 32 33 128 :=
  single grid 64 7 32 128 ⟨1310720000,⟨1210880000,1228640000⟩,⟨456600000,501640000⟩,⟨181632000,186309000⟩,⟨-8451000,2421000⟩,⟨196416000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_032Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_033Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,71⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,75⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,59⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,68⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_033 : Block grid 64 7 33 34 127 :=
  single grid 64 7 33 127 ⟨1310720000,⟨1228520000,1244620000⟩,⟨411080000,456720000⟩,⟨183423000,187797000⟩,⟨-6039000,4833000⟩,⟨196506000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_033Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_034Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,69⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,74⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨75,78⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,60⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,69⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_034 : Block grid 64 7 34 35 128 :=
  single grid 64 7 34 128 ⟨1310720000,⟨1244500000,1258900000⟩,⟨365000000,411200000⟩,⟨185106000,189168000⟩,⟨-3627000,7245000⟩,⟨196464000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_034Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_035Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,68⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨68,73⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨74,77⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,61⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,70⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_035 : Block grid 64 7 35 36 127 :=
  single grid 64 7 35 127 ⟨1310720000,⟨1258780000,1271480000⟩,⟨318400000,365120000⟩,⟨186675000,190428000⟩,⟨-1215000,9654000⟩,⟨196362000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_035Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_036Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨66,67⟩,true,0⟩,⟨⟨67,68⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,72⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,62⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,72⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_036 : Block grid 64 7 36 37 126 :=
  single grid 64 7 36 126 ⟨1310720000,⟨1271360000,1282360000⟩,⟨271400000,318520000⟩,⟨188133000,191571000⟩,⟨1197000,12063000⟩,⟨196227000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_036Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_037Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩,⟨⟨64,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨68,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨72,75⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,63⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,73⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_037 : Block grid 64 7 37 38 126 :=
  single grid 64 7 37 126 ⟨1310720000,⟨1282240000,1291480000⟩,⟨224020000,271520000⟩,⟨189477000,192600000⟩,⟨3609000,14472000⟩,⟨196065000,196581000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_037Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_038Parts : List Piece :=
  [⟨4395008,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩,⟨⟨63,66⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨69,70⟩,true,0⟩,⟨⟨70,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,64⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,74⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_038 : Block grid 64 7 38 39 125 :=
  single grid 64 7 38 125 ⟨1310720000,⟨1291360000,1298840000⟩,⟨176320000,224140000⟩,⟨190704000,193512000⟩,⟨6021000,16875000⟩,⟨195873000,196524000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_038Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_039Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,65⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_039 : Block grid 64 7 39 40 121 :=
  single grid 64 7 39 121 ⟨1310720000,⟨1298720000,1304460000⟩,⟨128400000,176440000⟩,⟨191820000,194307000⟩,⟨8433000,19278000⟩,⟨195651000,196434000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_039Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_040Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,63⟩,true,0⟩,⟨⟨63,64⟩,true,0⟩,⟨⟨64,65⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_040 : Block grid 64 7 40 41 121 :=
  single grid 64 7 40 121 ⟨1310720000,⟨1304340000,1308300000⟩,⟨80300000,128520000⟩,⟨192819000,194985000⟩,⟨10842000,21678000⟩,⟨195399000,196317000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_040Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_041Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_041 : Block grid 64 7 41 42 120 :=
  single grid 64 7 41 120 ⟨1310720000,⟨1308180000,1310380000⟩,⟨32100000,80420000⟩,⟨193704000,195546000⟩,⟨13251000,24075000⟩,⟨195120000,196167000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_041Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_042Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_042 : Block grid 64 7 42 43 119 :=
  single grid 64 7 42 119 ⟨1310720000,⟨1310260000,1310720000⟩,⟨-16140000,32220000⟩,⟨194469000,195990000⟩,⟨15657000,26466000⟩,⟨194808000,195990000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_042Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_043Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_043 : Block grid 64 7 43 44 117 :=
  single grid 64 7 43 117 ⟨1310720000,⟨1309080000,1310680000⟩,⟨-64360000,-16020000⟩,⟨195120000,196317000⟩,⟨18060000,28857000⟩,⟨194469000,195783000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_043Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_044Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_044 : Block grid 64 7 44 45 117 :=
  single grid 64 7 44 117 ⟨1310720000,⟨1305820000,1309200000⟩,⟨-112500000,-64240000⟩,⟨195651000,196524000⟩,⟨20460000,31239000⟩,⟨194100000,195546000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_044Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_045Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_045 : Block grid 64 7 45 46 116 :=
  single grid 64 7 45 116 ⟨1310720000,⟨1300800000,1305940000⟩,⟨-160500000,-112380000⟩,⟨196065000,196608000⟩,⟨22860000,33621000⟩,⟨193704000,195282000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_045Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_046Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_046 : Block grid 64 7 46 47 113 :=
  single grid 64 7 46 113 ⟨1310720000,⟨1294000000,1300920000⟩,⟨-208260000,-160380000⟩,⟨196362000,196608000⟩,⟨25254000,35994000⟩,⟨193275000,194985000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_046Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_047Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_047 : Block grid 64 7 47 48 113 :=
  single grid 64 7 47 113 ⟨1310720000,⟨1285460000,1294120000⟩,⟨-255760000,-208140000⟩,⟨196416000,196608000⟩,⟨27645000,38364000⟩,⟨192819000,194661000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_047Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_048Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_048 : Block grid 64 7 48 49 112 :=
  single grid 64 7 48 112 ⟨1310720000,⟨1275180000,1285580000⟩,⟨-302900000,-255640000⟩,⟨196149000,196608000⟩,⟨30030000,40728000⟩,⟨192336000,194307000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_048Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_049Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_049 : Block grid 64 7 49 50 111 :=
  single grid 64 7 49 111 ⟨1310720000,⟨1263180000,1275300000⟩,⟨-349640000,-302780000⟩,⟨195765000,196557000⟩,⟨32412000,43086000⟩,⟨191820000,193923000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_049Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_050Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_050 : Block grid 64 7 50 51 110 :=
  single grid 64 7 50 110 ⟨1310720000,⟨1249440000,1263300000⟩,⟨-395900000,-349520000⟩,⟨195264000,196380000⟩,⟨34791000,45435000⟩,⟨191277000,193512000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_050Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_051Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_051 : Block grid 64 7 51 52 110 :=
  single grid 64 7 51 110 ⟨1310720000,⟨1234040000,1249560000⟩,⟨-441620000,-395780000⟩,⟨194643000,196083000⟩,⟨37161000,47778000⟩,⟨190704000,193068000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_051Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_052Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_052 : Block grid 64 7 52 53 108 :=
  single grid 64 7 52 108 ⟨1310720000,⟨1216940000,1234160000⟩,⟨-486740000,-441500000⟩,⟨193905000,195669000⟩,⟨39528000,50115000⟩,⟨190104000,192600000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_052Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_053Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_053 : Block grid 64 7 53 54 107 :=
  single grid 64 7 53 107 ⟨1310720000,⟨1198200000,1217060000⟩,⟨-531200000,-486620000⟩,⟨193050000,195138000⟩,⟨41889000,52446000⟩,⟨189477000,192099000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_053Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_054Parts : List Piece :=
  [⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_054 : Block grid 64 7 54 55 106 :=
  single grid 64 7 54 106 ⟨1310720000,⟨1177840000,1198320000⟩,⟨-574960000,-531080000⟩,⟨192081000,194487000⟩,⟨44244000,54768000⟩,⟨188817000,191571000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_054Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_055Parts : List Piece :=
  [⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_055 : Block grid 64 7 55 56 104 :=
  single grid 64 7 55 104 ⟨1310720000,⟨1155880000,1177960000⟩,⟨-617920000,-574840000⟩,⟨190995000,193722000⟩,⟨46590000,57081000⟩,⟨188133000,191013000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_055Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_056Parts : List Piece :=
  [⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_056 : Block grid 64 7 56 57 103 :=
  single grid 64 7 56 103 ⟨1310720000,⟨1132360000,1156000000⟩,⟨-660040000,-617800000⟩,⟨189795000,192837000⟩,⟨48930000,59385000⟩,⟨187416000,190428000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_056Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_057Parts : List Piece :=
  [⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_057 : Block grid 64 7 57 58 102 :=
  single grid 64 7 57 102 ⟨1310720000,⟨1107300000,1132480000⟩,⟨-701280000,-659920000⟩,⟨188478000,191838000⟩,⟨51264000,61680000⟩,⟨186675000,189813000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_057Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_058Parts : List Piece :=
  [⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_058 : Block grid 64 7 58 59 102 :=
  single grid 64 7 58 102 ⟨1310720000,⟨1080740000,1107420000⟩,⟨-741560000,-701160000⟩,⟨187050000,190722000⟩,⟨53589000,63966000⟩,⟨185904000,189168000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_058Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_059Parts : List Piece :=
  [⟨70320128,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_059 : Block grid 64 7 59 60 104 :=
  single grid 64 7 59 104 ⟨1310720000,⟨1052720000,1080860000⟩,⟨-780840000,-741440000⟩,⟨185508000,189495000⟩,⟨55905000,66243000⟩,⟨185106000,188496000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_059Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_060Parts : List Piece :=
  [⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_060 : Block grid 64 7 60 61 104 :=
  single grid 64 7 60 104 ⟨1310720000,⟨1023260000,1052840000⟩,⟨-819060000,-780720000⟩,⟨183855000,188151000⟩,⟨58215000,68508000⟩,⟨184278000,187797000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_060Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_061Parts : List Piece :=
  [⟨70320128,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_061 : Block grid 64 7 61 62 104 :=
  single grid 64 7 61 104 ⟨1310720000,⟨992420000,1023380000⟩,⟨-856180000,-818940000⟩,⟨182091000,186693000⟩,⟨60516000,70767000⟩,⟨183423000,187068000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_061Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_062Parts : List Piece :=
  [⟨70320128,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_062 : Block grid 64 7 62 63 104 :=
  single grid 64 7 62 104 ⟨1310720000,⟨960240000,992540000⟩,⟨-892120000,-856060000⟩,⟨180216000,185124000⟩,⟨62805000,73011000⟩,⟨182541000,186309000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_062Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_063Parts : List Piece :=
  [⟨70320128,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨46,47⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_063 : Block grid 64 7 63 64 103 :=
  single grid 64 7 63 103 ⟨1310720000,⟨926740000,960360000⟩,⟨-926860000,-892000000⟩,⟨178233000,183441000⟩,⟨65088000,75246000⟩,⟨181632000,185526000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_063Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_0 : Block grid 64 7 32 34 255 :=
  SexticBands.join (i:=32) (j:=33) (k:=34) (u:=128) (v:=127) r064_007_032 r064_007_033
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_1 : Block grid 64 7 34 36 255 :=
  SexticBands.join (i:=34) (j:=35) (k:=36) (u:=128) (v:=127) r064_007_034 r064_007_035
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_2 : Block grid 64 7 36 38 252 :=
  SexticBands.join (i:=36) (j:=37) (k:=38) (u:=126) (v:=126) r064_007_036 r064_007_037
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_3 : Block grid 64 7 38 40 246 :=
  SexticBands.join (i:=38) (j:=39) (k:=40) (u:=125) (v:=121) r064_007_038 r064_007_039
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_4 : Block grid 64 7 40 42 241 :=
  SexticBands.join (i:=40) (j:=41) (k:=42) (u:=121) (v:=120) r064_007_040 r064_007_041
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_5 : Block grid 64 7 42 44 236 :=
  SexticBands.join (i:=42) (j:=43) (k:=44) (u:=119) (v:=117) r064_007_042 r064_007_043
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_6 : Block grid 64 7 44 46 233 :=
  SexticBands.join (i:=44) (j:=45) (k:=46) (u:=117) (v:=116) r064_007_044 r064_007_045
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_7 : Block grid 64 7 46 48 226 :=
  SexticBands.join (i:=46) (j:=47) (k:=48) (u:=113) (v:=113) r064_007_046 r064_007_047
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_8 : Block grid 64 7 48 50 223 :=
  SexticBands.join (i:=48) (j:=49) (k:=50) (u:=112) (v:=111) r064_007_048 r064_007_049
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_9 : Block grid 64 7 50 52 220 :=
  SexticBands.join (i:=50) (j:=51) (k:=52) (u:=110) (v:=110) r064_007_050 r064_007_051
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_10 : Block grid 64 7 52 54 215 :=
  SexticBands.join (i:=52) (j:=53) (k:=54) (u:=108) (v:=107) r064_007_052 r064_007_053
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_11 : Block grid 64 7 54 56 210 :=
  SexticBands.join (i:=54) (j:=55) (k:=56) (u:=106) (v:=104) r064_007_054 r064_007_055
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_12 : Block grid 64 7 56 58 205 :=
  SexticBands.join (i:=56) (j:=57) (k:=58) (u:=103) (v:=102) r064_007_056 r064_007_057
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_13 : Block grid 64 7 58 60 206 :=
  SexticBands.join (i:=58) (j:=59) (k:=60) (u:=102) (v:=104) r064_007_058 r064_007_059
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_14 : Block grid 64 7 60 62 208 :=
  SexticBands.join (i:=60) (j:=61) (k:=62) (u:=104) (v:=104) r064_007_060 r064_007_061
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_0_15 : Block grid 64 7 62 64 207 :=
  SexticBands.join (i:=62) (j:=63) (k:=64) (u:=104) (v:=103) r064_007_062 r064_007_063
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_1_0 : Block grid 64 7 32 36 510 :=
  SexticBands.join (i:=32) (j:=34) (k:=36) (u:=255) (v:=255) partA064W007R032_0_0 partA064W007R032_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_1_1 : Block grid 64 7 36 40 498 :=
  SexticBands.join (i:=36) (j:=38) (k:=40) (u:=252) (v:=246) partA064W007R032_0_2 partA064W007R032_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_1_2 : Block grid 64 7 40 44 477 :=
  SexticBands.join (i:=40) (j:=42) (k:=44) (u:=241) (v:=236) partA064W007R032_0_4 partA064W007R032_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_1_3 : Block grid 64 7 44 48 459 :=
  SexticBands.join (i:=44) (j:=46) (k:=48) (u:=233) (v:=226) partA064W007R032_0_6 partA064W007R032_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_1_4 : Block grid 64 7 48 52 443 :=
  SexticBands.join (i:=48) (j:=50) (k:=52) (u:=223) (v:=220) partA064W007R032_0_8 partA064W007R032_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_1_5 : Block grid 64 7 52 56 425 :=
  SexticBands.join (i:=52) (j:=54) (k:=56) (u:=215) (v:=210) partA064W007R032_0_10 partA064W007R032_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_1_6 : Block grid 64 7 56 60 411 :=
  SexticBands.join (i:=56) (j:=58) (k:=60) (u:=205) (v:=206) partA064W007R032_0_12 partA064W007R032_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_1_7 : Block grid 64 7 60 64 415 :=
  SexticBands.join (i:=60) (j:=62) (k:=64) (u:=208) (v:=207) partA064W007R032_0_14 partA064W007R032_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_2_0 : Block grid 64 7 32 40 1008 :=
  SexticBands.join (i:=32) (j:=36) (k:=40) (u:=510) (v:=498) partA064W007R032_1_0 partA064W007R032_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_2_1 : Block grid 64 7 40 48 936 :=
  SexticBands.join (i:=40) (j:=44) (k:=48) (u:=477) (v:=459) partA064W007R032_1_2 partA064W007R032_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_2_2 : Block grid 64 7 48 56 868 :=
  SexticBands.join (i:=48) (j:=52) (k:=56) (u:=443) (v:=425) partA064W007R032_1_4 partA064W007R032_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_2_3 : Block grid 64 7 56 64 826 :=
  SexticBands.join (i:=56) (j:=60) (k:=64) (u:=411) (v:=415) partA064W007R032_1_6 partA064W007R032_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_3_0 : Block grid 64 7 32 48 1944 :=
  SexticBands.join (i:=32) (j:=40) (k:=48) (u:=1008) (v:=936) partA064W007R032_2_0 partA064W007R032_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_3_1 : Block grid 64 7 48 64 1694 :=
  SexticBands.join (i:=48) (j:=56) (k:=64) (u:=868) (v:=826) partA064W007R032_2_2 partA064W007R032_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R032_4_0 : Block grid 64 7 32 64 3638 :=
  SexticBands.join (i:=32) (j:=48) (k:=64) (u:=1944) (v:=1694) partA064W007R032_3_0 partA064W007R032_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA064W007R032 : Block grid 64 7 32 64 3638 := partA064W007R032_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_000Parts : List Piece :=
  [⟨17580032,[⟨⟨52,54⟩,false,17580032⟩,⟨⟨54,56⟩,false,17580032⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨58,61⟩,false,17580032⟩,⟨⟨61,64⟩,false,17580032⟩,⟨⟨64,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩],[⟨⟨19,92⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨13,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,35⟩,false,0⟩,⟨⟨35,58⟩,false,0⟩,⟨⟨58,80⟩,false,0⟩,⟨⟨80,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨12,24⟩,false,0⟩,⟨⟨24,37⟩,false,0⟩,⟨⟨37,62⟩,false,0⟩,⟨⟨62,87⟩,false,0⟩,⟨⟨87,99⟩,false,0⟩,⟨⟨99,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_000 : Block grid 64 7 0 1 89 :=
  single grid 64 7 0 89 ⟨1310720000,⟨-60000,48300000⟩,⟨1309760000,1310720000⟩,⟨75228000,87324000⟩,⟨-82977000,-72993000⟩,⟨178233000,182559000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_000Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_001Parts : List Piece :=
  [⟨17580032,[⟨⟨0,6⟩,true,0⟩,⟨⟨53,55⟩,false,17580032⟩,⟨⟨55,56⟩,false,17580032⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨58,61⟩,false,17580032⟩,⟨⟨61,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩,⟨⟨65,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨21,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨16,59⟩,false,0⟩,⟨⟨59,81⟩,false,0⟩,⟨⟨81,92⟩,false,0⟩,⟨⟨92,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨20,26⟩,false,0⟩,⟨⟨26,38⟩,false,0⟩,⟨⟨38,62⟩,false,0⟩,⟨⟨62,86⟩,false,0⟩,⟨⟨86,98⟩,false,0⟩,⟨⟨98,104⟩,false,0⟩,⟨⟨104,107⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_001 : Block grid 64 7 1 2 101 :=
  single grid 64 7 1 101 ⟨1310720000,⟨48180000,96480000⟩,⟨1307100000,1309880000⟩,⟨79662000,91623000⟩,⟨-80784000,-70749000⟩,⟨179238000,183441000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_001Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_002Parts : List Piece :=
  [⟨17580032,[⟨⟨0,10⟩,true,0⟩,⟨⟨49,50⟩,false,17580032⟩,⟨⟨50,51⟩,false,17580032⟩,⟨⟨51,52⟩,false,17580032⟩,⟨⟨52,53⟩,false,17580032⟩,⟨⟨53,54⟩,false,17580032⟩,⟨⟨54,56⟩,false,17580032⟩,⟨⟨56,57⟩,false,17580032⟩,⟨⟨57,59⟩,false,17580032⟩,⟨⟨59,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,64⟩,false,17580032⟩,⟨⟨64,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨23,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨18,60⟩,false,0⟩,⟨⟨60,81⟩,false,0⟩,⟨⟨81,92⟩,false,0⟩,⟨⟨92,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩,⟨⟨101,102⟩,false,0⟩,⟨⟨102,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨16,27⟩,false,0⟩,⟨⟨27,39⟩,false,0⟩,⟨⟨39,63⟩,false,0⟩,⟨⟨63,87⟩,false,0⟩,⟨⟨87,99⟩,false,0⟩,⟨⟨99,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_002 : Block grid 64 7 2 3 108 :=
  single grid 64 7 2 108 ⟨1310720000,⟨96360000,144520000⟩,⟨1302660000,1307220000⟩,⟨84051000,95865000⟩,⟨-78576000,-68490000⟩,⟨180216000,184296000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_002Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_003Parts : List Piece :=
  [⟨8790016,[⟨⟨0,12⟩,true,0⟩,⟨⟨58,70⟩,false,8790016⟩,⟨⟨70,83⟩,false,8790016⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨25,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,12⟩,true,0⟩,⟨⟨57,59⟩,false,17580032⟩,⟨⟨59,61⟩,false,17580032⟩,⟨⟨61,63⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨22,59⟩,false,0⟩,⟨⟨59,78⟩,false,0⟩,⟨⟨78,87⟩,false,0⟩,⟨⟨87,92⟩,false,0⟩,⟨⟨92,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨20,61⟩,false,0⟩,⟨⟨61,81⟩,false,0⟩,⟨⟨81,91⟩,false,0⟩,⟨⟨91,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_003 : Block grid 64 7 3 4 109 :=
  single grid 64 7 3 109 ⟨1310720000,⟨144400000,192380000⟩,⟨1296460000,1302780000⟩,⟨88386000,100047000⟩,⟨-76359000,-66225000⟩,⟨181167000,185124000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_003Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_004Parts : List Piece :=
  [⟨8790016,[⟨⟨0,15⟩,true,0⟩,⟨⟨58,70⟩,false,8790016⟩,⟨⟨70,82⟩,false,8790016⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨26,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨53,54⟩,false,17580032⟩,⟨⟨54,55⟩,false,17580032⟩,⟨⟨55,56⟩,false,17580032⟩,⟨⟨56,57⟩,false,17580032⟩,⟨⟨57,58⟩,false,17580032⟩,⟨⟨58,59⟩,false,17580032⟩,⟨⟨59,60⟩,false,17580032⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,63⟩,false,17580032⟩,⟨⟨63,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨23,60⟩,false,0⟩,⟨⟨60,78⟩,false,0⟩,⟨⟨78,87⟩,false,0⟩,⟨⟨87,92⟩,false,0⟩,⟨⟨92,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩,⟨⟨104,107⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_004 : Block grid 64 7 4 5 119 :=
  single grid 64 7 4 119 ⟨1310720000,⟨192260000,239960000⟩,⟨1288500000,1296580000⟩,⟨92670000,104172000⟩,⟨-74130000,-63948000⟩,⟨182091000,185922000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_004Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_005Parts : List Piece :=
  [⟨8790016,[⟨⟨0,17⟩,true,0⟩,⟨⟨53,59⟩,false,8790016⟩,⟨⟨59,70⟩,false,8790016⟩,⟨⟨70,82⟩,false,8790016⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨28,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,17⟩,true,0⟩,⟨⟨51,55⟩,false,13185024⟩,⟨⟨55,59⟩,false,13185024⟩,⟨⟨59,63⟩,false,13185024⟩,⟨⟨63,67⟩,false,13185024⟩,⟨⟨67,71⟩,false,13185024⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨25,61⟩,false,0⟩,⟨⟨61,79⟩,false,0⟩,⟨⟨79,88⟩,false,0⟩,⟨⟨88,92⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨58,59⟩,false,17580032⟩,⟨⟨59,60⟩,false,17580032⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩,⟨⟨101,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_005 : Block grid 64 7 5 6 122 :=
  single grid 64 7 5 122 ⟨1310720000,⟨239840000,287240000⟩,⟨1278800000,1288620000⟩,⟨96897000,108231000⟩,⟨-71889000,-61662000⟩,⟨182985000,186693000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_005Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_006Parts : List Piece :=
  [⟨8790016,[⟨⟨0,19⟩,true,0⟩,⟨⟨59,70⟩,false,8790016⟩,⟨⟨70,81⟩,false,8790016⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨30,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨52,56⟩,false,13185024⟩,⟨⟨56,60⟩,false,13185024⟩,⟨⟨63,67⟩,false,13185024⟩,⟨⟨67,71⟩,false,13185024⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨19,21⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,12⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_006 : Block grid 64 7 6 7 119 :=
  single grid 64 7 6 119 ⟨1310720000,⟨287120000,334100000⟩,⟨1267360000,1278920000⟩,⟨101067000,112227000⟩,⟨-69639000,-59367000⟩,⟨183855000,187434000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_006Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_007Parts : List Piece :=
  [⟨8790016,[⟨⟨0,21⟩,true,0⟩,⟨⟨60,70⟩,false,8790016⟩,⟨⟨70,81⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨31,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨53,56⟩,false,13185024⟩,⟨⟨56,60⟩,false,13185024⟩,⟨⟨60,63⟩,false,13185024⟩,⟨⟨63,67⟩,false,13185024⟩,⟨⟨67,70⟩,false,13185024⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,27⟩,true,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,98⟩,false,0⟩,⟨⟨98,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_007 : Block grid 64 7 7 8 122 :=
  single grid 64 7 7 122 ⟨1310720000,⟨333980000,380540000⟩,⟨1254220000,1267480000⟩,⟨105174000,116157000⟩,⟨-67377000,-57063000⟩,⟨184695000,188151000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_007Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_008Parts : List Piece :=
  [⟨8790016,[⟨⟨0,22⟩,true,0⟩,⟨⟨50,55⟩,false,8790016⟩,⟨⟨55,60⟩,false,8790016⟩,⟨⟨60,70⟩,false,8790016⟩,⟨⟨70,80⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨36,44⟩,false,0⟩,⟨⟨44,59⟩,false,0⟩,⟨⟨59,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨57,60⟩,false,13185024⟩,⟨⟨60,63⟩,false,13185024⟩,⟨⟨63,66⟩,false,13185024⟩,⟨⟨66,69⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,26⟩,true,0⟩,⟨⟨26,29⟩,true,0⟩,⟨⟨29,35⟩,false,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,27⟩,true,0⟩,⟨⟨27,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_008 : Block grid 64 7 8 9 123 :=
  single grid 64 7 8 123 ⟨1310720000,⟨380420000,426440000⟩,⟨1239360000,1254340000⟩,⟨109218000,120015000⟩,⟨-65106000,-54750000⟩,⟨185508000,188835000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_008Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_009Parts : List Piece :=
  [⟨8790016,[⟨⟨0,24⟩,true,0⟩,⟨⟨56,61⟩,false,8790016⟩,⟨⟨61,70⟩,false,8790016⟩,⟨⟨70,80⟩,false,8790016⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨34,42⟩,false,0⟩,⟨⟨42,58⟩,false,0⟩,⟨⟨58,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨58,61⟩,false,13185024⟩,⟨⟨63,66⟩,false,13185024⟩,⟨⟨66,69⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,29⟩,true,0⟩,⟨⟨29,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,31⟩,true,0⟩,⟨⟨31,37⟩,false,0⟩,⟨⟨37,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_009 : Block grid 64 7 9 10 125 :=
  single grid 64 7 9 125 ⟨1310720000,⟨426320000,471780000⟩,⟨1222820000,1239480000⟩,⟨113199000,123798000⟩,⟨-62823000,-52428000⟩,⟨186291000,189495000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_009Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_010Parts : List Piece :=
  [⟨8790016,[⟨⟨0,26⟩,true,0⟩,⟨⟨56,61⟩,false,8790016⟩,⟨⟨61,70⟩,false,8790016⟩,⟨⟨70,79⟩,false,8790016⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨38,42⟩,false,0⟩,⟨⟨42,57⟩,false,0⟩,⟨⟨57,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨59,61⟩,false,13185024⟩,⟨⟨61,63⟩,false,13185024⟩,⟨⟨63,66⟩,false,13185024⟩,⟨⟨66,68⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,29⟩,true,0⟩,⟨⟨29,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,31⟩,true,0⟩,⟨⟨31,37⟩,true,0⟩,⟨⟨37,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_010 : Block grid 64 7 10 11 124 :=
  single grid 64 7 10 124 ⟨1310720000,⟨471660000,516460000⟩,⟨1204640000,1222940000⟩,⟨117108000,127512000⟩,⟨-60534000,-50097000⟩,⟨187050000,190122000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_010Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_011Parts : List Piece :=
  [⟨8790016,[⟨⟨0,28⟩,true,0⟩,⟨⟨53,57⟩,false,8790016⟩,⟨⟨57,61⟩,false,8790016⟩,⟨⟨61,69⟩,false,8790016⟩,⟨⟨69,78⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,27⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,28⟩,true,0⟩,⟨⟨62,64⟩,false,13185024⟩,⟨⟨64,66⟩,false,13185024⟩,⟨⟨66,68⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,29⟩,true,0⟩,⟨⟨29,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨95,99⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_011 : Block grid 64 7 11 12 127 :=
  single grid 64 7 11 127 ⟨1310720000,⟨516340000,560460000⟩,⟨1184800000,1204760000⟩,⟨120948000,131145000⟩,⟨-58233000,-47760000⟩,⟨187779000,190722000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_011Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_012Parts : List Piece :=
  [⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨54,58⟩,false,8790016⟩,⟨⟨58,62⟩,false,8790016⟩,⟨⟨62,69⟩,false,8790016⟩,⟨⟨69,77⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨37,43⟩,false,0⟩,⟨⟨43,87⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,29⟩,true,0⟩,⟨⟨64,65⟩,false,13185024⟩,⟨⟨65,66⟩,false,13185024⟩,⟨⟨66,67⟩,false,13185024⟩,⟨⟨67,68⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩,⟨⟨91,92⟩,false,0⟩,⟨⟨92,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_012 : Block grid 64 7 12 13 127 :=
  single grid 64 7 12 127 ⟨1310720000,⟨560340000,603680000⟩,⟨1163380000,1184920000⟩,⟨124716000,134700000⟩,⟨-55923000,-45417000⟩,⟨188478000,191295000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_012Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_013Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨58,62⟩,false,8790016⟩,⟨⟨62,69⟩,false,8790016⟩,⟨⟨69,77⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,87⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,31⟩,true,0⟩,⟨⟨62,63⟩,false,13185024⟩,⟨⟨63,64⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨94,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_013 : Block grid 64 7 13 14 126 :=
  single grid 64 7 13 126 ⟨1310720000,⟨603560000,646100000⟩,⟨1140380000,1163500000⟩,⟨128409000,138174000⟩,⟨-53607000,-43068000⟩,⟨189150000,191838000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_013Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_014Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨59,63⟩,false,8790016⟩,⟨⟨63,69⟩,false,8790016⟩,⟨⟨72,76⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨37,40⟩,true,0⟩,⟨⟨40,43⟩,true,0⟩,⟨⟨43,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨90,91⟩,false,0⟩,⟨⟨91,92⟩,false,0⟩,⟨⟨92,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_014 : Block grid 64 7 14 15 125 :=
  single grid 64 7 14 125 ⟨1310720000,⟨645980000,687640000⟩,⟨1115820000,1140500000⟩,⟨132024000,141567000⟩,⟨-51282000,-40710000⟩,⟨189795000,192354000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_014Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_015Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨63,69⟩,false,8790016⟩,⟨⟨72,75⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,42⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_015 : Block grid 64 7 15 16 126 :=
  single grid 64 7 15 126 ⟨1310720000,⟨687520000,728240000⟩,⟨1089760000,1115940000⟩,⟨135558000,144873000⟩,⟨-48948000,-38346000⟩,⟨190410000,192837000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_015Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_016Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨63,68⟩,false,8790016⟩,⟨⟨71,74⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_016 : Block grid 64 7 16 17 125 :=
  single grid 64 7 16 125 ⟨1310720000,⟨728120000,767860000⟩,⟨1062220000,1089880000⟩,⟨139011000,148089000⟩,⟨-46608000,-35976000⟩,⟨190995000,193293000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_016Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_017Parts : List Piece :=
  [⟨8790016,[⟨⟨0,37⟩,true,0⟩,⟨⟨61,64⟩,false,8790016⟩,⟨⟨64,68⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,47⟩,true,0⟩,⟨⟨47,52⟩,false,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨88,89⟩,false,0⟩,⟨⟨89,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_017 : Block grid 64 7 17 18 128 :=
  single grid 64 7 17 128 ⟨1310720000,⟨767740000,806440000⟩,⟨1033240000,1062340000⟩,⟨142383000,151218000⟩,⟨-44262000,-33603000⟩,⟨191553000,193722000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_017Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_018Parts : List Piece :=
  [⟨8790016,[⟨⟨0,38⟩,true,0⟩,⟨⟨64,67⟩,false,8790016⟩,⟨⟨67,69⟩,false,8790016⟩,⟨⟨69,71⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,41⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_018 : Block grid 64 7 18 19 128 :=
  single grid 64 7 18 128 ⟨1310720000,⟨806320000,843940000⟩,⟨1002860000,1033360000⟩,⟨145665000,154257000⟩,⟨-41907000,-31221000⟩,⟨192081000,194118000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_018Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_019Parts : List Piece :=
  [⟨8790016,[⟨⟨0,39⟩,true,0⟩,⟨⟨62,64⟩,false,8790016⟩,⟨⟨65,67⟩,false,8790016⟩,⟨⟨68,69⟩,false,8790016⟩,⟨⟨69,70⟩,false,8790016⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩,⟨⟨41,46⟩,true,0⟩,⟨⟨46,51⟩,true,0⟩,⟨⟨51,62⟩,false,0⟩,⟨⟨62,83⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩,⟨⟨88,89⟩,false,0⟩,⟨⟨89,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_019 : Block grid 64 7 19 20 128 :=
  single grid 64 7 19 128 ⟨1310720000,⟨843820000,880280000⟩,⟨971100000,1002980000⟩,⟨148863000,157203000⟩,⟨-39546000,-28839000⟩,⟨192582000,194487000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_019Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_020Parts : List Piece :=
  [⟨8790016,[⟨⟨0,41⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨62,63⟩,false,8790016⟩,⟨⟨63,64⟩,false,8790016⟩,⟨⟨64,65⟩,false,8790016⟩,⟨⟨65,66⟩,false,8790016⟩,⟨⟨66,67⟩,false,8790016⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,46⟩,true,0⟩,⟨⟨46,51⟩,true,0⟩,⟨⟨51,61⟩,false,0⟩,⟨⟨61,82⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,50⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_020 : Block grid 64 7 20 21 130 :=
  single grid 64 7 20 130 ⟨1310720000,⟨880160000,915420000⟩,⟨938060000,971220000⟩,⟨151971000,160053000⟩,⟨-37179000,-26448000⟩,⟨193050000,194826000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_020Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_021Parts : List Piece :=
  [⟨8790016,[⟨⟨0,42⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,45⟩,true,0⟩,⟨⟨45,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,81⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,45⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_021 : Block grid 64 7 21 22 130 :=
  single grid 64 7 21 130 ⟨1310720000,⟨915300000,949340000⟩,⟨903720000,938180000⟩,⟨154986000,162807000⟩,⟨-34809000,-24057000⟩,⟨193494000,195138000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_021Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_022Parts : List Piece :=
  [⟨8790016,[⟨⟨0,43⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,45⟩,true,0⟩,⟨⟨45,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,81⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩,⟨⟨86,87⟩,false,0⟩,⟨⟨87,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,53⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_022 : Block grid 64 7 22 23 130 :=
  single grid 64 7 22 130 ⟨1310720000,⟨949220000,981960000⟩,⟨868180000,903840000⟩,⟨157908000,165465000⟩,⟨-32430000,-21660000⟩,⟨193905000,195417000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_022Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_023Parts : List Piece :=
  [⟨8790016,[⟨⟨0,44⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,80⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,false,0⟩,⟨⟨65,76⟩,false,0⟩,⟨⟨76,81⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩,⟨⟨84,85⟩,false,0⟩,⟨⟨85,87⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨48,55⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_023 : Block grid 64 7 23 24 131 :=
  single grid 64 7 23 131 ⟨1310720000,⟨981840000,1013260000⟩,⟨831440000,868300000⟩,⟨160734000,168021000⟩,⟨-30048000,-19260000⟩,⟨194289000,195669000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_023Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_024Parts : List Piece :=
  [⟨8790016,[⟨⟨0,45⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,49⟩,true,0⟩,⟨⟨49,59⟩,false,0⟩,⟨⟨59,79⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,false,0⟩,⟨⟨64,75⟩,false,0⟩,⟨⟨75,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,56⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_024 : Block grid 64 7 24 25 130 :=
  single grid 64 7 24 130 ⟨1310720000,⟨1013140000,1043160000⟩,⟨793580000,831560000⟩,⟨163464000,170475000⟩,⟨-27663000,-16857000⟩,⟨194643000,195891000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_024Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_025Parts : List Piece :=
  [⟨8790016,[⟨⟨0,46⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,48⟩,true,0⟩,⟨⟨48,53⟩,true,0⟩,⟨⟨53,58⟩,true,0⟩,⟨⟨58,78⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,false,0⟩,⟨⟨63,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩,⟨⟨79,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,50⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_025 : Block grid 64 7 25 26 131 :=
  single grid 64 7 25 131 ⟨1310720000,⟨1043040000,1071680000⟩,⟨754660000,793700000⟩,⟨166095000,172827000⟩,⟨-25272000,-14454000⟩,⟨194967000,196083000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_025Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_026Parts : List Piece :=
  [⟨4395008,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,43⟩,true,0⟩,⟨⟨43,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,57⟩,true,0⟩,⟨⟨57,77⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,47⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,true,0⟩,⟨⟨60,70⟩,false,0⟩,⟨⟨70,75⟩,false,0⟩,⟨⟨75,81⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,false,0⟩,⟨⟨63,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩,⟨⟨79,82⟩,false,0⟩,⟨⟨82,83⟩,false,0⟩,⟨⟨83,84⟩,false,0⟩,⟨⟨84,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,51⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,59⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_026 : Block grid 64 7 26 27 132 :=
  single grid 64 7 26 132 ⟨1310720000,⟨1071560000,1098720000⟩,⟨714700000,754780000⟩,⟨168627000,175077000⟩,⟨-22878000,-12045000⟩,⟨195264000,196245000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_026Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_027Parts : List Piece :=
  [⟨4395008,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨46,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,47⟩,true,0⟩,⟨⟨47,57⟩,true,0⟩,⟨⟨57,76⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,true,0⟩,⟨⟨60,70⟩,false,0⟩,⟨⟨70,75⟩,false,0⟩,⟨⟨75,80⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,false,0⟩,⟨⟨63,73⟩,false,0⟩,⟨⟨73,78⟩,false,0⟩,⟨⟨78,81⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,60⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_027 : Block grid 64 7 27 28 127 :=
  single grid 64 7 27 127 ⟨1310720000,⟨1098600000,1124300000⟩,⟨673780000,714820000⟩,⟨171057000,177219000⟩,⟨-20478000,-9636000⟩,⟨195528000,196380000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_027Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_028Parts : List Piece :=
  [⟨4395008,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨45,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,47⟩,true,0⟩,⟨⟨47,57⟩,true,0⟩,⟨⟨57,76⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,true,0⟩,⟨⟨60,70⟩,false,0⟩,⟨⟨70,75⟩,false,0⟩,⟨⟨75,77⟩,false,0⟩,⟨⟨77,78⟩,false,0⟩,⟨⟨78,80⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,false,0⟩,⟨⟨62,72⟩,false,0⟩,⟨⟨72,77⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_028 : Block grid 64 7 28 29 129 :=
  single grid 64 7 28 129 ⟨1310720000,⟨1124180000,1148340000⟩,⟨631940000,673900000⟩,⟨173382000,179256000⟩,⟨-18078000,-7227000⟩,⟨195765000,196482000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_028Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_029Parts : List Piece :=
  [⟨4395008,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,46⟩,true,0⟩,⟨⟨46,56⟩,true,0⟩,⟨⟨56,75⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,49⟩,true,0⟩,⟨⟨49,59⟩,true,0⟩,⟨⟨59,69⟩,false,0⟩,⟨⟨69,74⟩,false,0⟩,⟨⟨74,76⟩,false,0⟩,⟨⟨76,79⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,false,0⟩,⟨⟨71,76⟩,false,0⟩,⟨⟨79,82⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,55⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,63⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_029 : Block grid 64 7 29 30 129 :=
  single grid 64 7 29 129 ⟨1310720000,⟨1148220000,1170820000⟩,⟨589240000,632060000⟩,⟨175605000,181185000⟩,⟨-15675000,-4815000⟩,⟨195972000,196557000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_029Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_030Parts : List Piece :=
  [⟨4395008,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,46⟩,true,0⟩,⟨⟨46,55⟩,true,0⟩,⟨⟨55,74⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,false,0⟩,⟨⟨68,73⟩,false,0⟩,⟨⟨73,75⟩,false,0⟩,⟨⟨75,78⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨78,81⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,56⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,64⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_030 : Block grid 64 7 30 31 128 :=
  single grid 64 7 30 128 ⟨1310720000,⟨1170700000,1191720000⟩,⟨545760000,589360000⟩,⟨177720000,183003000⟩,⟨-13269000,-2403000⟩,⟨196149000,196602000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_030Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r064_007_031Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,73⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,false,0⟩,⟨⟨72,77⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,78⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,66⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r064_007_031 : Block grid 64 7 31 32 129 :=
  single grid 64 7 31 129 ⟨1310720000,⟨1191600000,1211000000⟩,⟨501520000,545880000⟩,⟨179730000,184713000⟩,⟨-10860000,9000⟩,⟨196299000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r064_007_031Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_0 : Block grid 64 7 0 2 190 :=
  SexticBands.join (i:=0) (j:=1) (k:=2) (u:=89) (v:=101) r064_007_000 r064_007_001
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_1 : Block grid 64 7 2 4 217 :=
  SexticBands.join (i:=2) (j:=3) (k:=4) (u:=108) (v:=109) r064_007_002 r064_007_003
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_2 : Block grid 64 7 4 6 241 :=
  SexticBands.join (i:=4) (j:=5) (k:=6) (u:=119) (v:=122) r064_007_004 r064_007_005
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_3 : Block grid 64 7 6 8 241 :=
  SexticBands.join (i:=6) (j:=7) (k:=8) (u:=119) (v:=122) r064_007_006 r064_007_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_4 : Block grid 64 7 8 10 248 :=
  SexticBands.join (i:=8) (j:=9) (k:=10) (u:=123) (v:=125) r064_007_008 r064_007_009
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_5 : Block grid 64 7 10 12 251 :=
  SexticBands.join (i:=10) (j:=11) (k:=12) (u:=124) (v:=127) r064_007_010 r064_007_011
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_6 : Block grid 64 7 12 14 253 :=
  SexticBands.join (i:=12) (j:=13) (k:=14) (u:=127) (v:=126) r064_007_012 r064_007_013
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_7 : Block grid 64 7 14 16 251 :=
  SexticBands.join (i:=14) (j:=15) (k:=16) (u:=125) (v:=126) r064_007_014 r064_007_015
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_8 : Block grid 64 7 16 18 253 :=
  SexticBands.join (i:=16) (j:=17) (k:=18) (u:=125) (v:=128) r064_007_016 r064_007_017
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_9 : Block grid 64 7 18 20 256 :=
  SexticBands.join (i:=18) (j:=19) (k:=20) (u:=128) (v:=128) r064_007_018 r064_007_019
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_10 : Block grid 64 7 20 22 260 :=
  SexticBands.join (i:=20) (j:=21) (k:=22) (u:=130) (v:=130) r064_007_020 r064_007_021
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_11 : Block grid 64 7 22 24 261 :=
  SexticBands.join (i:=22) (j:=23) (k:=24) (u:=130) (v:=131) r064_007_022 r064_007_023
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_12 : Block grid 64 7 24 26 261 :=
  SexticBands.join (i:=24) (j:=25) (k:=26) (u:=130) (v:=131) r064_007_024 r064_007_025
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_13 : Block grid 64 7 26 28 259 :=
  SexticBands.join (i:=26) (j:=27) (k:=28) (u:=132) (v:=127) r064_007_026 r064_007_027
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_14 : Block grid 64 7 28 30 258 :=
  SexticBands.join (i:=28) (j:=29) (k:=30) (u:=129) (v:=129) r064_007_028 r064_007_029
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_0_15 : Block grid 64 7 30 32 257 :=
  SexticBands.join (i:=30) (j:=31) (k:=32) (u:=128) (v:=129) r064_007_030 r064_007_031
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_1_0 : Block grid 64 7 0 4 407 :=
  SexticBands.join (i:=0) (j:=2) (k:=4) (u:=190) (v:=217) partA064W007R000_0_0 partA064W007R000_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_1_1 : Block grid 64 7 4 8 482 :=
  SexticBands.join (i:=4) (j:=6) (k:=8) (u:=241) (v:=241) partA064W007R000_0_2 partA064W007R000_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_1_2 : Block grid 64 7 8 12 499 :=
  SexticBands.join (i:=8) (j:=10) (k:=12) (u:=248) (v:=251) partA064W007R000_0_4 partA064W007R000_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_1_3 : Block grid 64 7 12 16 504 :=
  SexticBands.join (i:=12) (j:=14) (k:=16) (u:=253) (v:=251) partA064W007R000_0_6 partA064W007R000_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_1_4 : Block grid 64 7 16 20 509 :=
  SexticBands.join (i:=16) (j:=18) (k:=20) (u:=253) (v:=256) partA064W007R000_0_8 partA064W007R000_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_1_5 : Block grid 64 7 20 24 521 :=
  SexticBands.join (i:=20) (j:=22) (k:=24) (u:=260) (v:=261) partA064W007R000_0_10 partA064W007R000_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_1_6 : Block grid 64 7 24 28 520 :=
  SexticBands.join (i:=24) (j:=26) (k:=28) (u:=261) (v:=259) partA064W007R000_0_12 partA064W007R000_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_1_7 : Block grid 64 7 28 32 515 :=
  SexticBands.join (i:=28) (j:=30) (k:=32) (u:=258) (v:=257) partA064W007R000_0_14 partA064W007R000_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_2_0 : Block grid 64 7 0 8 889 :=
  SexticBands.join (i:=0) (j:=4) (k:=8) (u:=407) (v:=482) partA064W007R000_1_0 partA064W007R000_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_2_1 : Block grid 64 7 8 16 1003 :=
  SexticBands.join (i:=8) (j:=12) (k:=16) (u:=499) (v:=504) partA064W007R000_1_2 partA064W007R000_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_2_2 : Block grid 64 7 16 24 1030 :=
  SexticBands.join (i:=16) (j:=20) (k:=24) (u:=509) (v:=521) partA064W007R000_1_4 partA064W007R000_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_2_3 : Block grid 64 7 24 32 1035 :=
  SexticBands.join (i:=24) (j:=28) (k:=32) (u:=520) (v:=515) partA064W007R000_1_6 partA064W007R000_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_3_0 : Block grid 64 7 0 16 1892 :=
  SexticBands.join (i:=0) (j:=8) (k:=16) (u:=889) (v:=1003) partA064W007R000_2_0 partA064W007R000_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_3_1 : Block grid 64 7 16 32 2065 :=
  SexticBands.join (i:=16) (j:=24) (k:=32) (u:=1030) (v:=1035) partA064W007R000_2_2 partA064W007R000_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA064W007R000_4_0 : Block grid 64 7 0 32 3957 :=
  SexticBands.join (i:=0) (j:=16) (k:=32) (u:=1892) (v:=2065) partA064W007R000_3_0 partA064W007R000_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA064W007R000 : Block grid 64 7 0 32 3957 := partA064W007R000_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_0_0 : Block grid 64 7 0 64 7595 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=3957) (v:=3638) blockA064W007R000 blockA064W007R032
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_0_1 : Block grid 64 7 64 128 6667 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=3028) (v:=3639) blockA064W007R064 blockA064W007R096
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_0_2 : Block grid 64 7 128 192 3969 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3466) (v:=503) blockA064W007R128 blockA064W007R160
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_0_3 : Block grid 64 7 192 256 820 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=820) blockA064W007R192 blockA064W007R224
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_0_4 : Block grid 64 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA064W007R256 blockA064W007R288
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_0_5 : Block grid 64 7 320 384 2038 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=360) (v:=1678) blockA064W007R320 blockA064W007R352
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_0_6 : Block grid 64 7 384 448 1608 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=119) (v:=1489) blockA064W007R384 blockA064W007R416
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_0_7 : Block grid 64 7 448 512 7760 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4000) (v:=3760) blockA064W007R448 blockA064W007R480
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_1_0 : Block grid 64 7 0 128 14262 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7595) (v:=6667) Leaf064W007Join_0_0 Leaf064W007Join_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_1_1 : Block grid 64 7 128 256 4789 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3969) (v:=820) Leaf064W007Join_0_2 Leaf064W007Join_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_1_2 : Block grid 64 7 256 384 2038 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2038) Leaf064W007Join_0_4 Leaf064W007Join_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_1_3 : Block grid 64 7 384 512 9368 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=1608) (v:=7760) Leaf064W007Join_0_6 Leaf064W007Join_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_2_0 : Block grid 64 7 0 256 19051 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=14262) (v:=4789) Leaf064W007Join_1_0 Leaf064W007Join_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_2_1 : Block grid 64 7 256 512 11406 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2038) (v:=9368) Leaf064W007Join_1_2 Leaf064W007Join_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf064W007Join_3_0 : Block grid 64 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=19051) (v:=11406) Leaf064W007Join_2_0 Leaf064W007Join_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem leaf064_007 : Covered grid 30457 64 7 :=
  .leaf 64 7 30457 (by decide) (by decide) Leaf064W007Join_3_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
