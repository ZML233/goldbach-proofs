import Conjectures.Erdos.P114.M2854
import Conjectures.Erdos.P114.M3048
import Conjectures.Erdos.P114.M3050
import Conjectures.Erdos.P114.M3053
import Conjectures.Erdos.P114.M3057
import Conjectures.Erdos.P114.M3060
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_032Parts : List Piece :=
  [⟨8790016,[⟨⟨0,52⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,74⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,81⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,66⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_032 : Block grid 60 4 32 33 131 :=
  single grid 60 4 32 131 ⟨1310720000,⟨1210880000,1228640000⟩,⟨456600000,501640000⟩,⟨179730000,183441000⟩,⟨-9000,7245000⟩,⟨196464000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_032Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_033Parts : List Piece :=
  [⟨4395008,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,73⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨72,77⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,58⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,67⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_033 : Block grid 60 4 33 34 128 :=
  single grid 60 4 33 128 ⟨1310720000,⟨1228520000,1244620000⟩,⟨411080000,456720000⟩,⟨181632000,185124000⟩,⟨2403000,9654000⟩,⟨196362000,196602000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_033Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_034Parts : List Piece :=
  [⟨4395008,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,72⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨71,76⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,59⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,68⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_034 : Block grid 60 4 34 35 127 :=
  single grid 60 4 34 127 ⟨1310720000,⟨1244500000,1258900000⟩,⟨365000000,411200000⟩,⟨183423000,186693000⟩,⟨4815000,12063000⟩,⟨196227000,196557000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_034Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_035Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,71⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,75⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,60⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,70⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_035 : Block grid 60 4 35 36 127 :=
  single grid 60 4 35 127 ⟨1310720000,⟨1258780000,1271480000⟩,⟨318400000,365120000⟩,⟨185106000,188151000⟩,⟨7227000,14472000⟩,⟨196065000,196482000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_035Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_036Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,70⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,74⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,61⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,71⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_036 : Block grid 60 4 36 37 126 :=
  single grid 60 4 36 126 ⟨1310720000,⟨1271360000,1282360000⟩,⟨271400000,318520000⟩,⟨186675000,189495000⟩,⟨9636000,16875000⟩,⟨195873000,196380000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_036Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_037Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,69⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨68,73⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,62⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,72⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_037 : Block grid 60 4 37 38 126 :=
  single grid 60 4 37 126 ⟨1310720000,⟨1282240000,1291480000⟩,⟨224020000,271520000⟩,⟨188133000,190722000⟩,⟨12045000,19278000⟩,⟨195651000,196245000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_037Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_038Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨65,68⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,72⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,63⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,73⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_038 : Block grid 60 4 38 39 125 :=
  single grid 60 4 38 125 ⟨1310720000,⟨1291360000,1298840000⟩,⟨176320000,224140000⟩,⟨189477000,191838000⟩,⟨14454000,21678000⟩,⟨195399000,196083000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_038Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_039Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,69⟩,true,0⟩,⟨⟨71,72⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,64⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,74⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_039 : Block grid 60 4 39 40 126 :=
  single grid 60 4 39 126 ⟨1310720000,⟨1298720000,1304460000⟩,⟨128400000,176440000⟩,⟨190704000,192837000⟩,⟨16857000,24075000⟩,⟨195120000,195891000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_039Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_040Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨69,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,65⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,75⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_040 : Block grid 60 4 40 41 125 :=
  single grid 60 4 40 125 ⟨1310720000,⟨1304340000,1308300000⟩,⟨80300000,128520000⟩,⟨191820000,193722000⟩,⟨19260000,26466000⟩,⟨194808000,195669000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_040Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_041Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩,⟨⟨63,66⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,58⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,66⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,76⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_041 : Block grid 60 4 41 42 124 :=
  single grid 60 4 41 124 ⟨1310720000,⟨1308180000,1310380000⟩,⟨32100000,80420000⟩,⟨192819000,194487000⟩,⟨21660000,28857000⟩,⟨194469000,195417000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_041Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_042Parts : List Piece :=
  [⟨4395008,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,65⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,69⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,59⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨63,72⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,67⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,77⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨63,85⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_042 : Block grid 60 4 42 43 122 :=
  single grid 60 4 42 122 ⟨1310720000,⟨1310260000,1310720000⟩,⟨-16140000,32220000⟩,⟨193704000,195138000⟩,⟨24057000,31239000⟩,⟨194100000,195138000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_042Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_043Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_043 : Block grid 60 4 43 44 118 :=
  single grid 60 4 43 118 ⟨1310720000,⟨1309080000,1310680000⟩,⟨-64360000,-16020000⟩,⟨194469000,195669000⟩,⟨26448000,33621000⟩,⟨193704000,194826000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_043Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_044Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_044 : Block grid 60 4 44 45 118 :=
  single grid 60 4 44 118 ⟨1310720000,⟨1305820000,1309200000⟩,⟨-112500000,-64240000⟩,⟨195120000,196083000⟩,⟨28839000,35994000⟩,⟨193275000,194487000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_044Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_045Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_045 : Block grid 60 4 45 46 116 :=
  single grid 60 4 45 116 ⟨1310720000,⟨1300800000,1305940000⟩,⟨-160500000,-112380000⟩,⟨195651000,196380000⟩,⟨31221000,38364000⟩,⟨192819000,194118000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_045Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_046Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_046 : Block grid 60 4 46 47 115 :=
  single grid 60 4 46 115 ⟨1310720000,⟨1294000000,1300920000⟩,⟨-208260000,-160380000⟩,⟨196065000,196557000⟩,⟨33603000,40728000⟩,⟨192336000,193722000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_046Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_047Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_047 : Block grid 60 4 47 48 114 :=
  single grid 60 4 47 114 ⟨1310720000,⟨1285460000,1294120000⟩,⟨-255760000,-208140000⟩,⟨196362000,196608000⟩,⟨35976000,43086000⟩,⟨191820000,193293000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_047Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_048Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_048 : Block grid 60 4 48 49 113 :=
  single grid 60 4 48 113 ⟨1310720000,⟨1275180000,1285580000⟩,⟨-302900000,-255640000⟩,⟨196539000,196608000⟩,⟨38346000,45435000⟩,⟨191277000,192837000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_048Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_049Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_049 : Block grid 60 4 49 50 113 :=
  single grid 60 4 49 113 ⟨1310720000,⟨1263180000,1275300000⟩,⟨-349640000,-302780000⟩,⟨196362000,196608000⟩,⟨40710000,47778000⟩,⟨190704000,192354000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_049Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_050Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_050 : Block grid 60 4 50 51 109 :=
  single grid 60 4 50 109 ⟨1310720000,⟨1249440000,1263300000⟩,⟨-395900000,-349520000⟩,⟨196065000,196557000⟩,⟨43068000,50115000⟩,⟨190104000,191838000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_050Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_051Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_051 : Block grid 60 4 51 52 108 :=
  single grid 60 4 51 108 ⟨1310720000,⟨1234040000,1249560000⟩,⟨-441620000,-395780000⟩,⟨195651000,196380000⟩,⟨45417000,52446000⟩,⟨189477000,191295000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_051Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_052Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_052 : Block grid 60 4 52 53 107 :=
  single grid 60 4 52 107 ⟨1310720000,⟨1216940000,1234160000⟩,⟨-486740000,-441500000⟩,⟨195120000,196083000⟩,⟨47760000,54768000⟩,⟨188817000,190722000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_052Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_053Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_053 : Block grid 60 4 53 54 106 :=
  single grid 60 4 53 106 ⟨1310720000,⟨1198200000,1217060000⟩,⟨-531200000,-486620000⟩,⟨194469000,195669000⟩,⟨50097000,57081000⟩,⟨188133000,190122000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_053Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_054Parts : List Piece :=
  [⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_054 : Block grid 60 4 54 55 104 :=
  single grid 60 4 54 104 ⟨1310720000,⟨1177840000,1198320000⟩,⟨-574960000,-531080000⟩,⟨193704000,195138000⟩,⟨52428000,59385000⟩,⟨187416000,189495000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_054Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_055Parts : List Piece :=
  [⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_055 : Block grid 60 4 55 56 105 :=
  single grid 60 4 55 105 ⟨1310720000,⟨1155880000,1177960000⟩,⟨-617920000,-574840000⟩,⟨192819000,194487000⟩,⟨54750000,61680000⟩,⟨186675000,188835000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_055Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_056Parts : List Piece :=
  [⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_056 : Block grid 60 4 56 57 102 :=
  single grid 60 4 56 102 ⟨1310720000,⟨1132360000,1156000000⟩,⟨-660040000,-617800000⟩,⟨191820000,193722000⟩,⟨57063000,63966000⟩,⟨185904000,188151000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_056Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_057Parts : List Piece :=
  [⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_057 : Block grid 60 4 57 58 100 :=
  single grid 60 4 57 100 ⟨1310720000,⟨1107300000,1132480000⟩,⟨-701280000,-659920000⟩,⟨190704000,192837000⟩,⟨59367000,66243000⟩,⟨185106000,187434000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_057Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_058Parts : List Piece :=
  [⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_058 : Block grid 60 4 58 59 101 :=
  single grid 60 4 58 101 ⟨1310720000,⟨1080740000,1107420000⟩,⟨-741560000,-701160000⟩,⟨189477000,191838000⟩,⟨61662000,68508000⟩,⟨184278000,186693000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_058Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_059Parts : List Piece :=
  [⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_059 : Block grid 60 4 59 60 98 :=
  single grid 60 4 59 98 ⟨1310720000,⟨1052720000,1080860000⟩,⟨-780840000,-741440000⟩,⟨188133000,190722000⟩,⟨63948000,70767000⟩,⟨183423000,185922000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_059Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_060Parts : List Piece :=
  [⟨70320128,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_060 : Block grid 60 4 60 61 97 :=
  single grid 60 4 60 97 ⟨1310720000,⟨1023260000,1052840000⟩,⟨-819060000,-780720000⟩,⟨186675000,189495000⟩,⟨66225000,73011000⟩,⟨182541000,185124000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_060Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_061Parts : List Piece :=
  [⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_061 : Block grid 60 4 61 62 94 :=
  single grid 60 4 61 94 ⟨1310720000,⟨992420000,1023380000⟩,⟨-856180000,-818940000⟩,⟨185106000,188151000⟩,⟨68490000,75246000⟩,⟨181632000,184296000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_061Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_062Parts : List Piece :=
  [⟨70320128,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_062 : Block grid 60 4 62 63 97 :=
  single grid 60 4 62 97 ⟨1310720000,⟨960240000,992540000⟩,⟨-892120000,-856060000⟩,⟨183423000,186693000⟩,⟨70749000,77469000⟩,⟨180696000,183441000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_062Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_063Parts : List Piece :=
  [⟨70320128,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_063 : Block grid 60 4 63 64 97 :=
  single grid 60 4 63 97 ⟨1310720000,⟨926740000,960360000⟩,⟨-926860000,-892000000⟩,⟨181632000,185124000⟩,⟨72993000,79680000⟩,⟨179730000,182559000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_063Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_0 : Block grid 60 4 32 34 259 :=
  SexticBands.join (i:=32) (j:=33) (k:=34) (u:=131) (v:=128) r060_004_032 r060_004_033
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_1 : Block grid 60 4 34 36 254 :=
  SexticBands.join (i:=34) (j:=35) (k:=36) (u:=127) (v:=127) r060_004_034 r060_004_035
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_2 : Block grid 60 4 36 38 252 :=
  SexticBands.join (i:=36) (j:=37) (k:=38) (u:=126) (v:=126) r060_004_036 r060_004_037
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_3 : Block grid 60 4 38 40 251 :=
  SexticBands.join (i:=38) (j:=39) (k:=40) (u:=125) (v:=126) r060_004_038 r060_004_039
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_4 : Block grid 60 4 40 42 249 :=
  SexticBands.join (i:=40) (j:=41) (k:=42) (u:=125) (v:=124) r060_004_040 r060_004_041
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_5 : Block grid 60 4 42 44 240 :=
  SexticBands.join (i:=42) (j:=43) (k:=44) (u:=122) (v:=118) r060_004_042 r060_004_043
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_6 : Block grid 60 4 44 46 234 :=
  SexticBands.join (i:=44) (j:=45) (k:=46) (u:=118) (v:=116) r060_004_044 r060_004_045
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_7 : Block grid 60 4 46 48 229 :=
  SexticBands.join (i:=46) (j:=47) (k:=48) (u:=115) (v:=114) r060_004_046 r060_004_047
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_8 : Block grid 60 4 48 50 226 :=
  SexticBands.join (i:=48) (j:=49) (k:=50) (u:=113) (v:=113) r060_004_048 r060_004_049
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_9 : Block grid 60 4 50 52 217 :=
  SexticBands.join (i:=50) (j:=51) (k:=52) (u:=109) (v:=108) r060_004_050 r060_004_051
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_10 : Block grid 60 4 52 54 213 :=
  SexticBands.join (i:=52) (j:=53) (k:=54) (u:=107) (v:=106) r060_004_052 r060_004_053
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_11 : Block grid 60 4 54 56 209 :=
  SexticBands.join (i:=54) (j:=55) (k:=56) (u:=104) (v:=105) r060_004_054 r060_004_055
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_12 : Block grid 60 4 56 58 202 :=
  SexticBands.join (i:=56) (j:=57) (k:=58) (u:=102) (v:=100) r060_004_056 r060_004_057
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_13 : Block grid 60 4 58 60 199 :=
  SexticBands.join (i:=58) (j:=59) (k:=60) (u:=101) (v:=98) r060_004_058 r060_004_059
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_14 : Block grid 60 4 60 62 191 :=
  SexticBands.join (i:=60) (j:=61) (k:=62) (u:=97) (v:=94) r060_004_060 r060_004_061
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_0_15 : Block grid 60 4 62 64 194 :=
  SexticBands.join (i:=62) (j:=63) (k:=64) (u:=97) (v:=97) r060_004_062 r060_004_063
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_1_0 : Block grid 60 4 32 36 513 :=
  SexticBands.join (i:=32) (j:=34) (k:=36) (u:=259) (v:=254) partA060W004R032_0_0 partA060W004R032_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_1_1 : Block grid 60 4 36 40 503 :=
  SexticBands.join (i:=36) (j:=38) (k:=40) (u:=252) (v:=251) partA060W004R032_0_2 partA060W004R032_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_1_2 : Block grid 60 4 40 44 489 :=
  SexticBands.join (i:=40) (j:=42) (k:=44) (u:=249) (v:=240) partA060W004R032_0_4 partA060W004R032_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_1_3 : Block grid 60 4 44 48 463 :=
  SexticBands.join (i:=44) (j:=46) (k:=48) (u:=234) (v:=229) partA060W004R032_0_6 partA060W004R032_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_1_4 : Block grid 60 4 48 52 443 :=
  SexticBands.join (i:=48) (j:=50) (k:=52) (u:=226) (v:=217) partA060W004R032_0_8 partA060W004R032_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_1_5 : Block grid 60 4 52 56 422 :=
  SexticBands.join (i:=52) (j:=54) (k:=56) (u:=213) (v:=209) partA060W004R032_0_10 partA060W004R032_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_1_6 : Block grid 60 4 56 60 401 :=
  SexticBands.join (i:=56) (j:=58) (k:=60) (u:=202) (v:=199) partA060W004R032_0_12 partA060W004R032_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_1_7 : Block grid 60 4 60 64 385 :=
  SexticBands.join (i:=60) (j:=62) (k:=64) (u:=191) (v:=194) partA060W004R032_0_14 partA060W004R032_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_2_0 : Block grid 60 4 32 40 1016 :=
  SexticBands.join (i:=32) (j:=36) (k:=40) (u:=513) (v:=503) partA060W004R032_1_0 partA060W004R032_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_2_1 : Block grid 60 4 40 48 952 :=
  SexticBands.join (i:=40) (j:=44) (k:=48) (u:=489) (v:=463) partA060W004R032_1_2 partA060W004R032_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_2_2 : Block grid 60 4 48 56 865 :=
  SexticBands.join (i:=48) (j:=52) (k:=56) (u:=443) (v:=422) partA060W004R032_1_4 partA060W004R032_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_2_3 : Block grid 60 4 56 64 786 :=
  SexticBands.join (i:=56) (j:=60) (k:=64) (u:=401) (v:=385) partA060W004R032_1_6 partA060W004R032_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_3_0 : Block grid 60 4 32 48 1968 :=
  SexticBands.join (i:=32) (j:=40) (k:=48) (u:=1016) (v:=952) partA060W004R032_2_0 partA060W004R032_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_3_1 : Block grid 60 4 48 64 1651 :=
  SexticBands.join (i:=48) (j:=56) (k:=64) (u:=865) (v:=786) partA060W004R032_2_2 partA060W004R032_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R032_4_0 : Block grid 60 4 32 64 3619 :=
  SexticBands.join (i:=32) (j:=48) (k:=64) (u:=1968) (v:=1651) partA060W004R032_3_0 partA060W004R032_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA060W004R032 : Block grid 60 4 32 64 3619 := partA060W004R032_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_000Parts : List Piece :=
  [⟨17580032,[⟨⟨55,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,66⟩,false,17580032⟩,⟨⟨66,70⟩,false,17580032⟩],[⟨⟨17,93⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨12,58⟩,false,0⟩,⟨⟨58,81⟩,false,0⟩,⟨⟨81,92⟩,false,0⟩,⟨⟨92,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨11,36⟩,false,0⟩,⟨⟨36,61⟩,false,0⟩,⟨⟨61,86⟩,false,0⟩,⟨⟨86,99⟩,false,0⟩,⟨⟨99,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_000 : Block grid 60 4 0 1 90 :=
  single grid 60 4 0 90 ⟨1310720000,⟨-60000,48300000⟩,⟨1309760000,1310720000⟩,⟨70749000,79680000⟩,⟨-75246000,-68490000⟩,⟨181632000,184296000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_000Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_001Parts : List Piece :=
  [⟨17580032,[⟨⟨0,6⟩,true,0⟩,⟨⟨54,58⟩,false,17580032⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,66⟩,false,17580032⟩,⟨⟨66,70⟩,false,17580032⟩,⟨⟨70,72⟩,false,17580032⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨19,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨14,59⟩,false,0⟩,⟨⟨59,81⟩,false,0⟩,⟨⟨81,92⟩,false,0⟩,⟨⟨92,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨13,37⟩,false,0⟩,⟨⟨37,62⟩,false,0⟩,⟨⟨62,87⟩,false,0⟩,⟨⟨87,99⟩,false,0⟩,⟨⟨99,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_001 : Block grid 60 4 1 2 102 :=
  single grid 60 4 1 102 ⟨1310720000,⟨48180000,96480000⟩,⟨1307100000,1309880000⟩,⟨75228000,84069000⟩,⟨-73011000,-66225000⟩,⟨182541000,185124000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_001Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_002Parts : List Piece :=
  [⟨17580032,[⟨⟨0,9⟩,true,0⟩,⟨⟨50,52⟩,false,17580032⟩,⟨⟨52,54⟩,false,17580032⟩,⟨⟨54,56⟩,false,17580032⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨58,61⟩,false,17580032⟩,⟨⟨61,65⟩,false,17580032⟩,⟨⟨65,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩,⟨⟨69,71⟩,false,17580032⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨21,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨16,60⟩,false,0⟩,⟨⟨60,82⟩,false,0⟩,⟨⟨82,93⟩,false,0⟩,⟨⟨93,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨102,103⟩,false,0⟩,⟨⟨103,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_002 : Block grid 60 4 2 3 109 :=
  single grid 60 4 2 109 ⟨1310720000,⟨96360000,144520000⟩,⟨1302660000,1307220000⟩,⟨79662000,88404000⟩,⟨-70767000,-63948000⟩,⟨183423000,185922000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_002Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_003Parts : List Piece :=
  [⟨17580032,[⟨⟨0,12⟩,true,0⟩,⟨⟨54,56⟩,false,17580032⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨58,61⟩,false,17580032⟩,⟨⟨61,63⟩,false,17580032⟩,⟨⟨63,65⟩,false,17580032⟩,⟨⟨65,68⟩,false,17580032⟩,⟨⟨68,70⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨22,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨18,60⟩,false,0⟩,⟨⟨60,81⟩,false,0⟩,⟨⟨81,92⟩,false,0⟩,⟨⟨92,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_003 : Block grid 60 4 3 4 111 :=
  single grid 60 4 3 111 ⟨1310720000,⟨144400000,192380000⟩,⟨1296460000,1302780000⟩,⟨84051000,92688000⟩,⟨-68508000,-61662000⟩,⟨184278000,186693000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_003Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_004Parts : List Piece :=
  [⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨49,50⟩,false,17580032⟩,⟨⟨50,51⟩,false,17580032⟩,⟨⟨51,53⟩,false,17580032⟩,⟨⟨53,54⟩,false,17580032⟩,⟨⟨54,56⟩,false,17580032⟩,⟨⟨56,59⟩,false,17580032⟩,⟨⟨59,62⟩,false,17580032⟩,⟨⟨62,65⟩,false,17580032⟩,⟨⟨65,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩,⟨⟨70,71⟩,false,17580032⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨24,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_004 : Block grid 60 4 4 5 118 :=
  single grid 60 4 4 118 ⟨1310720000,⟨192260000,239960000⟩,⟨1288500000,1296580000⟩,⟨88386000,96915000⟩,⟨-66243000,-59367000⟩,⟨185106000,187434000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_004Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_005Parts : List Piece :=
  [⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨49,50⟩,false,17580032⟩,⟨⟨50,51⟩,false,17580032⟩,⟨⟨51,52⟩,false,17580032⟩,⟨⟨52,53⟩,false,17580032⟩,⟨⟨53,54⟩,false,17580032⟩,⟨⟨54,56⟩,false,17580032⟩,⟨⟨56,57⟩,false,17580032⟩,⟨⟨57,59⟩,false,17580032⟩,⟨⟨59,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩,⟨⟨65,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨25,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,10⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_005 : Block grid 60 4 5 6 120 :=
  single grid 60 4 5 120 ⟨1310720000,⟨239840000,287240000⟩,⟨1278800000,1288620000⟩,⟨92670000,101085000⟩,⟨-63966000,-57063000⟩,⟨185904000,188151000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_005Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_006Parts : List Piece :=
  [⟨8790016,[⟨⟨0,18⟩,true,0⟩,⟨⟨59,71⟩,false,8790016⟩,⟨⟨71,84⟩,false,8790016⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨27,92⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨57,59⟩,false,17580032⟩,⟨⟨59,61⟩,false,17580032⟩,⟨⟨62,64⟩,false,17580032⟩,⟨⟨64,66⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,97⟩,false,0⟩,⟨⟨97,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_006 : Block grid 60 4 6 7 122 :=
  single grid 60 4 6 122 ⟨1310720000,⟨287120000,334100000⟩,⟨1267360000,1278920000⟩,⟨96897000,105192000⟩,⟨-61680000,-54750000⟩,⟨186675000,188835000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_006Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_007Parts : List Piece :=
  [⟨8790016,[⟨⟨0,20⟩,true,0⟩,⟨⟨53,59⟩,false,8790016⟩,⟨⟨59,71⟩,false,8790016⟩,⟨⟨71,83⟩,false,8790016⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨35,43⟩,false,0⟩,⟨⟨43,59⟩,false,0⟩,⟨⟨59,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨60,62⟩,false,17580032⟩,⟨⟨65,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,27⟩,true,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,13⟩,true,0⟩,⟨⟨19,26⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_007 : Block grid 60 4 7 8 123 :=
  single grid 60 4 7 123 ⟨1310720000,⟨333980000,380540000⟩,⟨1254220000,1267480000⟩,⟨101067000,109236000⟩,⟨-59385000,-52428000⟩,⟨187416000,189495000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_007Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_008Parts : List Piece :=
  [⟨8790016,[⟨⟨0,22⟩,true,0⟩,⟨⟨60,71⟩,false,8790016⟩,⟨⟨71,83⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨32,40⟩,false,0⟩,⟨⟨40,57⟩,false,0⟩,⟨⟨57,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,63⟩,false,17580032⟩,⟨⟨63,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩,⟨⟨65,66⟩,false,17580032⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,27⟩,true,0⟩,⟨⟨27,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_008 : Block grid 60 4 8 9 126 :=
  single grid 60 4 8 126 ⟨1310720000,⟨380420000,426440000⟩,⟨1239360000,1254340000⟩,⟨105174000,113217000⟩,⟨-57081000,-50097000⟩,⟨188133000,190122000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_008Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_009Parts : List Piece :=
  [⟨8790016,[⟨⟨0,24⟩,true,0⟩,⟨⟨60,71⟩,false,8790016⟩,⟨⟨71,82⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨33,45⟩,false,0⟩,⟨⟨45,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨64,68⟩,false,13185024⟩,⟨⟨68,72⟩,false,13185024⟩,⟨⟨72,76⟩,false,13185024⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,false,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_009 : Block grid 60 4 9 10 124 :=
  single grid 60 4 9 124 ⟨1310720000,⟨426320000,471780000⟩,⟨1222820000,1239480000⟩,⟨109218000,117126000⟩,⟨-54768000,-47760000⟩,⟨188817000,190722000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_009Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_010Parts : List Piece :=
  [⟨8790016,[⟨⟨0,26⟩,true,0⟩,⟨⟨60,70⟩,false,8790016⟩,⟨⟨70,81⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨33,45⟩,false,0⟩,⟨⟨45,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,26⟩,true,0⟩,⟨⟨56,60⟩,false,13185024⟩,⟨⟨63,67⟩,false,13185024⟩,⟨⟨67,71⟩,false,13185024⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,98⟩,false,0⟩,⟨⟨98,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_010 : Block grid 60 4 10 11 125 :=
  single grid 60 4 10 125 ⟨1310720000,⟨471660000,516460000⟩,⟨1204640000,1222940000⟩,⟨113199000,120966000⟩,⟨-52446000,-45417000⟩,⟨189477000,191295000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_010Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_011Parts : List Piece :=
  [⟨8790016,[⟨⟨0,27⟩,true,0⟩,⟨⟨61,71⟩,false,8790016⟩,⟨⟨71,81⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨33,44⟩,false,0⟩,⟨⟨44,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,27⟩,true,0⟩,⟨⟨57,61⟩,false,13185024⟩,⟨⟨64,68⟩,false,13185024⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_011 : Block grid 60 4 11 12 125 :=
  single grid 60 4 11 125 ⟨1310720000,⟨516340000,560460000⟩,⟨1184800000,1204760000⟩,⟨117108000,124734000⟩,⟨-50115000,-43068000⟩,⟨190104000,191838000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_011Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_012Parts : List Piece :=
  [⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨56,61⟩,false,8790016⟩,⟨⟨61,70⟩,false,8790016⟩,⟨⟨70,80⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,27⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,29⟩,true,0⟩,⟨⟨67,70⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,36⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_012 : Block grid 60 4 12 13 127 :=
  single grid 60 4 12 127 ⟨1310720000,⟨560340000,603680000⟩,⟨1163380000,1184920000⟩,⟨120948000,128427000⟩,⟨-47778000,-40710000⟩,⟨190704000,192354000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_012Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_013Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨56,61⟩,false,8790016⟩,⟨⟨61,70⟩,false,8790016⟩,⟨⟨70,80⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,27⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,30⟩,true,0⟩,⟨⟨63,66⟩,false,13185024⟩,⟨⟨66,69⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,38⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_013 : Block grid 60 4 13 14 127 :=
  single grid 60 4 13 127 ⟨1310720000,⟨603560000,646100000⟩,⟨1140380000,1163500000⟩,⟨124716000,132042000⟩,⟨-45435000,-38346000⟩,⟨191277000,192837000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_013Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_014Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨59,69⟩,false,8790016⟩,⟨⟨69,79⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩,⟨⟨38,44⟩,false,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,32⟩,true,0⟩,⟨⟨66,68⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_014 : Block grid 60 4 14 15 128 :=
  single grid 60 4 14 128 ⟨1310720000,⟨645980000,687640000⟩,⟨1115820000,1140500000⟩,⟨128409000,135576000⟩,⟨-43086000,-35976000⟩,⟨191820000,193293000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_014Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_015Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨59,68⟩,false,8790016⟩,⟨⟨68,78⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨43,87⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,33⟩,true,0⟩,⟨⟨62,64⟩,false,13185024⟩,⟨⟨64,66⟩,false,13185024⟩,⟨⟨66,68⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_015 : Block grid 60 4 15 16 129 :=
  single grid 60 4 15 129 ⟨1310720000,⟨687520000,728240000⟩,⟨1089760000,1115940000⟩,⟨132024000,139029000⟩,⟨-40728000,-33603000⟩,⟨192336000,193722000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_015Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_016Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨67,72⟩,false,8790016⟩,⟨⟨72,77⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,87⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,35⟩,true,0⟩,⟨⟨66,67⟩,false,13185024⟩,⟨⟨67,68⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,43⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_016 : Block grid 60 4 16 17 130 :=
  single grid 60 4 16 130 ⟨1310720000,⟨728120000,767860000⟩,⟨1062220000,1089880000⟩,⟨135558000,142401000⟩,⟨-38364000,-31221000⟩,⟨192819000,194118000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_016Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_017Parts : List Piece :=
  [⟨8790016,[⟨⟨0,36⟩,true,0⟩,⟨⟨62,67⟩,false,8790016⟩,⟨⟨71,76⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,39⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,45⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_017 : Block grid 60 4 17 18 128 :=
  single grid 60 4 17 128 ⟨1310720000,⟨767740000,806440000⟩,⟨1033240000,1062340000⟩,⟨139011000,145683000⟩,⟨-35994000,-28839000⟩,⟨193275000,194487000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_017Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_018Parts : List Piece :=
  [⟨8790016,[⟨⟨0,38⟩,true,0⟩,⟨⟨71,76⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩,⟨⟨90,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_018 : Block grid 60 4 18 19 128 :=
  single grid 60 4 18 128 ⟨1310720000,⟨806320000,843940000⟩,⟨1002860000,1033360000⟩,⟨142383000,148881000⟩,⟨-33621000,-26448000⟩,⟨193704000,194826000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_018Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_019Parts : List Piece :=
  [⟨8790016,[⟨⟨0,39⟩,true,0⟩,⟨⟨70,75⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_019 : Block grid 60 4 19 20 128 :=
  single grid 60 4 19 128 ⟨1310720000,⟨843820000,880280000⟩,⟨971100000,1002980000⟩,⟨145665000,151989000⟩,⟨-31239000,-24057000⟩,⟨194100000,195138000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_019Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_020Parts : List Piece :=
  [⟨8790016,[⟨⟨0,40⟩,true,0⟩,⟨⟨66,70⟩,false,8790016⟩,⟨⟨70,74⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨90,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,43⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_020 : Block grid 60 4 20 21 129 :=
  single grid 60 4 20 129 ⟨1310720000,⟨880160000,915420000⟩,⟨938060000,971220000⟩,⟨148863000,155004000⟩,⟨-28857000,-21660000⟩,⟨194469000,195417000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_020Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_021Parts : List Piece :=
  [⟨8790016,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,40⟩,true,0⟩,⟨⟨60,63⟩,false,8790016⟩,⟨⟨65,68⟩,false,8790016⟩,⟨⟨71,73⟩,false,8790016⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,46⟩,true,0⟩,⟨⟨46,51⟩,true,0⟩,⟨⟨51,62⟩,false,0⟩,⟨⟨62,83⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,51⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_021 : Block grid 60 4 21 22 130 :=
  single grid 60 4 21 130 ⟨1310720000,⟨915300000,949340000⟩,⟨903720000,938180000⟩,⟨151971000,157926000⟩,⟨-26466000,-19260000⟩,⟨194808000,195669000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_021Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_022Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,39⟩,true,0⟩,⟨⟨62,64⟩,false,8790016⟩,⟨⟨64,66⟩,false,8790016⟩,⟨⟨66,68⟩,false,8790016⟩,⟨⟨69,71⟩,false,8790016⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,51⟩,true,0⟩,⟨⟨51,62⟩,false,0⟩,⟨⟨62,83⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,46⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨46,53⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_022 : Block grid 60 4 22 23 130 :=
  single grid 60 4 22 130 ⟨1310720000,⟨949220000,981960000⟩,⟨868180000,903840000⟩,⟨154986000,160752000⟩,⟨-24075000,-16857000⟩,⟨195120000,195891000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_022Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_023Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,43⟩,true,0⟩,⟨⟨61,63⟩,false,8790016⟩,⟨⟨63,65⟩,false,8790016⟩,⟨⟨65,67⟩,false,8790016⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,51⟩,true,0⟩,⟨⟨51,61⟩,false,0⟩,⟨⟨61,82⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_023 : Block grid 60 4 23 24 130 :=
  single grid 60 4 23 130 ⟨1310720000,⟨981840000,1013260000⟩,⟨831440000,868300000⟩,⟨157908000,163482000⟩,⟨-21678000,-14454000⟩,⟨195399000,196083000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_023Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_024Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,41⟩,true,0⟩,⟨⟨41,45⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,81⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩,⟨⟨86,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_024 : Block grid 60 4 24 25 131 :=
  single grid 60 4 24 131 ⟨1310720000,⟨1013140000,1043160000⟩,⟨793580000,831560000⟩,⟨160734000,166113000⟩,⟨-19278000,-12045000⟩,⟨195651000,196245000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_024Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_025Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,39⟩,true,0⟩,⟨⟨39,43⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,81⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,false,0⟩,⟨⟨65,76⟩,false,0⟩,⟨⟨76,81⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,49⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,57⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_025 : Block grid 60 4 25 26 131 :=
  single grid 60 4 25 131 ⟨1310720000,⟨1043040000,1071680000⟩,⟨754660000,793700000⟩,⟨163464000,168645000⟩,⟨-16875000,-9636000⟩,⟨195873000,196380000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_025Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_026Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,true,0⟩,⟨⟨60,80⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,false,0⟩,⟨⟨64,75⟩,false,0⟩,⟨⟨75,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,58⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_026 : Block grid 60 4 26 27 131 :=
  single grid 60 4 26 131 ⟨1310720000,⟨1071560000,1098720000⟩,⟨714700000,754780000⟩,⟨166095000,171075000⟩,⟨-14472000,-7227000⟩,⟨196065000,196482000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_026Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_027Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,49⟩,true,0⟩,⟨⟨49,59⟩,true,0⟩,⟨⟨59,79⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,false,0⟩,⟨⟨64,75⟩,false,0⟩,⟨⟨75,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩,⟨⟨85,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,60⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_027 : Block grid 60 4 27 28 132 :=
  single grid 60 4 27 132 ⟨1310720000,⟨1098600000,1124300000⟩,⟨673780000,714820000⟩,⟨168627000,173400000⟩,⟨-12063000,-4815000⟩,⟨196227000,196557000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_027Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_028Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,48⟩,true,0⟩,⟨⟨48,58⟩,true,0⟩,⟨⟨58,78⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩,⟨⟨79,82⟩,false,0⟩,⟨⟨83,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,61⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_028 : Block grid 60 4 28 29 132 :=
  single grid 60 4 28 132 ⟨1310720000,⟨1124180000,1148340000⟩,⟨631940000,673900000⟩,⟨171057000,175623000⟩,⟨-9654000,-2403000⟩,⟨196362000,196602000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_028Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_029Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,49⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,47⟩,true,0⟩,⟨⟨47,57⟩,true,0⟩,⟨⟨57,77⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,false,0⟩,⟨⟨73,78⟩,false,0⟩,⟨⟨78,81⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,83⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,62⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_029 : Block grid 60 4 29 30 132 :=
  single grid 60 4 29 132 ⟨1310720000,⟨1148220000,1170820000⟩,⟨589240000,632060000⟩,⟨173382000,177738000⟩,⟨-7245000,9000⟩,⟨196464000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_029Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_030Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,76⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩,⟨⟨77,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,64⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_030 : Block grid 60 4 30 31 132 :=
  single grid 60 4 30 132 ⟨1310720000,⟨1170700000,1191720000⟩,⟨545760000,589360000⟩,⟨175605000,179748000⟩,⟨-4833000,2421000⟩,⟨196539000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_030Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r060_004_031Parts : List Piece :=
  [⟨8790016,[⟨⟨0,51⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,75⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩,⟨⟨76,82⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,65⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r060_004_031 : Block grid 60 4 31 32 131 :=
  single grid 60 4 31 131 ⟨1310720000,⟨1191600000,1211000000⟩,⟨501520000,545880000⟩,⟨177720000,181650000⟩,⟨-2421000,4833000⟩,⟨196539000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r060_004_031Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_0 : Block grid 60 4 0 2 192 :=
  SexticBands.join (i:=0) (j:=1) (k:=2) (u:=90) (v:=102) r060_004_000 r060_004_001
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_1 : Block grid 60 4 2 4 220 :=
  SexticBands.join (i:=2) (j:=3) (k:=4) (u:=109) (v:=111) r060_004_002 r060_004_003
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_2 : Block grid 60 4 4 6 238 :=
  SexticBands.join (i:=4) (j:=5) (k:=6) (u:=118) (v:=120) r060_004_004 r060_004_005
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_3 : Block grid 60 4 6 8 245 :=
  SexticBands.join (i:=6) (j:=7) (k:=8) (u:=122) (v:=123) r060_004_006 r060_004_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_4 : Block grid 60 4 8 10 250 :=
  SexticBands.join (i:=8) (j:=9) (k:=10) (u:=126) (v:=124) r060_004_008 r060_004_009
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_5 : Block grid 60 4 10 12 250 :=
  SexticBands.join (i:=10) (j:=11) (k:=12) (u:=125) (v:=125) r060_004_010 r060_004_011
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_6 : Block grid 60 4 12 14 254 :=
  SexticBands.join (i:=12) (j:=13) (k:=14) (u:=127) (v:=127) r060_004_012 r060_004_013
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_7 : Block grid 60 4 14 16 257 :=
  SexticBands.join (i:=14) (j:=15) (k:=16) (u:=128) (v:=129) r060_004_014 r060_004_015
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_8 : Block grid 60 4 16 18 258 :=
  SexticBands.join (i:=16) (j:=17) (k:=18) (u:=130) (v:=128) r060_004_016 r060_004_017
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_9 : Block grid 60 4 18 20 256 :=
  SexticBands.join (i:=18) (j:=19) (k:=20) (u:=128) (v:=128) r060_004_018 r060_004_019
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_10 : Block grid 60 4 20 22 259 :=
  SexticBands.join (i:=20) (j:=21) (k:=22) (u:=129) (v:=130) r060_004_020 r060_004_021
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_11 : Block grid 60 4 22 24 260 :=
  SexticBands.join (i:=22) (j:=23) (k:=24) (u:=130) (v:=130) r060_004_022 r060_004_023
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_12 : Block grid 60 4 24 26 262 :=
  SexticBands.join (i:=24) (j:=25) (k:=26) (u:=131) (v:=131) r060_004_024 r060_004_025
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_13 : Block grid 60 4 26 28 263 :=
  SexticBands.join (i:=26) (j:=27) (k:=28) (u:=131) (v:=132) r060_004_026 r060_004_027
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_14 : Block grid 60 4 28 30 264 :=
  SexticBands.join (i:=28) (j:=29) (k:=30) (u:=132) (v:=132) r060_004_028 r060_004_029
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_0_15 : Block grid 60 4 30 32 263 :=
  SexticBands.join (i:=30) (j:=31) (k:=32) (u:=132) (v:=131) r060_004_030 r060_004_031
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_1_0 : Block grid 60 4 0 4 412 :=
  SexticBands.join (i:=0) (j:=2) (k:=4) (u:=192) (v:=220) partA060W004R000_0_0 partA060W004R000_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_1_1 : Block grid 60 4 4 8 483 :=
  SexticBands.join (i:=4) (j:=6) (k:=8) (u:=238) (v:=245) partA060W004R000_0_2 partA060W004R000_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_1_2 : Block grid 60 4 8 12 500 :=
  SexticBands.join (i:=8) (j:=10) (k:=12) (u:=250) (v:=250) partA060W004R000_0_4 partA060W004R000_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_1_3 : Block grid 60 4 12 16 511 :=
  SexticBands.join (i:=12) (j:=14) (k:=16) (u:=254) (v:=257) partA060W004R000_0_6 partA060W004R000_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_1_4 : Block grid 60 4 16 20 514 :=
  SexticBands.join (i:=16) (j:=18) (k:=20) (u:=258) (v:=256) partA060W004R000_0_8 partA060W004R000_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_1_5 : Block grid 60 4 20 24 519 :=
  SexticBands.join (i:=20) (j:=22) (k:=24) (u:=259) (v:=260) partA060W004R000_0_10 partA060W004R000_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_1_6 : Block grid 60 4 24 28 525 :=
  SexticBands.join (i:=24) (j:=26) (k:=28) (u:=262) (v:=263) partA060W004R000_0_12 partA060W004R000_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_1_7 : Block grid 60 4 28 32 527 :=
  SexticBands.join (i:=28) (j:=30) (k:=32) (u:=264) (v:=263) partA060W004R000_0_14 partA060W004R000_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_2_0 : Block grid 60 4 0 8 895 :=
  SexticBands.join (i:=0) (j:=4) (k:=8) (u:=412) (v:=483) partA060W004R000_1_0 partA060W004R000_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_2_1 : Block grid 60 4 8 16 1011 :=
  SexticBands.join (i:=8) (j:=12) (k:=16) (u:=500) (v:=511) partA060W004R000_1_2 partA060W004R000_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_2_2 : Block grid 60 4 16 24 1033 :=
  SexticBands.join (i:=16) (j:=20) (k:=24) (u:=514) (v:=519) partA060W004R000_1_4 partA060W004R000_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_2_3 : Block grid 60 4 24 32 1052 :=
  SexticBands.join (i:=24) (j:=28) (k:=32) (u:=525) (v:=527) partA060W004R000_1_6 partA060W004R000_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_3_0 : Block grid 60 4 0 16 1906 :=
  SexticBands.join (i:=0) (j:=8) (k:=16) (u:=895) (v:=1011) partA060W004R000_2_0 partA060W004R000_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_3_1 : Block grid 60 4 16 32 2085 :=
  SexticBands.join (i:=16) (j:=24) (k:=32) (u:=1033) (v:=1052) partA060W004R000_2_2 partA060W004R000_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA060W004R000_4_0 : Block grid 60 4 0 32 3991 :=
  SexticBands.join (i:=0) (j:=16) (k:=32) (u:=1906) (v:=2085) partA060W004R000_3_0 partA060W004R000_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA060W004R000 : Block grid 60 4 0 32 3991 := partA060W004R000_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_0_0 : Block grid 60 4 0 64 7610 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=3991) (v:=3619) blockA060W004R000 blockA060W004R032
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_0_1 : Block grid 60 4 64 128 6525 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=2946) (v:=3579) blockA060W004R064 blockA060W004R096
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_0_2 : Block grid 60 4 128 192 3901 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3407) (v:=494) blockA060W004R128 blockA060W004R160
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_0_3 : Block grid 60 4 192 256 705 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=705) blockA060W004R192 blockA060W004R224
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_0_4 : Block grid 60 4 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA060W004R256 blockA060W004R288
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_0_5 : Block grid 60 4 320 384 2207 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=364) (v:=1843) blockA060W004R320 blockA060W004R352
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_0_6 : Block grid 60 4 384 448 1715 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=242) (v:=1473) blockA060W004R384 blockA060W004R416
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_0_7 : Block grid 60 4 448 512 7794 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4001) (v:=3793) blockA060W004R448 blockA060W004R480
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_1_0 : Block grid 60 4 0 128 14135 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7610) (v:=6525) Leaf060W004Join_0_0 Leaf060W004Join_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_1_1 : Block grid 60 4 128 256 4606 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3901) (v:=705) Leaf060W004Join_0_2 Leaf060W004Join_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_1_2 : Block grid 60 4 256 384 2207 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2207) Leaf060W004Join_0_4 Leaf060W004Join_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_1_3 : Block grid 60 4 384 512 9509 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=1715) (v:=7794) Leaf060W004Join_0_6 Leaf060W004Join_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_2_0 : Block grid 60 4 0 256 18741 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=14135) (v:=4606) Leaf060W004Join_1_0 Leaf060W004Join_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_2_1 : Block grid 60 4 256 512 11716 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2207) (v:=9509) Leaf060W004Join_1_2 Leaf060W004Join_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf060W004Join_3_0 : Block grid 60 4 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=18741) (v:=11716) Leaf060W004Join_2_0 Leaf060W004Join_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem leaf060_004 : Covered grid 30457 60 4 :=
  .leaf 60 4 30457 (by decide) (by decide) Leaf060W004Join_3_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
