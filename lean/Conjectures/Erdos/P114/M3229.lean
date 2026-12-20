import Conjectures.Erdos.P114.M2854
import Conjectures.Erdos.P114.M2917
import Conjectures.Erdos.P114.M2921
import Conjectures.Erdos.P114.M2923
import Conjectures.Erdos.P114.M2927
import Conjectures.Erdos.P114.M2930
import Conjectures.Erdos.P114.M2932
import Conjectures.Erdos.P114.M3169
import Conjectures.Erdos.P114.M3158
import Conjectures.Erdos.P114.M3159
import Conjectures.Erdos.P114.M3160
import Conjectures.Erdos.P114.M3161
import Conjectures.Erdos.P114.M3162
import Conjectures.Erdos.P114.M3163
import Conjectures.Erdos.P114.M3164
import Conjectures.Erdos.P114.M3165
import Conjectures.Erdos.P114.M3166
import Conjectures.Erdos.P114.M3167
import Conjectures.Erdos.P114.M3168
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_032Parts : List Piece :=
  [⟨17580032,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,83⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩,⟨⟨81,87⟩,true,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨91,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,87⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_032 : Block grid 7 7 32 33 138 :=
  single grid 7 7 32 138 ⟨1310720000,⟨1210880000,1228640000⟩,⟨456600000,501640000⟩,⟨144855000,153507000⟩,⟨59367000,69639000⟩,⟨183855000,187434000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_032Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_033Parts : List Piece :=
  [⟨17580032,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,82⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩,⟨⟨86,89⟩,true,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,true,0⟩,⟨⟨74,86⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_033 : Block grid 7 7 33 34 138 :=
  single grid 7 7 33 138 ⟨1310720000,⟨1228520000,1244620000⟩,⟨411080000,456720000⟩,⟨148071000,156474000⟩,⟨61662000,71889000⟩,⟨182985000,186693000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_033Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_034Parts : List Piece :=
  [⟨17580032,[⟨⟨0,48⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,81⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,true,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,58⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩,⟨⟨73,85⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_034 : Block grid 7 7 34 35 136 :=
  single grid 7 7 34 136 ⟨1310720000,⟨1244500000,1258900000⟩,⟨365000000,411200000⟩,⟨151200000,159351000⟩,⟨63948000,74130000⟩,⟨182091000,185922000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_034Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_035Parts : List Piece :=
  [⟨17580032,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,80⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,true,0⟩,⟨⟨84,87⟩,true,0⟩,⟨⟨87,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,59⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_035 : Block grid 7 7 35 36 137 :=
  single grid 7 7 35 137 ⟨1310720000,⟨1258780000,1271480000⟩,⟨318400000,365120000⟩,⟨154239000,162129000⟩,⟨66225000,76359000⟩,⟨181167000,185124000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_035Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_036Parts : List Piece :=
  [⟨17580032,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,79⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,83⟩,true,0⟩,⟨⟨83,86⟩,true,0⟩,⟨⟨86,89⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,60⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_036 : Block grid 7 7 36 37 137 :=
  single grid 7 7 36 137 ⟨1310720000,⟨1271360000,1282360000⟩,⟨271400000,318520000⟩,⟨157185000,164808000⟩,⟨68490000,78576000⟩,⟨180216000,184296000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_036Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_037Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,78⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩,⟨⟨81,82⟩,true,0⟩,⟨⟨82,84⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,61⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_037 : Block grid 7 7 37 38 137 :=
  single grid 7 7 37 137 ⟨1310720000,⟨1282240000,1291480000⟩,⟨224020000,271520000⟩,⟨160035000,167391000⟩,⟨70749000,80784000⟩,⟨179238000,183441000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_037Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_038Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩,⟨⟨77,80⟩,true,0⟩,⟨⟨80,81⟩,true,0⟩,⟨⟨81,83⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩,⟨⟨76,81⟩,true,0⟩,⟨⟨81,87⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,62⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_038 : Block grid 7 7 38 39 136 :=
  single grid 7 7 38 136 ⟨1310720000,⟨1291360000,1298840000⟩,⟨176320000,224140000⟩,⟨162789000,169872000⟩,⟨72993000,82977000⟩,⟨178233000,182559000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_038Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_039Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩,⟨⟨76,79⟩,true,0⟩,⟨⟨79,80⟩,true,0⟩,⟨⟨80,82⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩,⟨⟨80,86⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,63⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_039 : Block grid 7 7 39 40 134 :=
  single grid 7 7 39 134 ⟨1310720000,⟨1298720000,1304460000⟩,⟨128400000,176440000⟩,⟨165447000,172251000⟩,⟨75228000,85158000⟩,⟨177201000,181650000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_039Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_040Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩,⟨⟨79,85⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,64⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_040 : Block grid 7 7 40 41 133 :=
  single grid 7 7 40 133 ⟨1310720000,⟨1304340000,1308300000⟩,⟨80300000,128520000⟩,⟨168003000,174525000⟩,⟨77451000,87324000⟩,⟨176145000,180714000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_040Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_041Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩,⟨⟨78,79⟩,true,0⟩,⟨⟨79,80⟩,true,0⟩,⟨⟨80,81⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩,⟨⟨79,82⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,65⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_041 : Block grid 7 7 41 42 134 :=
  single grid 7 7 41 134 ⟨1310720000,⟨1308180000,1310380000⟩,⟨32100000,80420000⟩,⟨170457000,176694000⟩,⟨79662000,89481000⟩,⟨175059000,179748000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_041Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_042Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,77⟩,true,0⟩,⟨⟨77,78⟩,true,0⟩,⟨⟨78,80⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩,⟨⟨81,84⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,66⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_042 : Block grid 7 7 42 43 133 :=
  single grid 7 7 42 133 ⟨1310720000,⟨1310260000,1310720000⟩,⟨-16140000,32220000⟩,⟨172809000,178758000⟩,⟨81864000,91623000⟩,⟨173949000,178758000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_042Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_043Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨64,67⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩,⟨⟨74,76⟩,true,0⟩,⟨⟨76,77⟩,true,0⟩,⟨⟨77,79⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩,⟨⟨80,83⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,67⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_043 : Block grid 7 7 43 44 132 :=
  single grid 7 7 43 132 ⟨1310720000,⟨1309080000,1310680000⟩,⟨-64360000,-16020000⟩,⟨175059000,180714000⟩,⟨84051000,93750000⟩,⟨172809000,177738000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_043Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_044Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨70,73⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨73,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩,⟨⟨79,82⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨59,68⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_044 : Block grid 7 7 44 45 132 :=
  single grid 7 7 44 132 ⟨1310720000,⟨1305820000,1309200000⟩,⟨-112500000,-64240000⟩,⟨177201000,182559000⟩,⟨86226000,95865000⟩,⟨171648000,176694000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_044Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_045Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨62,65⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨69,72⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨72,74⟩,true,0⟩,⟨⟨74,77⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_045 : Block grid 7 7 45 46 131 :=
  single grid 7 7 45 131 ⟨1310720000,⟨1300800000,1305940000⟩,⟨-160500000,-112380000⟩,⟨179238000,184296000⟩,⟨88386000,97962000⟩,⟨170457000,175623000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_045Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_046Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨68,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨71,73⟩,true,0⟩,⟨⟨73,76⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨77,80⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_046 : Block grid 7 7 46 47 130 :=
  single grid 7 7 46 130 ⟨1310720000,⟨1294000000,1300920000⟩,⟨-208260000,-160380000⟩,⟨181167000,185922000⟩,⟨90534000,100047000⟩,⟨169242000,174525000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_046Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_047Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩,⟨⟨67,70⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,72⟩,true,0⟩,⟨⟨72,75⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩,⟨⟨77,79⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_047 : Block grid 7 7 47 48 129 :=
  single grid 7 7 47 129 ⟨1310720000,⟨1285460000,1294120000⟩,⟨-255760000,-208140000⟩,⟨182985000,187434000⟩,⟨92670000,102117000⟩,⟨168003000,173400000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_047Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_048Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨64,66⟩,true,0⟩,⟨⟨66,69⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,71⟩,true,0⟩,⟨⟨71,72⟩,true,0⟩,⟨⟨72,74⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨76,78⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_048 : Block grid 7 7 48 49 128 :=
  single grid 7 7 48 128 ⟨1310720000,⟨1275180000,1285580000⟩,⟨-302900000,-255640000⟩,⟨184695000,188835000⟩,⟨94791000,104172000⟩,⟨166737000,172251000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_048Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_049Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨65,68⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨68,70⟩,true,0⟩,⟨⟨71,73⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_049 : Block grid 7 7 49 50 126 :=
  single grid 7 7 49 126 ⟨1310720000,⟨1263180000,1275300000⟩,⟨-349640000,-302780000⟩,⟨186291000,190122000⟩,⟨96897000,106209000⟩,⟨165447000,171075000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_049Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_050Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩,⟨⟨64,67⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,69⟩,true,0⟩,⟨⟨70,72⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_050 : Block grid 7 7 50 51 124 :=
  single grid 7 7 50 124 ⟨1310720000,⟨1249440000,1263300000⟩,⟨-395900000,-349520000⟩,⟨187779000,191295000⟩,⟨98988000,108231000⟩,⟨164130000,169872000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_050Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_051Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩,⟨⟨63,66⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨70,71⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_051 : Block grid 7 7 51 52 123 :=
  single grid 7 7 51 123 ⟨1310720000,⟨1234040000,1249560000⟩,⟨-441620000,-395780000⟩,⟨189150000,192354000⟩,⟨101067000,110238000⟩,⟨162789000,168645000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_051Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_052Parts : List Piece :=
  [⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,65⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩],[⟨⟨0,79⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_052 : Block grid 7 7 52 53 121 :=
  single grid 7 7 52 121 ⟨1310720000,⟨1216940000,1234160000⟩,⟨-486740000,-441500000⟩,⟨190410000,193293000⟩,⟨103128000,112227000⟩,⟨161424000,167391000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_052Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_053Parts : List Piece :=
  [⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩],[⟨⟨0,78⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_053 : Block grid 7 7 53 54 120 :=
  single grid 7 7 53 120 ⟨1310720000,⟨1198200000,1217060000⟩,⟨-531200000,-486620000⟩,⟨191553000,194118000⟩,⟨105174000,114201000⟩,⟨160035000,166113000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_053Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_054Parts : List Piece :=
  [⟨8790016,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩,⟨⟨64,67⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩],[⟨⟨0,78⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_054 : Block grid 7 7 54 55 119 :=
  single grid 7 7 54 119 ⟨1310720000,⟨1177840000,1198320000⟩,⟨-574960000,-531080000⟩,⟨192582000,194826000⟩,⟨107205000,116157000⟩,⟨158622000,164808000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_054Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_055Parts : List Piece :=
  [⟨8790016,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨63,66⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩],[⟨⟨0,69⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩],[⟨⟨0,77⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_055 : Block grid 7 7 55 56 117 :=
  single grid 7 7 55 117 ⟨1310720000,⟨1155880000,1177960000⟩,⟨-617920000,-574840000⟩,⟨193494000,195417000⟩,⟨109218000,118095000⟩,⟨157185000,163482000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_055Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_056Parts : List Piece :=
  [⟨8790016,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩],[⟨⟨0,68⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩],[⟨⟨0,76⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_056 : Block grid 7 7 56 57 115 :=
  single grid 7 7 56 115 ⟨1310720000,⟨1132360000,1156000000⟩,⟨-660040000,-617800000⟩,⟨194289000,195891000⟩,⟨111216000,120015000⟩,⟨155724000,162129000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_056Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_057Parts : List Piece :=
  [⟨8790016,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩,⟨⟨46,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩],[⟨⟨0,67⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_057 : Block grid 7 7 57 58 113 :=
  single grid 7 7 57 113 ⟨1310720000,⟨1107300000,1132480000⟩,⟨-701280000,-659920000⟩,⟨194967000,196245000⟩,⟨113199000,121917000⟩,⟨154239000,160752000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_057Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_058Parts : List Piece :=
  [⟨4395008,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩],[⟨⟨0,66⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_058 : Block grid 7 7 58 59 111 :=
  single grid 7 7 58 111 ⟨1310720000,⟨1080740000,1107420000⟩,⟨-741560000,-701160000⟩,⟨195528000,196482000⟩,⟨115161000,123798000⟩,⟨152733000,159351000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_058Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_059Parts : List Piece :=
  [⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_059 : Block grid 7 7 59 60 108 :=
  single grid 7 7 59 108 ⟨1310720000,⟨1052720000,1080860000⟩,⟨-780840000,-741440000⟩,⟨195972000,196602000⟩,⟨117108000,125664000⟩,⟨151200000,157926000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_059Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_060Parts : List Piece :=
  [⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_060 : Block grid 7 7 60 61 106 :=
  single grid 7 7 60 106 ⟨1310720000,⟨1023260000,1052840000⟩,⟨-819060000,-780720000⟩,⟨196299000,196608000⟩,⟨119037000,127512000⟩,⟨149649000,156474000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_060Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_061Parts : List Piece :=
  [⟨4395008,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,59⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩],[⟨⟨0,63⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_061 : Block grid 7 7 61 62 105 :=
  single grid 7 7 61 105 ⟨1310720000,⟨992420000,1023380000⟩,⟨-856180000,-818940000⟩,⟨196464000,196608000⟩,⟨120948000,129339000⟩,⟨148071000,155004000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_061Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_062Parts : List Piece :=
  [⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_062 : Block grid 7 7 62 63 101 :=
  single grid 7 7 62 101 ⟨1310720000,⟨960240000,992540000⟩,⟨-892120000,-856060000⟩,⟨196227000,196608000⟩,⟨122841000,131145000⟩,⟨146475000,153507000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_062Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_063Parts : List Piece :=
  [⟨4395008,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨49,50⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,56⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩],[⟨⟨0,61⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_063 : Block grid 7 7 63 64 101 :=
  single grid 7 7 63 101 ⟨1310720000,⟨926740000,960360000⟩,⟨-926860000,-892000000⟩,⟨195873000,196581000⟩,⟨124716000,132933000⟩,⟨144855000,151989000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_063Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_0 : Block grid 7 7 32 34 276 :=
  SexticBands.join (i:=32) (j:=33) (k:=34) (u:=138) (v:=138) r007_007_032 r007_007_033
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_1 : Block grid 7 7 34 36 273 :=
  SexticBands.join (i:=34) (j:=35) (k:=36) (u:=136) (v:=137) r007_007_034 r007_007_035
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_2 : Block grid 7 7 36 38 274 :=
  SexticBands.join (i:=36) (j:=37) (k:=38) (u:=137) (v:=137) r007_007_036 r007_007_037
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_3 : Block grid 7 7 38 40 270 :=
  SexticBands.join (i:=38) (j:=39) (k:=40) (u:=136) (v:=134) r007_007_038 r007_007_039
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_4 : Block grid 7 7 40 42 267 :=
  SexticBands.join (i:=40) (j:=41) (k:=42) (u:=133) (v:=134) r007_007_040 r007_007_041
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_5 : Block grid 7 7 42 44 265 :=
  SexticBands.join (i:=42) (j:=43) (k:=44) (u:=133) (v:=132) r007_007_042 r007_007_043
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_6 : Block grid 7 7 44 46 263 :=
  SexticBands.join (i:=44) (j:=45) (k:=46) (u:=132) (v:=131) r007_007_044 r007_007_045
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_7 : Block grid 7 7 46 48 259 :=
  SexticBands.join (i:=46) (j:=47) (k:=48) (u:=130) (v:=129) r007_007_046 r007_007_047
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_8 : Block grid 7 7 48 50 254 :=
  SexticBands.join (i:=48) (j:=49) (k:=50) (u:=128) (v:=126) r007_007_048 r007_007_049
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_9 : Block grid 7 7 50 52 247 :=
  SexticBands.join (i:=50) (j:=51) (k:=52) (u:=124) (v:=123) r007_007_050 r007_007_051
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_10 : Block grid 7 7 52 54 241 :=
  SexticBands.join (i:=52) (j:=53) (k:=54) (u:=121) (v:=120) r007_007_052 r007_007_053
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_11 : Block grid 7 7 54 56 236 :=
  SexticBands.join (i:=54) (j:=55) (k:=56) (u:=119) (v:=117) r007_007_054 r007_007_055
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_12 : Block grid 7 7 56 58 228 :=
  SexticBands.join (i:=56) (j:=57) (k:=58) (u:=115) (v:=113) r007_007_056 r007_007_057
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_13 : Block grid 7 7 58 60 219 :=
  SexticBands.join (i:=58) (j:=59) (k:=60) (u:=111) (v:=108) r007_007_058 r007_007_059
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_14 : Block grid 7 7 60 62 211 :=
  SexticBands.join (i:=60) (j:=61) (k:=62) (u:=106) (v:=105) r007_007_060 r007_007_061
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_0_15 : Block grid 7 7 62 64 202 :=
  SexticBands.join (i:=62) (j:=63) (k:=64) (u:=101) (v:=101) r007_007_062 r007_007_063
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_1_0 : Block grid 7 7 32 36 549 :=
  SexticBands.join (i:=32) (j:=34) (k:=36) (u:=276) (v:=273) partA007W007R032_0_0 partA007W007R032_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_1_1 : Block grid 7 7 36 40 544 :=
  SexticBands.join (i:=36) (j:=38) (k:=40) (u:=274) (v:=270) partA007W007R032_0_2 partA007W007R032_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_1_2 : Block grid 7 7 40 44 532 :=
  SexticBands.join (i:=40) (j:=42) (k:=44) (u:=267) (v:=265) partA007W007R032_0_4 partA007W007R032_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_1_3 : Block grid 7 7 44 48 522 :=
  SexticBands.join (i:=44) (j:=46) (k:=48) (u:=263) (v:=259) partA007W007R032_0_6 partA007W007R032_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_1_4 : Block grid 7 7 48 52 501 :=
  SexticBands.join (i:=48) (j:=50) (k:=52) (u:=254) (v:=247) partA007W007R032_0_8 partA007W007R032_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_1_5 : Block grid 7 7 52 56 477 :=
  SexticBands.join (i:=52) (j:=54) (k:=56) (u:=241) (v:=236) partA007W007R032_0_10 partA007W007R032_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_1_6 : Block grid 7 7 56 60 447 :=
  SexticBands.join (i:=56) (j:=58) (k:=60) (u:=228) (v:=219) partA007W007R032_0_12 partA007W007R032_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_1_7 : Block grid 7 7 60 64 413 :=
  SexticBands.join (i:=60) (j:=62) (k:=64) (u:=211) (v:=202) partA007W007R032_0_14 partA007W007R032_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_2_0 : Block grid 7 7 32 40 1093 :=
  SexticBands.join (i:=32) (j:=36) (k:=40) (u:=549) (v:=544) partA007W007R032_1_0 partA007W007R032_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_2_1 : Block grid 7 7 40 48 1054 :=
  SexticBands.join (i:=40) (j:=44) (k:=48) (u:=532) (v:=522) partA007W007R032_1_2 partA007W007R032_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_2_2 : Block grid 7 7 48 56 978 :=
  SexticBands.join (i:=48) (j:=52) (k:=56) (u:=501) (v:=477) partA007W007R032_1_4 partA007W007R032_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_2_3 : Block grid 7 7 56 64 860 :=
  SexticBands.join (i:=56) (j:=60) (k:=64) (u:=447) (v:=413) partA007W007R032_1_6 partA007W007R032_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_3_0 : Block grid 7 7 32 48 2147 :=
  SexticBands.join (i:=32) (j:=40) (k:=48) (u:=1093) (v:=1054) partA007W007R032_2_0 partA007W007R032_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_3_1 : Block grid 7 7 48 64 1838 :=
  SexticBands.join (i:=48) (j:=56) (k:=64) (u:=978) (v:=860) partA007W007R032_2_2 partA007W007R032_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R032_4_0 : Block grid 7 7 32 64 3985 :=
  SexticBands.join (i:=32) (j:=48) (k:=64) (u:=2147) (v:=1838) partA007W007R032_3_0 partA007W007R032_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA007W007R032 : Block grid 7 7 32 64 3985 := partA007W007R032_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_000Parts : List Piece :=
  [⟨17580032,[⟨⟨70,77⟩,false,17580032⟩,⟨⟨77,84⟩,false,17580032⟩],[⟨⟨7,98⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨65,66⟩,false,26370048⟩,⟨⟨66,67⟩,false,26370048⟩],[⟨⟨5,56⟩,false,0⟩,⟨⟨56,82⟩,false,0⟩,⟨⟨82,95⟩,false,0⟩,⟨⟨95,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨5,58⟩,false,0⟩,⟨⟨58,85⟩,false,0⟩,⟨⟨85,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩,⟨⟨110,112⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨5,60⟩,false,0⟩,⟨⟨60,88⟩,false,0⟩,⟨⟨88,102⟩,false,0⟩,⟨⟨102,109⟩,false,0⟩,⟨⟨109,112⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_000 : Block grid 7 7 0 1 105 :=
  single grid 7 7 0 105 ⟨1310720000,⟨-60000,48300000⟩,⟨1309760000,1310720000⟩,⟨8433000,21678000⟩,⟨-16875000,-6021000⟩,⟨195873000,196524000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_000Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_001Parts : List Piece :=
  [⟨17580032,[⟨⟨49,56⟩,false,17580032⟩,⟨⟨62,69⟩,false,17580032⟩,⟨⟨69,76⟩,false,17580032⟩,⟨⟨76,83⟩,false,17580032⟩],[⟨⟨8,98⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,4⟩,true,0⟩,⟨⟨63,64⟩,false,26370048⟩,⟨⟨64,65⟩,false,26370048⟩,⟨⟨65,66⟩,false,26370048⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩,⟨⟨110,112⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,29⟩,false,0⟩,⟨⟨29,58⟩,false,0⟩,⟨⟨58,87⟩,false,0⟩,⟨⟨87,101⟩,false,0⟩,⟨⟨101,108⟩,false,0⟩,⟨⟨108,112⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_001 : Block grid 7 7 1 2 115 :=
  single grid 7 7 1 115 ⟨1310720000,⟨48180000,96480000⟩,⟨1307100000,1309880000⟩,⟨13251000,26466000⟩,⟨-14472000,-3609000⟩,⟨196065000,196581000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_001Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_002Parts : List Piece :=
  [⟨17580032,[⟨⟨50,57⟩,false,17580032⟩,⟨⟨57,63⟩,false,17580032⟩,⟨⟨63,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩,⟨⟨76,83⟩,false,17580032⟩],[⟨⟨9,98⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,7⟩,true,0⟩,⟨⟨62,63⟩,false,26370048⟩,⟨⟨63,64⟩,false,26370048⟩,⟨⟨64,65⟩,false,26370048⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩,⟨⟨110,112⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,29⟩,false,0⟩,⟨⟨29,58⟩,false,0⟩,⟨⟨58,87⟩,false,0⟩,⟨⟨87,101⟩,false,0⟩,⟨⟨101,108⟩,false,0⟩,⟨⟨108,112⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_002 : Block grid 7 7 2 3 118 :=
  single grid 7 7 2 118 ⟨1310720000,⟨96360000,144520000⟩,⟨1302660000,1307220000⟩,⟨18060000,31239000⟩,⟨-12063000,-1197000⟩,⟨196227000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_002Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_003Parts : List Piece :=
  [⟨17580032,[⟨⟨50,57⟩,false,17580032⟩,⟨⟨63,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩,⟨⟨76,83⟩,false,17580032⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨11,98⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,9⟩,true,0⟩,⟨⟨61,62⟩,false,26370048⟩,⟨⟨62,63⟩,false,26370048⟩,⟨⟨63,64⟩,false,26370048⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩,⟨⟨110,112⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,29⟩,false,0⟩,⟨⟨29,58⟩,false,0⟩,⟨⟨58,87⟩,false,0⟩,⟨⟨87,101⟩,false,0⟩,⟨⟨101,108⟩,false,0⟩,⟨⟨108,112⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_003 : Block grid 7 7 3 4 120 :=
  single grid 7 7 3 120 ⟨1310720000,⟨144400000,192380000⟩,⟨1296460000,1302780000⟩,⟨22860000,35994000⟩,⟨-9654000,1215000⟩,⟨196362000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_003Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_004Parts : List Piece :=
  [⟨17580032,[⟨⟨0,8⟩,true,0⟩,⟨⟨51,58⟩,false,17580032⟩,⟨⟨58,64⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨12,24⟩,false,0⟩,⟨⟨24,49⟩,false,0⟩,⟨⟨49,98⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,11⟩,true,0⟩,⟨⟨57,58⟩,false,26370048⟩,⟨⟨58,59⟩,false,26370048⟩,⟨⟨59,60⟩,false,26370048⟩,⟨⟨60,61⟩,false,26370048⟩,⟨⟨61,62⟩,false,26370048⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨106,107⟩,false,0⟩,⟨⟨107,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩,⟨⟨108,110⟩,false,0⟩,⟨⟨111,112⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩,⟨⟨86,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩,⟨⟨107,111⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_004 : Block grid 7 7 4 5 124 :=
  single grid 7 7 4 124 ⟨1310720000,⟨192260000,239960000⟩,⟨1288500000,1296580000⟩,⟨27645000,40728000⟩,⟨-7245000,3627000⟩,⟨196464000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_004Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_005Parts : List Piece :=
  [⟨17580032,[⟨⟨0,9⟩,true,0⟩,⟨⟨52,58⟩,false,17580032⟩,⟨⟨58,64⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩,⟨⟨79,83⟩,false,17580032⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,49⟩,false,0⟩,⟨⟨49,98⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,13⟩,true,0⟩,⟨⟨63,67⟩,false,21975040⟩,⟨⟨67,71⟩,false,21975040⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨103,107⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩,⟨⟨86,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_005 : Block grid 7 7 5 6 122 :=
  single grid 7 7 5 122 ⟨1310720000,⟨239840000,287240000⟩,⟨1278800000,1288620000⟩,⟨32412000,45435000⟩,⟨-4833000,6039000⟩,⟨196506000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_005Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_006Parts : List Piece :=
  [⟨17580032,[⟨⟨0,11⟩,true,0⟩,⟨⟨52,58⟩,false,17580032⟩,⟨⟨58,64⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩,⟨⟨76,82⟩,false,17580032⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,97⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,15⟩,true,0⟩,⟨⟨63,67⟩,false,21975040⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨103,107⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨107,109⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩,⟨⟨104,107⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩,⟨⟨86,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_006 : Block grid 7 7 6 7 123 :=
  single grid 7 7 6 123 ⟨1310720000,⟨287120000,334100000⟩,⟨1267360000,1278920000⟩,⟨37161000,50115000⟩,⟨-2421000,8451000⟩,⟨196416000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_006Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_007Parts : List Piece :=
  [⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨53,59⟩,false,17580032⟩,⟨⟨59,64⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,97⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,17⟩,true,0⟩,⟨⟨59,63⟩,false,21975040⟩,⟨⟨63,67⟩,false,21975040⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨107,109⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩,⟨⟨104,107⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩,⟨⟨86,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_007 : Block grid 7 7 7 8 125 :=
  single grid 7 7 7 125 ⟨1310720000,⟨333980000,380540000⟩,⟨1254220000,1267480000⟩,⟨41889000,54768000⟩,⟨-9000,10860000⟩,⟨196299000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_007Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_008Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨53,59⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,97⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,18⟩,true,0⟩,⟨⟨59,62⟩,false,21975040⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨107,109⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩,⟨⟨104,107⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,57⟩,false,0⟩,⟨⟨57,85⟩,false,0⟩,⟨⟨85,99⟩,false,0⟩,⟨⟨99,106⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_008 : Block grid 7 7 8 9 126 :=
  single grid 7 7 8 126 ⟨1310720000,⟨380420000,426440000⟩,⟨1239360000,1254340000⟩,⟨46590000,59385000⟩,⟨2403000,13269000⟩,⟨196149000,196602000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_008Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_009Parts : List Piece :=
  [⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨53,59⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,75⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,97⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,20⟩,true,0⟩,⟨⟨67,70⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨102,106⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨106,110⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,57⟩,false,0⟩,⟨⟨57,85⟩,false,0⟩,⟨⟨85,99⟩,false,0⟩,⟨⟨99,106⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_009 : Block grid 7 7 9 10 127 :=
  single grid 7 7 9 127 ⟨1310720000,⟨426320000,471780000⟩,⟨1222820000,1239480000⟩,⟨51264000,63966000⟩,⟨4815000,15675000⟩,⟨195972000,196557000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_009Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_010Parts : List Piece :=
  [⟨17580032,[⟨⟨0,18⟩,true,0⟩,⟨⟨54,60⟩,false,17580032⟩,⟨⟨65,70⟩,false,17580032⟩,⟨⟨70,75⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,96⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,21⟩,true,0⟩,⟨⟨60,63⟩,false,21975040⟩,⟨⟨63,66⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,57⟩,false,0⟩,⟨⟨57,85⟩,false,0⟩,⟨⟨85,99⟩,false,0⟩,⟨⟨99,106⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_010 : Block grid 7 7 10 11 129 :=
  single grid 7 7 10 129 ⟨1310720000,⟨471660000,516460000⟩,⟨1204640000,1222940000⟩,⟨55905000,68508000⟩,⟨7227000,18078000⟩,⟨195765000,196482000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_010Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_011Parts : List Piece :=
  [⟨17580032,[⟨⟨0,19⟩,true,0⟩,⟨⟨60,65⟩,false,17580032⟩,⟨⟨65,70⟩,false,17580032⟩,⟨⟨70,75⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,true,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,96⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,22⟩,true,0⟩,⟨⟨64,66⟩,false,21975040⟩,⟨⟨67,69⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_011 : Block grid 7 7 11 12 130 :=
  single grid 7 7 11 130 ⟨1310720000,⟨516340000,560460000⟩,⟨1184800000,1204760000⟩,⟨60516000,73011000⟩,⟨9636000,20478000⟩,⟨195528000,196380000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_011Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_012Parts : List Piece :=
  [⟨17580032,[⟨⟨0,21⟩,true,0⟩,⟨⟨56,61⟩,false,17580032⟩,⟨⟨65,70⟩,false,17580032⟩,⟨⟨70,75⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,true,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,96⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,24⟩,true,0⟩,⟨⟨66,68⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨103,107⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_012 : Block grid 7 7 12 13 130 :=
  single grid 7 7 12 130 ⟨1310720000,⟨560340000,603680000⟩,⟨1163380000,1184920000⟩,⟨65088000,77469000⟩,⟨12045000,22878000⟩,⟨195264000,196245000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_012Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_013Parts : List Piece :=
  [⟨17580032,[⟨⟨0,23⟩,true,0⟩,⟨⟨56,61⟩,false,17580032⟩,⟨⟨65,70⟩,false,17580032⟩,⟨⟨70,74⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,47⟩,false,0⟩,⟨⟨47,95⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,25⟩,true,0⟩,⟨⟨63,65⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨105,107⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_013 : Block grid 7 7 13 14 132 :=
  single grid 7 7 13 132 ⟨1310720000,⟨603560000,646100000⟩,⟨1140380000,1163500000⟩,⟨69621000,81882000⟩,⟨14454000,25272000⟩,⟨194967000,196083000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_013Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_014Parts : List Piece :=
  [⟨17580032,[⟨⟨0,24⟩,true,0⟩,⟨⟨56,61⟩,false,17580032⟩,⟨⟨61,65⟩,false,17580032⟩,⟨⟨65,69⟩,false,17580032⟩,⟨⟨69,73⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,47⟩,false,0⟩,⟨⟨47,95⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,26⟩,true,0⟩,⟨⟨66,67⟩,false,21975040⟩,⟨⟨67,68⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩,⟨⟨103,104⟩,false,0⟩,⟨⟨104,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_014 : Block grid 7 7 14 15 133 :=
  single grid 7 7 14 133 ⟨1310720000,⟨645980000,687640000⟩,⟨1115820000,1140500000⟩,⟨74112000,86244000⟩,⟨16857000,27663000⟩,⟨194643000,195891000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_014Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_015Parts : List Piece :=
  [⟨17580032,[⟨⟨0,26⟩,true,0⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨62,66⟩,false,17580032⟩,⟨⟨66,70⟩,false,17580032⟩,⟨⟨70,74⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,47⟩,false,0⟩,⟨⟨47,94⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,27⟩,true,0⟩,⟨⟨63,64⟩,false,21975040⟩,⟨⟨64,65⟩,false,21975040⟩,⟨⟨65,66⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_015 : Block grid 7 7 15 16 134 :=
  single grid 7 7 15 134 ⟨1310720000,⟨687520000,728240000⟩,⟨1089760000,1115940000⟩,⟨78558000,90552000⟩,⟨19260000,30048000⟩,⟨194289000,195669000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_015Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_016Parts : List Piece :=
  [⟨17580032,[⟨⟨0,27⟩,true,0⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨65,69⟩,false,17580032⟩,⟨⟨69,73⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,47⟩,false,0⟩,⟨⟨47,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_016 : Block grid 7 7 16 17 131 :=
  single grid 7 7 16 131 ⟨1310720000,⟨728120000,767860000⟩,⟨1062220000,1089880000⟩,⟨82959000,94809000⟩,⟨21660000,32430000⟩,⟨193905000,195417000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_016Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_017Parts : List Piece :=
  [⟨17580032,[⟨⟨0,29⟩,true,0⟩,⟨⟨60,64⟩,false,17580032⟩,⟨⟨64,68⟩,false,17580032⟩,⟨⟨68,72⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,46⟩,false,0⟩,⟨⟨46,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_017 : Block grid 7 7 17 18 131 :=
  single grid 7 7 17 131 ⟨1310720000,⟨767740000,806440000⟩,⟨1033240000,1062340000⟩,⟨87306000,99006000⟩,⟨24057000,34809000⟩,⟨193494000,195138000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_017Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_018Parts : List Piece :=
  [⟨17580032,[⟨⟨0,30⟩,true,0⟩,⟨⟨63,67⟩,false,17580032⟩,⟨⟨67,71⟩,false,17580032⟩,⟨⟨71,73⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,46⟩,false,0⟩,⟨⟨46,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_018 : Block grid 7 7 18 19 132 :=
  single grid 7 7 18 132 ⟨1310720000,⟨806320000,843940000⟩,⟨1002860000,1033360000⟩,⟨91605000,103146000⟩,⟨26448000,37179000⟩,⟨193050000,194826000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_018Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_019Parts : List Piece :=
  [⟨17580032,[⟨⟨0,32⟩,true,0⟩,⟨⟨64,66⟩,false,17580032⟩,⟨⟨66,68⟩,false,17580032⟩,⟨⟨68,70⟩,false,17580032⟩,⟨⟨70,72⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,46⟩,false,0⟩,⟨⟨46,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,55⟩,true,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_019 : Block grid 7 7 19 20 132 :=
  single grid 7 7 19 132 ⟨1310720000,⟨843820000,880280000⟩,⟨971100000,1002980000⟩,⟨95847000,107223000⟩,⟨28839000,39546000⟩,⟨192582000,194487000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_019Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_020Parts : List Piece :=
  [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨63,65⟩,false,17580032⟩,⟨⟨65,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩,⟨⟨69,71⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,46⟩,false,0⟩,⟨⟨46,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_020 : Block grid 7 7 20 21 132 :=
  single grid 7 7 20 132 ⟨1310720000,⟨880160000,915420000⟩,⟨938060000,971220000⟩,⟨100029000,111234000⟩,⟨31221000,41907000⟩,⟨192081000,194118000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_020Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_021Parts : List Piece :=
  [⟨17580032,[⟨⟨0,34⟩,true,0⟩,⟨⟨61,63⟩,false,17580032⟩,⟨⟨63,65⟩,false,17580032⟩,⟨⟨65,67⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,45⟩,true,0⟩,⟨⟨45,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_021 : Block grid 7 7 21 22 133 :=
  single grid 7 7 21 133 ⟨1310720000,⟨915300000,949340000⟩,⟨903720000,938180000⟩,⟨104154000,115179000⟩,⟨33603000,44262000⟩,⟨191553000,193722000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_021Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_022Parts : List Piece :=
  [⟨17580032,[⟨⟨0,36⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨65,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,45⟩,true,0⟩,⟨⟨45,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_022 : Block grid 7 7 22 23 134 :=
  single grid 7 7 22 134 ⟨1310720000,⟨949220000,981960000⟩,⟨868180000,903840000⟩,⟨108213000,119055000⟩,⟨35976000,46608000⟩,⟨190995000,193293000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_022Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_023Parts : List Piece :=
  [⟨17580032,[⟨⟨0,37⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨65,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,45⟩,true,0⟩,⟨⟨45,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_023 : Block grid 7 7 23 24 135 :=
  single grid 7 7 23 135 ⟨1310720000,⟨981840000,1013260000⟩,⟨831440000,868300000⟩,⟨112209000,122859000⟩,⟨38346000,48948000⟩,⟨190410000,192837000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_023Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_024Parts : List Piece :=
  [⟨17580032,[⟨⟨0,38⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,44⟩,true,0⟩,⟨⟨44,89⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_024 : Block grid 7 7 24 25 135 :=
  single grid 7 7 24 135 ⟨1310720000,⟨1013140000,1043160000⟩,⟨793580000,831560000⟩,⟨116139000,126591000⟩,⟨40710000,51282000⟩,⟨189795000,192354000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_024Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_025Parts : List Piece :=
  [⟨17580032,[⟨⟨0,39⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,44⟩,true,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨94,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_025 : Block grid 7 7 25 26 134 :=
  single grid 7 7 25 134 ⟨1310720000,⟨1043040000,1071680000⟩,⟨754660000,793700000⟩,⟨119997000,130245000⟩,⟨43068000,53607000⟩,⟨189150000,191838000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_025Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_026Parts : List Piece :=
  [⟨17580032,[⟨⟨0,41⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,44⟩,true,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_026 : Block grid 7 7 26 27 137 :=
  single grid 7 7 26 137 ⟨1310720000,⟨1071560000,1098720000⟩,⟨714700000,754780000⟩,⟨123780000,133818000⟩,⟨45417000,55923000⟩,⟨188478000,191295000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_026Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_027Parts : List Piece :=
  [⟨17580032,[⟨⟨0,42⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,43⟩,true,0⟩,⟨⟨43,87⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,true,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_027 : Block grid 7 7 27 28 137 :=
  single grid 7 7 27 137 ⟨1310720000,⟨1098600000,1124300000⟩,⟨673780000,714820000⟩,⟨127494000,137313000⟩,⟨47760000,58233000⟩,⟨187779000,190722000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_027Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_028Parts : List Piece :=
  [⟨17580032,[⟨⟨0,43⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,true,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_028 : Block grid 7 7 28 29 137 :=
  single grid 7 7 28 137 ⟨1310720000,⟨1124180000,1148340000⟩,⟨631940000,673900000⟩,⟨131127000,140727000⟩,⟨50097000,60534000⟩,⟨187050000,190122000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_028Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_029Parts : List Piece :=
  [⟨17580032,[⟨⟨0,44⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,true,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_029 : Block grid 7 7 29 30 137 :=
  single grid 7 7 29 137 ⟨1310720000,⟨1148220000,1170820000⟩,⟨589240000,632060000⟩,⟨134682000,144054000⟩,⟨52428000,62823000⟩,⟨186291000,189495000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_029Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_030Parts : List Piece :=
  [⟨17580032,[⟨⟨0,45⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,true,0⟩,⟨⟨76,89⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_030 : Block grid 7 7 30 31 137 :=
  single grid 7 7 30 137 ⟨1310720000,⟨1170700000,1191720000⟩,⟨545760000,589360000⟩,⟨138156000,147294000⟩,⟨54750000,65106000⟩,⟨185508000,188835000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_030Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r007_007_031Parts : List Piece :=
  [⟨17580032,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,84⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,88⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r007_007_031 : Block grid 7 7 31 32 138 :=
  single grid 7 7 31 138 ⟨1310720000,⟨1191600000,1211000000⟩,⟨501520000,545880000⟩,⟨141549000,150447000⟩,⟨57063000,67377000⟩,⟨184695000,188151000⟩,⟨0,0⟩⟩
    (by rfl) r007_007_031Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_0 : Block grid 7 7 0 2 220 :=
  SexticBands.join (i:=0) (j:=1) (k:=2) (u:=105) (v:=115) r007_007_000 r007_007_001
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_1 : Block grid 7 7 2 4 238 :=
  SexticBands.join (i:=2) (j:=3) (k:=4) (u:=118) (v:=120) r007_007_002 r007_007_003
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_2 : Block grid 7 7 4 6 246 :=
  SexticBands.join (i:=4) (j:=5) (k:=6) (u:=124) (v:=122) r007_007_004 r007_007_005
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_3 : Block grid 7 7 6 8 248 :=
  SexticBands.join (i:=6) (j:=7) (k:=8) (u:=123) (v:=125) r007_007_006 r007_007_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_4 : Block grid 7 7 8 10 253 :=
  SexticBands.join (i:=8) (j:=9) (k:=10) (u:=126) (v:=127) r007_007_008 r007_007_009
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_5 : Block grid 7 7 10 12 259 :=
  SexticBands.join (i:=10) (j:=11) (k:=12) (u:=129) (v:=130) r007_007_010 r007_007_011
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_6 : Block grid 7 7 12 14 262 :=
  SexticBands.join (i:=12) (j:=13) (k:=14) (u:=130) (v:=132) r007_007_012 r007_007_013
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_7 : Block grid 7 7 14 16 267 :=
  SexticBands.join (i:=14) (j:=15) (k:=16) (u:=133) (v:=134) r007_007_014 r007_007_015
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_8 : Block grid 7 7 16 18 262 :=
  SexticBands.join (i:=16) (j:=17) (k:=18) (u:=131) (v:=131) r007_007_016 r007_007_017
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_9 : Block grid 7 7 18 20 264 :=
  SexticBands.join (i:=18) (j:=19) (k:=20) (u:=132) (v:=132) r007_007_018 r007_007_019
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_10 : Block grid 7 7 20 22 265 :=
  SexticBands.join (i:=20) (j:=21) (k:=22) (u:=132) (v:=133) r007_007_020 r007_007_021
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_11 : Block grid 7 7 22 24 269 :=
  SexticBands.join (i:=22) (j:=23) (k:=24) (u:=134) (v:=135) r007_007_022 r007_007_023
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_12 : Block grid 7 7 24 26 269 :=
  SexticBands.join (i:=24) (j:=25) (k:=26) (u:=135) (v:=134) r007_007_024 r007_007_025
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_13 : Block grid 7 7 26 28 274 :=
  SexticBands.join (i:=26) (j:=27) (k:=28) (u:=137) (v:=137) r007_007_026 r007_007_027
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_14 : Block grid 7 7 28 30 274 :=
  SexticBands.join (i:=28) (j:=29) (k:=30) (u:=137) (v:=137) r007_007_028 r007_007_029
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_0_15 : Block grid 7 7 30 32 275 :=
  SexticBands.join (i:=30) (j:=31) (k:=32) (u:=137) (v:=138) r007_007_030 r007_007_031
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_1_0 : Block grid 7 7 0 4 458 :=
  SexticBands.join (i:=0) (j:=2) (k:=4) (u:=220) (v:=238) partA007W007R000_0_0 partA007W007R000_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_1_1 : Block grid 7 7 4 8 494 :=
  SexticBands.join (i:=4) (j:=6) (k:=8) (u:=246) (v:=248) partA007W007R000_0_2 partA007W007R000_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_1_2 : Block grid 7 7 8 12 512 :=
  SexticBands.join (i:=8) (j:=10) (k:=12) (u:=253) (v:=259) partA007W007R000_0_4 partA007W007R000_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_1_3 : Block grid 7 7 12 16 529 :=
  SexticBands.join (i:=12) (j:=14) (k:=16) (u:=262) (v:=267) partA007W007R000_0_6 partA007W007R000_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_1_4 : Block grid 7 7 16 20 526 :=
  SexticBands.join (i:=16) (j:=18) (k:=20) (u:=262) (v:=264) partA007W007R000_0_8 partA007W007R000_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_1_5 : Block grid 7 7 20 24 534 :=
  SexticBands.join (i:=20) (j:=22) (k:=24) (u:=265) (v:=269) partA007W007R000_0_10 partA007W007R000_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_1_6 : Block grid 7 7 24 28 543 :=
  SexticBands.join (i:=24) (j:=26) (k:=28) (u:=269) (v:=274) partA007W007R000_0_12 partA007W007R000_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_1_7 : Block grid 7 7 28 32 549 :=
  SexticBands.join (i:=28) (j:=30) (k:=32) (u:=274) (v:=275) partA007W007R000_0_14 partA007W007R000_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_2_0 : Block grid 7 7 0 8 952 :=
  SexticBands.join (i:=0) (j:=4) (k:=8) (u:=458) (v:=494) partA007W007R000_1_0 partA007W007R000_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_2_1 : Block grid 7 7 8 16 1041 :=
  SexticBands.join (i:=8) (j:=12) (k:=16) (u:=512) (v:=529) partA007W007R000_1_2 partA007W007R000_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_2_2 : Block grid 7 7 16 24 1060 :=
  SexticBands.join (i:=16) (j:=20) (k:=24) (u:=526) (v:=534) partA007W007R000_1_4 partA007W007R000_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_2_3 : Block grid 7 7 24 32 1092 :=
  SexticBands.join (i:=24) (j:=28) (k:=32) (u:=543) (v:=549) partA007W007R000_1_6 partA007W007R000_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_3_0 : Block grid 7 7 0 16 1993 :=
  SexticBands.join (i:=0) (j:=8) (k:=16) (u:=952) (v:=1041) partA007W007R000_2_0 partA007W007R000_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_3_1 : Block grid 7 7 16 32 2152 :=
  SexticBands.join (i:=16) (j:=24) (k:=32) (u:=1060) (v:=1092) partA007W007R000_2_2 partA007W007R000_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA007W007R000_4_0 : Block grid 7 7 0 32 4145 :=
  SexticBands.join (i:=0) (j:=16) (k:=32) (u:=1993) (v:=2152) partA007W007R000_3_0 partA007W007R000_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA007W007R000 : Block grid 7 7 0 32 4145 := partA007W007R000_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_0_0 : Block grid 7 7 0 64 8130 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4145) (v:=3985) blockA007W007R000 blockA007W007R032
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_0_1 : Block grid 7 7 64 128 4240 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=1631) (v:=2609) blockA007W007R064 blockA007W007R096
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_0_2 : Block grid 7 7 128 192 3422 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=2959) (v:=463) blockA007W007R128 blockA007W007R160
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_0_3 : Block grid 7 7 192 256 0 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=0) blockA007W007R192 blockA007W007R224
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_0_4 : Block grid 7 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA007W007R256 blockA007W007R288
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_0_5 : Block grid 7 7 320 384 3149 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=440) (v:=2709) blockA007W007R320 blockA007W007R352
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_0_6 : Block grid 7 7 384 448 3388 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=1965) (v:=1423) blockA007W007R384 blockA007W007R416
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_0_7 : Block grid 7 7 448 512 8128 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4038) (v:=4090) blockA007W007R448 blockA007W007R480
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_1_0 : Block grid 7 7 0 128 12370 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=8130) (v:=4240) Leaf007W007Join_0_0 Leaf007W007Join_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_1_1 : Block grid 7 7 128 256 3422 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3422) (v:=0) Leaf007W007Join_0_2 Leaf007W007Join_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_1_2 : Block grid 7 7 256 384 3149 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=3149) Leaf007W007Join_0_4 Leaf007W007Join_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_1_3 : Block grid 7 7 384 512 11516 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=3388) (v:=8128) Leaf007W007Join_0_6 Leaf007W007Join_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_2_0 : Block grid 7 7 0 256 15792 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=12370) (v:=3422) Leaf007W007Join_1_0 Leaf007W007Join_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_2_1 : Block grid 7 7 256 512 14665 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=3149) (v:=11516) Leaf007W007Join_1_2 Leaf007W007Join_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf007W007Join_3_0 : Block grid 7 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=15792) (v:=14665) Leaf007W007Join_2_0 Leaf007W007Join_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem leaf007_007 : Covered grid 30457 7 7 :=
  .leaf 7 7 30457 (by decide) (by decide) Leaf007W007Join_3_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph0_0 : Covered grid 30457 0 14 :=
  .join 0 7 7 leaf000_007 leaf007_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph0_1 : Covered grid 30457 14 14 :=
  .join 14 7 7 leaf014_007 leaf021_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph0_2 : Covered grid 30457 28 15 :=
  .join 28 7 8 leaf028_007 leaf035_008
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph0_3 : Covered grid 30457 43 14 :=
  .join 43 7 7 leaf043_007 leaf050_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph0_4 : Covered grid 30457 57 7 :=
  .join 57 3 4 leaf057_003 leaf060_004
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph0_5 : Covered grid 30457 64 14 :=
  .join 64 7 7 leaf064_007 leaf071_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph1_0 : Covered grid 30457 0 28 :=
  .join 0 14 14 ph0_0 ph0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph1_1 : Covered grid 30457 28 29 :=
  .join 28 15 14 ph0_2 ph0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph1_2 : Covered grid 30457 57 21 :=
  .join 57 7 14 ph0_4 ph0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph2_0 : Covered grid 30457 0 57 :=
  .join 0 28 29 ph1_0 ph1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph2_1 : Covered grid 30457 57 29 :=
  .join 57 21 8 ph1_2 leaf078_008
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem ph3_0 : Covered grid 30457 0 86 :=
  .join 0 57 29 ph2_0 ph2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem cover : Covered grid 30457 0 86 := ph3_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
