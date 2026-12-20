import Conjectures.Erdos.P114.M2854
import Conjectures.Erdos.P114.M2984
import Conjectures.Erdos.P114.M2986
import Conjectures.Erdos.P114.M2989
import Conjectures.Erdos.P114.M2993
import Conjectures.Erdos.P114.M2995
import Conjectures.Erdos.P114.M2997
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_032Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,78⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,50⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩,⟨⟨79,82⟩,false,0⟩,⟨⟨82,83⟩,true,0⟩,⟨⟨83,84⟩,false,0⟩,⟨⟨84,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩,⟨⟨76,81⟩,true,0⟩,⟨⟨81,84⟩,true,0⟩,⟨⟨84,87⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,true,0⟩,⟨⟨84,87⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,62⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩,⟨⟨73,85⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_032 : Block grid 35 8 32 33 137 :=
  single grid 35 8 32 137 ⟨1310720000,⟨1210880000,1228640000⟩,⟨456600000,501640000⟩,⟨165447000,172827000⟩,⟨25254000,37179000⟩,⟨193050000,194985000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_032Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_033Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,77⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,51⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩,⟨⟨81,82⟩,true,0⟩,⟨⟨82,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩,⟨⟨80,83⟩,true,0⟩,⟨⟨83,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,83⟩,true,0⟩,⟨⟨83,86⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,63⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_033 : Block grid 35 8 33 34 137 :=
  single grid 35 8 33 137 ⟨1310720000,⟨1228520000,1244620000⟩,⟨411080000,456720000⟩,⟨168003000,175077000⟩,⟨27645000,39546000⟩,⟨192582000,194661000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_033Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_034Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,76⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩,⟨⟨77,80⟩,true,0⟩,⟨⟨81,83⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,64⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_034 : Block grid 35 8 34 35 133 :=
  single grid 35 8 34 133 ⟨1310720000,⟨1244500000,1258900000⟩,⟨365000000,411200000⟩,⟨170457000,177219000⟩,⟨30030000,41907000⟩,⟨192081000,194307000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_034Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_035Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,75⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩,⟨⟨76,79⟩,true,0⟩,⟨⟨79,80⟩,true,0⟩,⟨⟨80,82⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩,⟨⟨76,81⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,65⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_035 : Block grid 35 8 35 36 134 :=
  single grid 35 8 35 134 ⟨1310720000,⟨1258780000,1271480000⟩,⟨318400000,365120000⟩,⟨172809000,179256000⟩,⟨32412000,44262000⟩,⟨191553000,193923000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_035Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_036Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,74⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩,⟨⟨78,79⟩,true,0⟩,⟨⟨79,81⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,66⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_036 : Block grid 35 8 36 37 134 :=
  single grid 35 8 36 134 ⟨1310720000,⟨1271360000,1282360000⟩,⟨271400000,318520000⟩,⟨175059000,181185000⟩,⟨34791000,46608000⟩,⟨190995000,193512000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_036Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_037Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,77⟩,true,0⟩,⟨⟨77,78⟩,true,0⟩,⟨⟨78,80⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,67⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_037 : Block grid 35 8 37 38 133 :=
  single grid 35 8 37 133 ⟨1310720000,⟨1282240000,1291480000⟩,⟨224020000,271520000⟩,⟨177201000,183003000⟩,⟨37161000,48948000⟩,⟨190410000,193068000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_037Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_038Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨68,70⟩,true,0⟩,⟨⟨71,73⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩,⟨⟨74,76⟩,true,0⟩,⟨⟨77,79⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,68⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_038 : Block grid 35 8 38 39 132 :=
  single grid 35 8 38 132 ⟨1310720000,⟨1291360000,1298840000⟩,⟨176320000,224140000⟩,⟨179238000,184713000⟩,⟨39528000,51282000⟩,⟨189795000,192600000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_038Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_039Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,69⟩,true,0⟩,⟨⟨69,72⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨73,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,69⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_039 : Block grid 35 8 39 40 132 :=
  single grid 35 8 39 132 ⟨1310720000,⟨1298720000,1304460000⟩,⟨128400000,176440000⟩,⟨181167000,186309000⟩,⟨41889000,53607000⟩,⟨189150000,192099000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_039Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_040Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,69⟩,true,0⟩,⟨⟨70,71⟩,true,0⟩,⟨⟨71,72⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨73,75⟩,true,0⟩,⟨⟨75,76⟩,true,0⟩,⟨⟨76,77⟩,true,0⟩,⟨⟨77,78⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,58⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,70⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_040 : Block grid 35 8 40 41 133 :=
  single grid 35 8 40 133 ⟨1310720000,⟨1304340000,1308300000⟩,⟨80300000,128520000⟩,⟨182985000,187797000⟩,⟨44244000,55923000⟩,⟨188478000,191571000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_040Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_041Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨68,69⟩,true,0⟩,⟨⟨69,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨72,74⟩,true,0⟩,⟨⟨74,75⟩,true,0⟩,⟨⟨75,77⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,59⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨75,81⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,71⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_041 : Block grid 35 8 41 42 132 :=
  single grid 35 8 41 132 ⟨1310720000,⟨1308180000,1310380000⟩,⟨32100000,80420000⟩,⟨184695000,189168000⟩,⟨46590000,58233000⟩,⟨187779000,191013000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_041Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_042Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩,⟨⟨67,70⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨71,73⟩,true,0⟩,⟨⟨73,76⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,60⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,72⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_042 : Block grid 35 8 42 43 130 :=
  single grid 35 8 42 130 ⟨1310720000,⟨1310260000,1310720000⟩,⟨-16140000,32220000⟩,⟨186291000,190428000⟩,⟨48930000,60534000⟩,⟨187050000,190428000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_042Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_043Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨62,65⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨66,69⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,61⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,73⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_043 : Block grid 35 8 43 44 130 :=
  single grid 35 8 43 130 ⟨1310720000,⟨1309080000,1310680000⟩,⟨-64360000,-16020000⟩,⟨187779000,191571000⟩,⟨51264000,62823000⟩,⟨186291000,189813000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_043Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_044Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨65,68⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_044 : Block grid 35 8 44 45 128 :=
  single grid 35 8 44 128 ⟨1310720000,⟨1305820000,1309200000⟩,⟨-112500000,-64240000⟩,⟨189150000,192600000⟩,⟨53589000,65106000⟩,⟨185508000,189168000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_044Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_045Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,67⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_045 : Block grid 35 8 45 46 126 :=
  single grid 35 8 45 126 ⟨1310720000,⟨1300800000,1305940000⟩,⟨-160500000,-112380000⟩,⟨190410000,193512000⟩,⟨55905000,67377000⟩,⟨184695000,188496000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_045Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_046Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,66⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,76⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_046 : Block grid 35 8 46 47 124 :=
  single grid 35 8 46 124 ⟨1310720000,⟨1294000000,1300920000⟩,⟨-208260000,-160380000⟩,⟨191553000,194307000⟩,⟨58215000,69639000⟩,⟨183855000,187797000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_046Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_047Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,65⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨68,71⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩],[⟨⟨0,82⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_047 : Block grid 35 8 47 48 124 :=
  single grid 35 8 47 124 ⟨1310720000,⟨1285460000,1294120000⟩,⟨-255760000,-208140000⟩,⟨192582000,194985000⟩,⟨60516000,71889000⟩,⟨182985000,187068000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_047Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_048Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,67⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨67,70⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩],[⟨⟨0,81⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_048 : Block grid 35 8 48 49 123 :=
  single grid 35 8 48 123 ⟨1310720000,⟨1275180000,1285580000⟩,⟨-302900000,-255640000⟩,⟨193494000,195546000⟩,⟨62805000,74130000⟩,⟨182091000,186309000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_048Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_049Parts : List Piece :=
  [⟨4395008,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,66⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨66,69⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩],[⟨⟨0,73⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩],[⟨⟨0,81⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_049 : Block grid 35 8 49 50 121 :=
  single grid 35 8 49 121 ⟨1310720000,⟨1263180000,1275300000⟩,⟨-349640000,-302780000⟩,⟨194289000,195990000⟩,⟨65088000,76359000⟩,⟨181167000,185526000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_049Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_050Parts : List Piece :=
  [⟨4395008,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,65⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨65,68⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩],[⟨⟨0,72⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,81⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_050 : Block grid 35 8 50 51 120 :=
  single grid 35 8 50 120 ⟨1310720000,⟨1249440000,1263300000⟩,⟨-395900000,-349520000⟩,⟨194967000,196317000⟩,⟨67359000,78576000⟩,⟨180216000,184713000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_050Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_051Parts : List Piece :=
  [⟨4395008,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩],[⟨⟨0,72⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,80⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_051 : Block grid 35 8 51 52 117 :=
  single grid 35 8 51 117 ⟨1310720000,⟨1234040000,1249560000⟩,⟨-441620000,-395780000⟩,⟨195528000,196524000⟩,⟨69621000,80784000⟩,⟨179238000,183873000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_051Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_052Parts : List Piece :=
  [⟨4395008,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,66⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩],[⟨⟨0,71⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_052 : Block grid 35 8 52 53 116 :=
  single grid 35 8 52 116 ⟨1310720000,⟨1216940000,1234160000⟩,⟨-486740000,-441500000⟩,⟨195972000,196608000⟩,⟨71871000,82977000⟩,⟨178233000,183003000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_052Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_053Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_053 : Block grid 35 8 53 54 113 :=
  single grid 35 8 53 113 ⟨1310720000,⟨1198200000,1217060000⟩,⟨-531200000,-486620000⟩,⟨196299000,196608000⟩,⟨74112000,85158000⟩,⟨177201000,182109000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_053Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_054Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_054 : Block grid 35 8 54 55 112 :=
  single grid 35 8 54 112 ⟨1310720000,⟨1177840000,1198320000⟩,⟨-574960000,-531080000⟩,⟨196416000,196608000⟩,⟨76341000,87324000⟩,⟨176145000,181185000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_054Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_055Parts : List Piece :=
  [⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_055 : Block grid 35 8 55 56 110 :=
  single grid 35 8 55 110 ⟨1310720000,⟨1155880000,1177960000⟩,⟨-617920000,-574840000⟩,⟨196149000,196608000⟩,⟨78558000,89481000⟩,⟨175059000,180234000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_055Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_056Parts : List Piece :=
  [⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_056 : Block grid 35 8 56 57 108 :=
  single grid 35 8 56 108 ⟨1310720000,⟨1132360000,1156000000⟩,⟨-660040000,-617800000⟩,⟨195765000,196581000⟩,⟨80766000,91623000⟩,⟨173949000,179256000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_056Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_057Parts : List Piece :=
  [⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_057 : Block grid 35 8 57 58 107 :=
  single grid 35 8 57 107 ⟨1310720000,⟨1107300000,1132480000⟩,⟨-701280000,-659920000⟩,⟨195264000,196434000⟩,⟨82959000,93750000⟩,⟨172809000,178251000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_057Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_058Parts : List Piece :=
  [⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_058 : Block grid 35 8 58 59 105 :=
  single grid 35 8 58 105 ⟨1310720000,⟨1080740000,1107420000⟩,⟨-741560000,-701160000⟩,⟨194643000,196167000⟩,⟨85140000,95865000⟩,⟨171648000,177219000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_058Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_059Parts : List Piece :=
  [⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_059 : Block grid 35 8 59 60 102 :=
  single grid 35 8 59 102 ⟨1310720000,⟨1052720000,1080860000⟩,⟨-780840000,-741440000⟩,⟨193905000,195783000⟩,⟨87306000,97962000⟩,⟨170457000,176163000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_059Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_060Parts : List Piece :=
  [⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_060 : Block grid 35 8 60 61 101 :=
  single grid 35 8 60 101 ⟨1310720000,⟨1023260000,1052840000⟩,⟨-819060000,-780720000⟩,⟨193050000,195282000⟩,⟨89463000,100047000⟩,⟨169242000,175077000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_060Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_061Parts : List Piece :=
  [⟨70320128,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_061 : Block grid 35 8 61 62 98 :=
  single grid 35 8 61 98 ⟨1310720000,⟨992420000,1023380000⟩,⟨-856180000,-818940000⟩,⟨192081000,194661000⟩,⟨91605000,102117000⟩,⟨168003000,173967000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_061Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_062Parts : List Piece :=
  [⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_062 : Block grid 35 8 62 63 97 :=
  single grid 35 8 62 97 ⟨1310720000,⟨960240000,992540000⟩,⟨-892120000,-856060000⟩,⟨190995000,193923000⟩,⟨93732000,104172000⟩,⟨166737000,172827000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_062Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_063Parts : List Piece :=
  [⟨70320128,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,46⟩,true,0⟩,⟨⟨46,47⟩,true,0⟩,⟨⟨47,48⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_063 : Block grid 35 8 63 64 95 :=
  single grid 35 8 63 95 ⟨1310720000,⟨926740000,960360000⟩,⟨-926860000,-892000000⟩,⟨189795000,193068000⟩,⟨95847000,106209000⟩,⟨165447000,171666000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_063Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_0 : Block grid 35 8 32 34 274 :=
  SexticBands.join (i:=32) (j:=33) (k:=34) (u:=137) (v:=137) r035_008_032 r035_008_033
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_1 : Block grid 35 8 34 36 267 :=
  SexticBands.join (i:=34) (j:=35) (k:=36) (u:=133) (v:=134) r035_008_034 r035_008_035
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_2 : Block grid 35 8 36 38 267 :=
  SexticBands.join (i:=36) (j:=37) (k:=38) (u:=134) (v:=133) r035_008_036 r035_008_037
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_3 : Block grid 35 8 38 40 264 :=
  SexticBands.join (i:=38) (j:=39) (k:=40) (u:=132) (v:=132) r035_008_038 r035_008_039
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_4 : Block grid 35 8 40 42 265 :=
  SexticBands.join (i:=40) (j:=41) (k:=42) (u:=133) (v:=132) r035_008_040 r035_008_041
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_5 : Block grid 35 8 42 44 260 :=
  SexticBands.join (i:=42) (j:=43) (k:=44) (u:=130) (v:=130) r035_008_042 r035_008_043
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_6 : Block grid 35 8 44 46 254 :=
  SexticBands.join (i:=44) (j:=45) (k:=46) (u:=128) (v:=126) r035_008_044 r035_008_045
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_7 : Block grid 35 8 46 48 248 :=
  SexticBands.join (i:=46) (j:=47) (k:=48) (u:=124) (v:=124) r035_008_046 r035_008_047
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_8 : Block grid 35 8 48 50 244 :=
  SexticBands.join (i:=48) (j:=49) (k:=50) (u:=123) (v:=121) r035_008_048 r035_008_049
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_9 : Block grid 35 8 50 52 237 :=
  SexticBands.join (i:=50) (j:=51) (k:=52) (u:=120) (v:=117) r035_008_050 r035_008_051
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_10 : Block grid 35 8 52 54 229 :=
  SexticBands.join (i:=52) (j:=53) (k:=54) (u:=116) (v:=113) r035_008_052 r035_008_053
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_11 : Block grid 35 8 54 56 222 :=
  SexticBands.join (i:=54) (j:=55) (k:=56) (u:=112) (v:=110) r035_008_054 r035_008_055
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_12 : Block grid 35 8 56 58 215 :=
  SexticBands.join (i:=56) (j:=57) (k:=58) (u:=108) (v:=107) r035_008_056 r035_008_057
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_13 : Block grid 35 8 58 60 207 :=
  SexticBands.join (i:=58) (j:=59) (k:=60) (u:=105) (v:=102) r035_008_058 r035_008_059
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_14 : Block grid 35 8 60 62 199 :=
  SexticBands.join (i:=60) (j:=61) (k:=62) (u:=101) (v:=98) r035_008_060 r035_008_061
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_0_15 : Block grid 35 8 62 64 192 :=
  SexticBands.join (i:=62) (j:=63) (k:=64) (u:=97) (v:=95) r035_008_062 r035_008_063
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_1_0 : Block grid 35 8 32 36 541 :=
  SexticBands.join (i:=32) (j:=34) (k:=36) (u:=274) (v:=267) partA035W008R032_0_0 partA035W008R032_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_1_1 : Block grid 35 8 36 40 531 :=
  SexticBands.join (i:=36) (j:=38) (k:=40) (u:=267) (v:=264) partA035W008R032_0_2 partA035W008R032_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_1_2 : Block grid 35 8 40 44 525 :=
  SexticBands.join (i:=40) (j:=42) (k:=44) (u:=265) (v:=260) partA035W008R032_0_4 partA035W008R032_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_1_3 : Block grid 35 8 44 48 502 :=
  SexticBands.join (i:=44) (j:=46) (k:=48) (u:=254) (v:=248) partA035W008R032_0_6 partA035W008R032_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_1_4 : Block grid 35 8 48 52 481 :=
  SexticBands.join (i:=48) (j:=50) (k:=52) (u:=244) (v:=237) partA035W008R032_0_8 partA035W008R032_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_1_5 : Block grid 35 8 52 56 451 :=
  SexticBands.join (i:=52) (j:=54) (k:=56) (u:=229) (v:=222) partA035W008R032_0_10 partA035W008R032_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_1_6 : Block grid 35 8 56 60 422 :=
  SexticBands.join (i:=56) (j:=58) (k:=60) (u:=215) (v:=207) partA035W008R032_0_12 partA035W008R032_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_1_7 : Block grid 35 8 60 64 391 :=
  SexticBands.join (i:=60) (j:=62) (k:=64) (u:=199) (v:=192) partA035W008R032_0_14 partA035W008R032_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_2_0 : Block grid 35 8 32 40 1072 :=
  SexticBands.join (i:=32) (j:=36) (k:=40) (u:=541) (v:=531) partA035W008R032_1_0 partA035W008R032_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_2_1 : Block grid 35 8 40 48 1027 :=
  SexticBands.join (i:=40) (j:=44) (k:=48) (u:=525) (v:=502) partA035W008R032_1_2 partA035W008R032_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_2_2 : Block grid 35 8 48 56 932 :=
  SexticBands.join (i:=48) (j:=52) (k:=56) (u:=481) (v:=451) partA035W008R032_1_4 partA035W008R032_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_2_3 : Block grid 35 8 56 64 813 :=
  SexticBands.join (i:=56) (j:=60) (k:=64) (u:=422) (v:=391) partA035W008R032_1_6 partA035W008R032_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_3_0 : Block grid 35 8 32 48 2099 :=
  SexticBands.join (i:=32) (j:=40) (k:=48) (u:=1072) (v:=1027) partA035W008R032_2_0 partA035W008R032_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_3_1 : Block grid 35 8 48 64 1745 :=
  SexticBands.join (i:=48) (j:=56) (k:=64) (u:=932) (v:=813) partA035W008R032_2_2 partA035W008R032_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R032_4_0 : Block grid 35 8 32 64 3844 :=
  SexticBands.join (i:=32) (j:=48) (k:=64) (u:=2099) (v:=1745) partA035W008R032_3_0 partA035W008R032_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA035W008R032 : Block grid 35 8 32 64 3844 := partA035W008R032_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_000Parts : List Piece :=
  [⟨17580032,[⟨⟨52,58⟩,false,17580032⟩,⟨⟨63,69⟩,false,17580032⟩,⟨⟨69,74⟩,false,17580032⟩],[⟨⟨14,96⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨61,64⟩,false,21975040⟩],[⟨⟨10,58⟩,false,0⟩,⟨⟨58,82⟩,false,0⟩,⟨⟨82,94⟩,false,0⟩,⟨⟨94,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩]⟩,
   ⟨26370048,[],[⟨⟨9,21⟩,false,0⟩,⟨⟨21,33⟩,false,0⟩,⟨⟨33,58⟩,false,0⟩,⟨⟨58,83⟩,false,0⟩,⟨⟨83,95⟩,false,0⟩,⟨⟨95,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨9,21⟩,false,0⟩,⟨⟨21,34⟩,false,0⟩,⟨⟨34,59⟩,false,0⟩,⟨⟨59,84⟩,false,0⟩,⟨⟨84,97⟩,false,0⟩,⟨⟨97,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩,⟨⟨108,110⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨9,35⟩,false,0⟩,⟨⟨35,61⟩,false,0⟩,⟨⟨61,87⟩,false,0⟩,⟨⟨87,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_000 : Block grid 35 8 0 1 98 :=
  single grid 35 8 0 98 ⟨1310720000,⟨-60000,48300000⟩,⟨1309760000,1310720000⟩,⟨41889000,55923000⟩,⟨-51282000,-39528000⟩,⟨189795000,192600000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_000Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_001Parts : List Piece :=
  [⟨17580032,[⟨⟨0,5⟩,true,0⟩,⟨⟨52,58⟩,false,17580032⟩,⟨⟨58,63⟩,false,17580032⟩,⟨⟨63,68⟩,false,17580032⟩,⟨⟨68,73⟩,false,17580032⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨16,96⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,5⟩,true,0⟩,⟨⟨63,65⟩,false,21975040⟩,⟨⟨66,68⟩,false,21975040⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨12,59⟩,false,0⟩,⟨⟨59,82⟩,false,0⟩,⟨⟨82,94⟩,false,0⟩,⟨⟨94,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨11,59⟩,false,0⟩,⟨⟨59,83⟩,false,0⟩,⟨⟨83,95⟩,false,0⟩,⟨⟨95,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨11,60⟩,false,0⟩,⟨⟨60,85⟩,false,0⟩,⟨⟨85,97⟩,false,0⟩,⟨⟨97,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩,⟨⟨108,110⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,36⟩,false,0⟩,⟨⟨36,62⟩,false,0⟩,⟨⟨62,88⟩,false,0⟩,⟨⟨88,101⟩,false,0⟩,⟨⟨101,107⟩,false,0⟩,⟨⟨107,110⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_001 : Block grid 35 8 1 2 109 :=
  single grid 35 8 1 109 ⟨1310720000,⟨48180000,96480000⟩,⟨1307100000,1309880000⟩,⟨46590000,60534000⟩,⟨-48948000,-37161000⟩,⟨190410000,193068000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_001Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_002Parts : List Piece :=
  [⟨17580032,[⟨⟨0,7⟩,true,0⟩,⟨⟨53,58⟩,false,17580032⟩,⟨⟨58,63⟩,false,17580032⟩,⟨⟨63,68⟩,false,17580032⟩,⟨⟨68,73⟩,false,17580032⟩,⟨⟨76,79⟩,false,17580032⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨17,96⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,7⟩,true,0⟩,⟨⟨59,61⟩,false,21975040⟩,⟨⟨62,64⟩,false,21975040⟩,⟨⟨65,67⟩,false,21975040⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨13,59⟩,false,0⟩,⟨⟨59,82⟩,false,0⟩,⟨⟨82,94⟩,false,0⟩,⟨⟨94,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨13,60⟩,false,0⟩,⟨⟨60,84⟩,false,0⟩,⟨⟨84,96⟩,false,0⟩,⟨⟨96,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨105,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩,⟨⟨108,110⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,85⟩,false,0⟩,⟨⟨85,99⟩,false,0⟩,⟨⟨99,106⟩,false,0⟩,⟨⟨106,110⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_002 : Block grid 35 8 2 3 116 :=
  single grid 35 8 2 116 ⟨1310720000,⟨96360000,144520000⟩,⟨1302660000,1307220000⟩,⟨51264000,65106000⟩,⟨-46608000,-34791000⟩,⟨190995000,193512000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_002Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_003Parts : List Piece :=
  [⟨17580032,[⟨⟨0,10⟩,true,0⟩,⟨⟨46,49⟩,false,17580032⟩,⟨⟨51,54⟩,false,17580032⟩,⟨⟨54,59⟩,false,17580032⟩,⟨⟨59,64⟩,false,17580032⟩,⟨⟨64,69⟩,false,17580032⟩,⟨⟨69,74⟩,false,17580032⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨19,95⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨57,59⟩,false,21975040⟩,⟨⟨59,61⟩,false,21975040⟩,⟨⟨62,64⟩,false,21975040⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩,⟨⟨105,106⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩,⟨⟨108,110⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,85⟩,false,0⟩,⟨⟨85,99⟩,false,0⟩,⟨⟨99,106⟩,false,0⟩,⟨⟨106,110⟩,false,0⟩,⟨⟨110,112⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_003 : Block grid 35 8 3 4 121 :=
  single grid 35 8 3 121 ⟨1310720000,⟨144400000,192380000⟩,⟨1296460000,1302780000⟩,⟨55905000,69639000⟩,⟨-44262000,-32412000⟩,⟨191553000,193923000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_003Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_004Parts : List Piece :=
  [⟨17580032,[⟨⟨0,12⟩,true,0⟩,⟨⟨51,54⟩,false,17580032⟩,⟨⟨54,59⟩,false,17580032⟩,⟨⟨59,63⟩,false,17580032⟩,⟨⟨63,68⟩,false,17580032⟩,⟨⟨68,73⟩,false,17580032⟩,⟨⟨75,78⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨20,95⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩,⟨⟨66,67⟩,false,21975040⟩,⟨⟨67,68⟩,false,21975040⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩,⟨⟨104,105⟩,false,0⟩,⟨⟨105,106⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨107,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,85⟩,false,0⟩,⟨⟨85,99⟩,false,0⟩,⟨⟨99,106⟩,false,0⟩,⟨⟨106,110⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_004 : Block grid 35 8 4 5 122 :=
  single grid 35 8 4 122 ⟨1310720000,⟨192260000,239960000⟩,⟨1288500000,1296580000⟩,⟨60516000,74130000⟩,⟨-41907000,-30030000⟩,⟨192081000,194307000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_004Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_005Parts : List Piece :=
  [⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨50,54⟩,false,17580032⟩,⟨⟨54,59⟩,false,17580032⟩,⟨⟨59,63⟩,false,17580032⟩,⟨⟨63,68⟩,false,17580032⟩,⟨⟨68,73⟩,false,17580032⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨22,95⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨61,62⟩,false,21975040⟩,⟨⟨62,63⟩,false,21975040⟩,⟨⟨63,64⟩,false,21975040⟩,⟨⟨64,65⟩,false,21975040⟩,⟨⟨65,66⟩,false,21975040⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨103,107⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_005 : Block grid 35 8 5 6 124 :=
  single grid 35 8 5 124 ⟨1310720000,⟨239840000,287240000⟩,⟨1278800000,1288620000⟩,⟨65088000,78576000⟩,⟨-39546000,-27645000⟩,⟨192582000,194661000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_005Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_006Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨51,53⟩,false,17580032⟩,⟨⟨53,55⟩,false,17580032⟩,⟨⟨55,57⟩,false,17580032⟩,⟨⟨57,60⟩,false,17580032⟩,⟨⟨60,64⟩,false,17580032⟩,⟨⟨64,68⟩,false,17580032⟩,⟨⟨68,72⟩,false,17580032⟩,⟨⟨72,74⟩,false,17580032⟩,⟨⟨75,77⟩,false,17580032⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,37⟩,false,0⟩,⟨⟨37,56⟩,false,0⟩,⟨⟨56,95⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨59,60⟩,false,21975040⟩,⟨⟨60,61⟩,false,21975040⟩,⟨⟨61,62⟩,false,21975040⟩,⟨⟨62,63⟩,false,21975040⟩,⟨⟨63,64⟩,false,21975040⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,true,0⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩,⟨⟨105,107⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨107,109⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_006 : Block grid 35 8 6 7 126 :=
  single grid 35 8 6 126 ⟨1310720000,⟨287120000,334100000⟩,⟨1267360000,1278920000⟩,⟨69621000,82977000⟩,⟨-37179000,-25254000⟩,⟨193050000,194985000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_006Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_007Parts : List Piece :=
  [⟨17580032,[⟨⟨0,17⟩,true,0⟩,⟨⟨54,56⟩,false,17580032⟩,⟨⟨56,60⟩,false,17580032⟩,⟨⟨60,64⟩,false,17580032⟩,⟨⟨64,68⟩,false,17580032⟩,⟨⟨68,72⟩,false,17580032⟩,⟨⟨72,74⟩,false,17580032⟩,⟨⟨74,76⟩,false,17580032⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,35⟩,false,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,20⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,109⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_007 : Block grid 35 8 7 8 125 :=
  single grid 35 8 7 125 ⟨1310720000,⟨333980000,380540000⟩,⟨1254220000,1267480000⟩,⟨74112000,87324000⟩,⟨-34809000,-22860000⟩,⟨193494000,195282000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_007Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_008Parts : List Piece :=
  [⟨17580032,[⟨⟨0,19⟩,true,0⟩,⟨⟨56,60⟩,false,17580032⟩,⟨⟨60,64⟩,false,17580032⟩,⟨⟨64,68⟩,false,17580032⟩,⟨⟨68,72⟩,false,17580032⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,35⟩,false,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,109⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_008 : Block grid 35 8 8 9 126 :=
  single grid 35 8 8 126 ⟨1310720000,⟨380420000,426440000⟩,⟨1239360000,1254340000⟩,⟨78558000,91623000⟩,⟨-32430000,-20460000⟩,⟨193905000,195546000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_008Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_009Parts : List Piece :=
  [⟨17580032,[⟨⟨0,21⟩,true,0⟩,⟨⟨54,57⟩,false,17580032⟩,⟨⟨61,64⟩,false,17580032⟩,⟨⟨64,68⟩,false,17580032⟩,⟨⟨68,71⟩,false,17580032⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,26⟩,true,0⟩,⟨⟨26,29⟩,true,0⟩,⟨⟨29,35⟩,false,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_009 : Block grid 35 8 9 10 127 :=
  single grid 35 8 9 127 ⟨1310720000,⟨426320000,471780000⟩,⟨1222820000,1239480000⟩,⟨82959000,95865000⟩,⟨-30048000,-18060000⟩,⟨194289000,195783000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_009Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_010Parts : List Piece :=
  [⟨17580032,[⟨⟨0,22⟩,true,0⟩,⟨⟨57,59⟩,false,17580032⟩,⟨⟨59,61⟩,false,17580032⟩,⟨⟨61,64⟩,false,17580032⟩,⟨⟨64,67⟩,false,17580032⟩,⟨⟨67,70⟩,false,17580032⟩,⟨⟨70,72⟩,false,17580032⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,28⟩,true,0⟩,⟨⟨28,34⟩,false,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,25⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_010 : Block grid 35 8 10 11 129 :=
  single grid 35 8 10 129 ⟨1310720000,⟨471660000,516460000⟩,⟨1204640000,1222940000⟩,⟨87306000,100047000⟩,⟨-27663000,-15657000⟩,⟨194643000,195990000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_010Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_011Parts : List Piece :=
  [⟨17580032,[⟨⟨0,24⟩,true,0⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨58,61⟩,false,17580032⟩,⟨⟨61,64⟩,false,17580032⟩,⟨⟨64,67⟩,false,17580032⟩,⟨⟨67,70⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,28⟩,true,0⟩,⟨⟨28,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_011 : Block grid 35 8 11 12 130 :=
  single grid 35 8 11 130 ⟨1310720000,⟨516340000,560460000⟩,⟨1184800000,1204760000⟩,⟨91605000,104172000⟩,⟨-25272000,-13251000⟩,⟨194967000,196167000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_011Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_012Parts : List Piece :=
  [⟨17580032,[⟨⟨0,26⟩,true,0⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨59,61⟩,false,17580032⟩,⟨⟨61,63⟩,false,17580032⟩,⟨⟨63,66⟩,false,17580032⟩,⟨⟨67,69⟩,false,17580032⟩,⟨⟨71,72⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,28⟩,true,0⟩,⟨⟨28,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_012 : Block grid 35 8 12 13 131 :=
  single grid 35 8 12 131 ⟨1310720000,⟨560340000,603680000⟩,⟨1163380000,1184920000⟩,⟨95847000,108231000⟩,⟨-22878000,-10842000⟩,⟨195264000,196317000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_012Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_013Parts : List Piece :=
  [⟨17580032,[⟨⟨0,27⟩,true,0⟩,⟨⟨57,59⟩,false,17580032⟩,⟨⟨60,62⟩,false,17580032⟩,⟨⟨62,64⟩,false,17580032⟩,⟨⟨64,66⟩,false,17580032⟩,⟨⟨66,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩,⟨⟨70,71⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,28⟩,true,0⟩,⟨⟨28,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩,⟨⟨102,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,35⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_013 : Block grid 35 8 13 14 132 :=
  single grid 35 8 13 132 ⟨1310720000,⟨603560000,646100000⟩,⟨1140380000,1163500000⟩,⟨100029000,112227000⟩,⟨-20478000,-8433000⟩,⟨195528000,196434000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_013Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_014Parts : List Piece :=
  [⟨17580032,[⟨⟨0,29⟩,true,0⟩,⟨⟨58,59⟩,false,17580032⟩,⟨⟨59,60⟩,false,17580032⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,64⟩,false,17580032⟩,⟨⟨64,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,28⟩,true,0⟩,⟨⟨28,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,37⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_014 : Block grid 35 8 14 15 133 :=
  single grid 35 8 14 133 ⟨1310720000,⟨645980000,687640000⟩,⟨1115820000,1140500000⟩,⟨104154000,116157000⟩,⟨-18078000,-6021000⟩,⟨195765000,196524000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_014Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_015Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨57,70⟩,false,8790016⟩,⟨⟨70,83⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨33,45⟩,false,0⟩,⟨⟨45,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,30⟩,true,0⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,63⟩,false,17580032⟩,⟨⟨63,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩,⟨⟨65,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩,⟨⟨101,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_015 : Block grid 35 8 15 16 135 :=
  single grid 35 8 15 135 ⟨1310720000,⟨687520000,728240000⟩,⟨1089760000,1115940000⟩,⟨108213000,120015000⟩,⟨-15675000,-3609000⟩,⟨195972000,196581000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_015Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_016Parts : List Piece :=
  [⟨8790016,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨62,72⟩,false,8790016⟩,⟨⟨72,83⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,45⟩,false,0⟩,⟨⟨45,91⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,32⟩,true,0⟩,⟨⟨72,77⟩,false,13185024⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,32⟩,true,0⟩,⟨⟨62,63⟩,false,17580032⟩,⟨⟨63,64⟩,false,17580032⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_016 : Block grid 35 8 16 17 133 :=
  single grid 35 8 16 133 ⟨1310720000,⟨728120000,767860000⟩,⟨1062220000,1089880000⟩,⟨112209000,123798000⟩,⟨-13269000,-1197000⟩,⟨196149000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_016Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_017Parts : List Piece :=
  [⟨8790016,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨61,71⟩,false,8790016⟩,⟨⟨71,82⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,33⟩,true,0⟩,⟨⟨63,68⟩,false,13185024⟩,⟨⟨68,72⟩,false,13185024⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_017 : Block grid 35 8 17 18 130 :=
  single grid 35 8 17 130 ⟨1310720000,⟨767740000,806440000⟩,⟨1033240000,1062340000⟩,⟨116139000,127512000⟩,⟨-10860000,1215000⟩,⟨196299000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_017Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_018Parts : List Piece :=
  [⟨8790016,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨61,71⟩,false,8790016⟩,⟨⟨71,82⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,35⟩,true,0⟩,⟨⟨67,71⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_018 : Block grid 35 8 18 19 133 :=
  single grid 35 8 18 133 ⟨1310720000,⟨806320000,843940000⟩,⟨1002860000,1033360000⟩,⟨119997000,131145000⟩,⟨-8451000,3627000⟩,⟨196416000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_018Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_019Parts : List Piece :=
  [⟨8790016,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨60,70⟩,false,8790016⟩,⟨⟨70,81⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,44⟩,true,0⟩,⟨⟨44,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,36⟩,true,0⟩,⟨⟨62,66⟩,false,13185024⟩,⟨⟨66,70⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_019 : Block grid 35 8 19 20 133 :=
  single grid 35 8 19 133 ⟨1310720000,⟨843820000,880280000⟩,⟨971100000,1002980000⟩,⟨123780000,134700000⟩,⟨-6039000,6039000⟩,⟨196506000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_019Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_020Parts : List Piece :=
  [⟨8790016,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨60,70⟩,false,8790016⟩,⟨⟨70,80⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,44⟩,true,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,37⟩,true,0⟩,⟨⟨69,71⟩,false,13185024⟩,⟨⟨71,73⟩,false,13185024⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩,⟨⟨96,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_020 : Block grid 35 8 20 21 134 :=
  single grid 35 8 20 134 ⟨1310720000,⟨880160000,915420000⟩,⟨938060000,971220000⟩,⟨127494000,138174000⟩,⟨-3627000,8451000⟩,⟨196416000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_020Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_021Parts : List Piece :=
  [⟨8790016,[⟨⟨0,39⟩,true,0⟩,⟨⟨69,79⟩,false,8790016⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,44⟩,true,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,39⟩,true,0⟩,⟨⟨68,70⟩,false,13185024⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨94,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_021 : Block grid 35 8 21 22 134 :=
  single grid 35 8 21 134 ⟨1310720000,⟨915300000,949340000⟩,⟨903720000,938180000⟩,⟨131127000,141567000⟩,⟨-1215000,10860000⟩,⟨196299000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_021Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_022Parts : List Piece :=
  [⟨8790016,[⟨⟨0,39⟩,true,0⟩,⟨⟨68,78⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,43⟩,true,0⟩,⟨⟨43,87⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,40⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨91,93⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_022 : Block grid 35 8 22 23 135 :=
  single grid 35 8 22 135 ⟨1310720000,⟨949220000,981960000⟩,⟨868180000,903840000⟩,⟨134682000,144873000⟩,⟨1197000,13269000⟩,⟨196149000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_022Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_023Parts : List Piece :=
  [⟨8790016,[⟨⟨0,38⟩,true,0⟩,⟨⟨62,67⟩,false,8790016⟩,⟨⟨67,72⟩,false,8790016⟩,⟨⟨72,77⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,43⟩,true,0⟩,⟨⟨43,86⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,41⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩,⟨⟨94,95⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_023 : Block grid 35 8 23 24 136 :=
  single grid 35 8 23 136 ⟨1310720000,⟨981840000,1013260000⟩,⟨831440000,868300000⟩,⟨138156000,148089000⟩,⟨3609000,15675000⟩,⟨195972000,196581000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_023Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_024Parts : List Piece :=
  [⟨8790016,[⟨⟨0,38⟩,true,0⟩,⟨⟨61,66⟩,false,8790016⟩,⟨⟨66,71⟩,false,8790016⟩,⟨⟨71,76⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,43⟩,true,0⟩,⟨⟨43,86⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,42⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩,⟨⟨91,92⟩,false,0⟩,⟨⟨92,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_024 : Block grid 35 8 24 25 136 :=
  single grid 35 8 24 136 ⟨1310720000,⟨1013140000,1043160000⟩,⟨793580000,831560000⟩,⟨141549000,151218000⟩,⟨6021000,18078000⟩,⟨195765000,196524000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_024Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_025Parts : List Piece :=
  [⟨8790016,[⟨⟨0,37⟩,true,0⟩,⟨⟨60,65⟩,false,8790016⟩,⟨⟨65,70⟩,false,8790016⟩,⟨⟨70,75⟩,false,8790016⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,43⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_025 : Block grid 35 8 25 26 135 :=
  single grid 35 8 25 135 ⟨1310720000,⟨1043040000,1071680000⟩,⟨754660000,793700000⟩,⟨144855000,154257000⟩,⟨8433000,20478000⟩,⟨195528000,196434000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_025Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_026Parts : List Piece :=
  [⟨8790016,[⟨⟨0,37⟩,true,0⟩,⟨⟨41,46⟩,true,0⟩,⟨⟨50,55⟩,true,0⟩,⟨⟨64,69⟩,false,8790016⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,84⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,44⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩,⟨⟨88,90⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_026 : Block grid 35 8 26 27 136 :=
  single grid 35 8 26 136 ⟨1310720000,⟨1071560000,1098720000⟩,⟨714700000,754780000⟩,⟨148071000,157203000⟩,⟨10842000,22878000⟩,⟨195264000,196317000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_026Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_027Parts : List Piece :=
  [⟨8790016,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,45⟩,true,0⟩,⟨⟨49,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,83⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,45⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩,⟨⟨89,90⟩,false,0⟩,⟨⟨90,91⟩,false,0⟩,⟨⟨91,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,true,0⟩,⟨⟨76,89⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_027 : Block grid 35 8 27 28 137 :=
  single grid 35 8 27 137 ⟨1310720000,⟨1098600000,1124300000⟩,⟨673780000,714820000⟩,⟨151200000,160053000⟩,⟨13251000,25272000⟩,⟨194967000,196167000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_027Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_028Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,43⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,61⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,82⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,46⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,82⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨88,89⟩,false,0⟩,⟨⟨89,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,88⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_028 : Block grid 35 8 28 29 137 :=
  single grid 35 8 28 137 ⟨1310720000,⟨1124180000,1148340000⟩,⟨631940000,673900000⟩,⟨154239000,162807000⟩,⟨15657000,27663000⟩,⟨194643000,195990000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_028Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_029Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨46,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,60⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,81⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,47⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,false,0⟩,⟨⟨76,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩,⟨⟨87,88⟩,false,0⟩,⟨⟨88,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,58⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,87⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_029 : Block grid 35 8 29 30 137 :=
  single grid 35 8 29 137 ⟨1310720000,⟨1148220000,1170820000⟩,⟨589240000,632060000⟩,⟨157185000,165465000⟩,⟨18060000,30048000⟩,⟨194289000,195783000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_029Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_030Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨42,51⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,80⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,48⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,false,0⟩,⟨⟨75,80⟩,true,0⟩,⟨⟨80,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,59⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,true,0⟩,⟨⟨74,86⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_030 : Block grid 35 8 30 31 136 :=
  single grid 35 8 30 136 ⟨1310720000,⟨1170700000,1191720000⟩,⟨545760000,589360000⟩,⟨160035000,168021000⟩,⟨20460000,32430000⟩,⟨193905000,195546000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_030Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_031Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨42,51⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,79⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,49⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩,⟨⟨80,83⟩,false,0⟩,⟨⟨83,84⟩,false,0⟩,⟨⟨84,85⟩,false,0⟩,⟨⟨85,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩,⟨⟨82,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,true,0⟩,⟨⟨87,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,60⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩,⟨⟨73,85⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_031 : Block grid 35 8 31 32 137 :=
  single grid 35 8 31 137 ⟨1310720000,⟨1191600000,1211000000⟩,⟨501520000,545880000⟩,⟨162789000,170475000⟩,⟨22860000,34809000⟩,⟨193494000,195282000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_031Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_0 : Block grid 35 8 0 2 207 :=
  SexticBands.join (i:=0) (j:=1) (k:=2) (u:=98) (v:=109) r035_008_000 r035_008_001
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_1 : Block grid 35 8 2 4 237 :=
  SexticBands.join (i:=2) (j:=3) (k:=4) (u:=116) (v:=121) r035_008_002 r035_008_003
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_2 : Block grid 35 8 4 6 246 :=
  SexticBands.join (i:=4) (j:=5) (k:=6) (u:=122) (v:=124) r035_008_004 r035_008_005
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_3 : Block grid 35 8 6 8 251 :=
  SexticBands.join (i:=6) (j:=7) (k:=8) (u:=126) (v:=125) r035_008_006 r035_008_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_4 : Block grid 35 8 8 10 253 :=
  SexticBands.join (i:=8) (j:=9) (k:=10) (u:=126) (v:=127) r035_008_008 r035_008_009
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_5 : Block grid 35 8 10 12 259 :=
  SexticBands.join (i:=10) (j:=11) (k:=12) (u:=129) (v:=130) r035_008_010 r035_008_011
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_6 : Block grid 35 8 12 14 263 :=
  SexticBands.join (i:=12) (j:=13) (k:=14) (u:=131) (v:=132) r035_008_012 r035_008_013
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_7 : Block grid 35 8 14 16 268 :=
  SexticBands.join (i:=14) (j:=15) (k:=16) (u:=133) (v:=135) r035_008_014 r035_008_015
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_8 : Block grid 35 8 16 18 263 :=
  SexticBands.join (i:=16) (j:=17) (k:=18) (u:=133) (v:=130) r035_008_016 r035_008_017
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_9 : Block grid 35 8 18 20 266 :=
  SexticBands.join (i:=18) (j:=19) (k:=20) (u:=133) (v:=133) r035_008_018 r035_008_019
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_10 : Block grid 35 8 20 22 268 :=
  SexticBands.join (i:=20) (j:=21) (k:=22) (u:=134) (v:=134) r035_008_020 r035_008_021
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_11 : Block grid 35 8 22 24 271 :=
  SexticBands.join (i:=22) (j:=23) (k:=24) (u:=135) (v:=136) r035_008_022 r035_008_023
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_12 : Block grid 35 8 24 26 271 :=
  SexticBands.join (i:=24) (j:=25) (k:=26) (u:=136) (v:=135) r035_008_024 r035_008_025
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_13 : Block grid 35 8 26 28 273 :=
  SexticBands.join (i:=26) (j:=27) (k:=28) (u:=136) (v:=137) r035_008_026 r035_008_027
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_14 : Block grid 35 8 28 30 274 :=
  SexticBands.join (i:=28) (j:=29) (k:=30) (u:=137) (v:=137) r035_008_028 r035_008_029
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_0_15 : Block grid 35 8 30 32 273 :=
  SexticBands.join (i:=30) (j:=31) (k:=32) (u:=136) (v:=137) r035_008_030 r035_008_031
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_1_0 : Block grid 35 8 0 4 444 :=
  SexticBands.join (i:=0) (j:=2) (k:=4) (u:=207) (v:=237) partA035W008R000_0_0 partA035W008R000_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_1_1 : Block grid 35 8 4 8 497 :=
  SexticBands.join (i:=4) (j:=6) (k:=8) (u:=246) (v:=251) partA035W008R000_0_2 partA035W008R000_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_1_2 : Block grid 35 8 8 12 512 :=
  SexticBands.join (i:=8) (j:=10) (k:=12) (u:=253) (v:=259) partA035W008R000_0_4 partA035W008R000_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_1_3 : Block grid 35 8 12 16 531 :=
  SexticBands.join (i:=12) (j:=14) (k:=16) (u:=263) (v:=268) partA035W008R000_0_6 partA035W008R000_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_1_4 : Block grid 35 8 16 20 529 :=
  SexticBands.join (i:=16) (j:=18) (k:=20) (u:=263) (v:=266) partA035W008R000_0_8 partA035W008R000_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_1_5 : Block grid 35 8 20 24 539 :=
  SexticBands.join (i:=20) (j:=22) (k:=24) (u:=268) (v:=271) partA035W008R000_0_10 partA035W008R000_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_1_6 : Block grid 35 8 24 28 544 :=
  SexticBands.join (i:=24) (j:=26) (k:=28) (u:=271) (v:=273) partA035W008R000_0_12 partA035W008R000_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_1_7 : Block grid 35 8 28 32 547 :=
  SexticBands.join (i:=28) (j:=30) (k:=32) (u:=274) (v:=273) partA035W008R000_0_14 partA035W008R000_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_2_0 : Block grid 35 8 0 8 941 :=
  SexticBands.join (i:=0) (j:=4) (k:=8) (u:=444) (v:=497) partA035W008R000_1_0 partA035W008R000_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_2_1 : Block grid 35 8 8 16 1043 :=
  SexticBands.join (i:=8) (j:=12) (k:=16) (u:=512) (v:=531) partA035W008R000_1_2 partA035W008R000_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_2_2 : Block grid 35 8 16 24 1068 :=
  SexticBands.join (i:=16) (j:=20) (k:=24) (u:=529) (v:=539) partA035W008R000_1_4 partA035W008R000_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_2_3 : Block grid 35 8 24 32 1091 :=
  SexticBands.join (i:=24) (j:=28) (k:=32) (u:=544) (v:=547) partA035W008R000_1_6 partA035W008R000_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_3_0 : Block grid 35 8 0 16 1984 :=
  SexticBands.join (i:=0) (j:=8) (k:=16) (u:=941) (v:=1043) partA035W008R000_2_0 partA035W008R000_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_3_1 : Block grid 35 8 16 32 2159 :=
  SexticBands.join (i:=16) (j:=24) (k:=32) (u:=1068) (v:=1091) partA035W008R000_2_2 partA035W008R000_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R000_4_0 : Block grid 35 8 0 32 4143 :=
  SexticBands.join (i:=0) (j:=16) (k:=32) (u:=1984) (v:=2159) partA035W008R000_3_0 partA035W008R000_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA035W008R000 : Block grid 35 8 0 32 4143 := partA035W008R000_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_0_0 : Block grid 35 8 0 64 7987 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4143) (v:=3844) blockA035W008R000 blockA035W008R032
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_0_1 : Block grid 35 8 64 128 5412 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=2192) (v:=3220) blockA035W008R064 blockA035W008R096
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_0_2 : Block grid 35 8 128 192 3743 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3254) (v:=489) blockA035W008R128 blockA035W008R160
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_0_3 : Block grid 35 8 192 256 201 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=201) blockA035W008R192 blockA035W008R224
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_0_4 : Block grid 35 8 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA035W008R256 blockA035W008R288
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_0_5 : Block grid 35 8 320 384 2702 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=407) (v:=2295) blockA035W008R320 blockA035W008R352
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_0_6 : Block grid 35 8 384 448 2340 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=864) (v:=1476) blockA035W008R384 blockA035W008R416
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_0_7 : Block grid 35 8 448 512 8072 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4088) (v:=3984) blockA035W008R448 blockA035W008R480
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_1_0 : Block grid 35 8 0 128 13399 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7987) (v:=5412) Leaf035W008Join_0_0 Leaf035W008Join_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_1_1 : Block grid 35 8 128 256 3944 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3743) (v:=201) Leaf035W008Join_0_2 Leaf035W008Join_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_1_2 : Block grid 35 8 256 384 2702 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2702) Leaf035W008Join_0_4 Leaf035W008Join_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_1_3 : Block grid 35 8 384 512 10412 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=2340) (v:=8072) Leaf035W008Join_0_6 Leaf035W008Join_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_2_0 : Block grid 35 8 0 256 17343 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=13399) (v:=3944) Leaf035W008Join_1_0 Leaf035W008Join_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_2_1 : Block grid 35 8 256 512 13114 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2702) (v:=10412) Leaf035W008Join_1_2 Leaf035W008Join_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf035W008Join_3_0 : Block grid 35 8 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=17343) (v:=13114) Leaf035W008Join_2_0 Leaf035W008Join_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem leaf035_008 : Covered grid 30457 35 8 :=
  .leaf 35 8 30457 (by decide) (by decide) Leaf035W008Join_3_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
