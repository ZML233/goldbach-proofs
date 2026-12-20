import Conjectures.Erdos.P114.M2854
import Conjectures.Erdos.P114.M2936
import Conjectures.Erdos.P114.M2938
import Conjectures.Erdos.P114.M2941
import Conjectures.Erdos.P114.M2945
import Conjectures.Erdos.P114.M2948
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_032Parts : List Piece :=
  [⟨8790016,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,45⟩,true,0⟩,⟨⟨45,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,82⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,48⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩,⟨⟨82,85⟩,false,0⟩,⟨⟨85,86⟩,true,0⟩,⟨⟨86,87⟩,false,0⟩,⟨⟨87,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,80⟩,true,0⟩,⟨⟨80,86⟩,true,0⟩,⟨⟨86,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,87⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_032 : Block grid 14 7 32 33 138 :=
  single grid 14 7 32 138 ⟨1310720000,⟨1210880000,1228640000⟩,⟨456600000,501640000⟩,⟨150429000,158640000⟩,⟨51264000,61680000⟩,⟨186675000,189813000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_032Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_033Parts : List Piece :=
  [⟨8790016,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,45⟩,true,0⟩,⟨⟨45,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,81⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,48⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩,⟨⟨76,81⟩,true,0⟩,⟨⟨81,84⟩,false,0⟩,⟨⟨84,85⟩,true,0⟩,⟨⟨85,87⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩,⟨⟨68,79⟩,true,0⟩,⟨⟨79,85⟩,true,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,59⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,true,0⟩,⟨⟨74,86⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_033 : Block grid 14 7 33 34 136 :=
  single grid 14 7 33 136 ⟨1310720000,⟨1228520000,1244620000⟩,⟨411080000,456720000⟩,⟨153489000,161442000⟩,⟨53589000,63966000⟩,⟨185904000,189168000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_033Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_034Parts : List Piece :=
  [⟨8790016,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,45⟩,true,0⟩,⟨⟨45,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,80⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩,⟨⟨80,83⟩,true,0⟩,⟨⟨83,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩,⟨⟨67,78⟩,true,0⟩,⟨⟨78,84⟩,true,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,60⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩,⟨⟨73,85⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_034 : Block grid 14 7 34 35 135 :=
  single grid 14 7 34 135 ⟨1310720000,⟨1244500000,1258900000⟩,⟨365000000,411200000⟩,⟨156456000,164148000⟩,⟨55905000,66243000⟩,⟨185106000,188496000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_034Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_035Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,79⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩,⟨⟨79,82⟩,true,0⟩,⟨⟨82,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,83⟩,true,0⟩,⟨⟨83,89⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,61⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_035 : Block grid 14 7 35 36 135 :=
  single grid 14 7 35 135 ⟨1310720000,⟨1258780000,1271480000⟩,⟨318400000,365120000⟩,⟨159333000,166755000⟩,⟨58215000,68508000⟩,⟨184278000,187797000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_035Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_036Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,78⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩,⟨⟨81,84⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩,⟨⟨77,82⟩,true,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,62⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_036 : Block grid 14 7 36 37 135 :=
  single grid 14 7 36 135 ⟨1310720000,⟨1271360000,1282360000⟩,⟨271400000,318520000⟩,⟨162111000,169260000⟩,⟨60516000,70767000⟩,⟨183423000,187068000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_036Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_037Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,77⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩,⟨⟨77,80⟩,true,0⟩,⟨⟨80,83⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩,⟨⟨76,81⟩,true,0⟩,⟨⟨81,87⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,63⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_037 : Block grid 14 7 37 38 134 :=
  single grid 14 7 37 134 ⟨1310720000,⟨1282240000,1291480000⟩,⟨224020000,271520000⟩,⟨164790000,171666000⟩,⟨62805000,73011000⟩,⟨182541000,186309000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_037Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_038Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩,⟨⟨76,79⟩,true,0⟩,⟨⟨79,82⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩,⟨⟨80,86⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,64⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_038 : Block grid 14 7 38 39 134 :=
  single grid 14 7 38 134 ⟨1310720000,⟨1291360000,1298840000⟩,⟨176320000,224140000⟩,⟨167373000,173967000⟩,⟨65088000,75246000⟩,⟨181632000,185526000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_038Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_039Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩]⟩,
   ⟨13185024,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩,⟨⟨78,81⟩,true,0⟩,⟨⟨82,83⟩,true,0⟩,⟨⟨83,84⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩,⟨⟨80,83⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,65⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_039 : Block grid 14 7 39 40 135 :=
  single grid 14 7 39 135 ⟨1310720000,⟨1298720000,1304460000⟩,⟨128400000,176440000⟩,⟨169854000,176163000⟩,⟨67359000,77469000⟩,⟨180696000,184713000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_039Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_040Parts : List Piece :=
  [⟨8790016,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨72,75⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩,⟨⟨78,79⟩,true,0⟩,⟨⟨79,80⟩,true,0⟩,⟨⟨80,81⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩,⟨⟨79,82⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,66⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_040 : Block grid 14 7 40 41 134 :=
  single grid 14 7 40 134 ⟨1310720000,⟨1304340000,1308300000⟩,⟨80300000,128520000⟩,⟨172233000,178251000⟩,⟨69621000,79680000⟩,⟨179730000,183873000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_040Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_041Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨64,67⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,77⟩,true,0⟩,⟨⟨77,78⟩,true,0⟩,⟨⟨78,80⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩,⟨⟨81,84⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,67⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_041 : Block grid 14 7 41 42 133 :=
  single grid 14 7 41 133 ⟨1310720000,⟨1308180000,1310380000⟩,⟨32100000,80420000⟩,⟨174507000,180234000⟩,⟨71871000,81882000⟩,⟨178740000,183003000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_041Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_042Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨72,74⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩,⟨⟨74,76⟩,true,0⟩,⟨⟨76,79⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩,⟨⟨72,77⟩,true,0⟩,⟨⟨77,83⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,68⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_042 : Block grid 14 7 42 43 133 :=
  single grid 14 7 42 133 ⟨1310720000,⟨1310260000,1310720000⟩,⟨-16140000,32220000⟩,⟨176676000,182109000⟩,⟨74112000,84069000⟩,⟨177720000,182109000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_042Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_043Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨70,73⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨73,75⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩,⟨⟨71,76⟩,true,0⟩,⟨⟨76,82⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,69⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_043 : Block grid 14 7 43 44 132 :=
  single grid 14 7 43 132 ⟨1310720000,⟨1309080000,1310680000⟩,⟨-64360000,-16020000⟩,⟨178740000,183873000⟩,⟨76341000,86244000⟩,⟨176676000,181185000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_043Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_044Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,69⟩,true,0⟩,⟨⟨69,72⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨72,74⟩,true,0⟩,⟨⟨74,77⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,81⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,true,0⟩,⟨⟨66,77⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_044 : Block grid 14 7 44 45 131 :=
  single grid 14 7 44 131 ⟨1310720000,⟨1305820000,1309200000⟩,⟨-112500000,-64240000⟩,⟨180696000,185526000⟩,⟨78558000,88404000⟩,⟨175605000,180234000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_044Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_045Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨66,68⟩,true,0⟩,⟨⟨68,71⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨71,73⟩,true,0⟩,⟨⟨73,76⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩,⟨⟨70,75⟩,true,0⟩,⟨⟨75,80⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨61,70⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_045 : Block grid 14 7 45 46 130 :=
  single grid 14 7 45 130 ⟨1310720000,⟨1300800000,1305940000⟩,⟨-160500000,-112380000⟩,⟨182541000,187068000⟩,⟨80766000,90552000⟩,⟨174507000,179256000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_045Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_046Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩,⟨⟨67,70⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩,⟨⟨70,72⟩,true,0⟩,⟨⟨72,75⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,true,0⟩,⟨⟨74,79⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_046 : Block grid 14 7 46 47 129 :=
  single grid 14 7 46 129 ⟨1310720000,⟨1294000000,1300920000⟩,⟨-208260000,-160380000⟩,⟨184278000,188496000⟩,⟨82959000,92688000⟩,⟨173382000,178251000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_046Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_047Parts : List Piece :=
  [⟨8790016,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨64,66⟩,true,0⟩,⟨⟨66,69⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨71,74⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩,⟨⟨75,78⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_047 : Block grid 14 7 47 48 127 :=
  single grid 14 7 47 127 ⟨1310720000,⟨1285460000,1294120000⟩,⟨-255760000,-208140000⟩,⟨185904000,189813000⟩,⟨85140000,94809000⟩,⟨172233000,177219000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_047Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_048Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨65,68⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨70,73⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩,⟨⟨74,77⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_048 : Block grid 14 7 48 49 126 :=
  single grid 14 7 48 126 ⟨1310720000,⟨1275180000,1285580000⟩,⟨-302900000,-255640000⟩,⟨187416000,191013000⟩,⟨87306000,96915000⟩,⟨171057000,176163000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_048Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_049Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩,⟨⟨64,67⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,69⟩,true,0⟩,⟨⟨69,72⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩,⟨⟨73,76⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_049 : Block grid 14 7 49 50 126 :=
  single grid 14 7 49 126 ⟨1310720000,⟨1263180000,1275300000⟩,⟨-349640000,-302780000⟩,⟨188817000,192099000⟩,⟨89463000,99006000⟩,⟨169854000,175077000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_049Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_050Parts : List Piece :=
  [⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩,⟨⟨63,66⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨62,66⟩,true,0⟩,⟨⟨68,71⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_050 : Block grid 14 7 50 51 123 :=
  single grid 14 7 50 123 ⟨1310720000,⟨1249440000,1263300000⟩,⟨-395900000,-349520000⟩,⟨190104000,193068000⟩,⟨91605000,101085000⟩,⟨168627000,173967000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_050Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_051Parts : List Piece :=
  [⟨8790016,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,65⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩,⟨⟨61,65⟩,true,0⟩,⟨⟨65,67⟩,true,0⟩,⟨⟨68,70⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩],[⟨⟨0,80⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_051 : Block grid 14 7 51 52 122 :=
  single grid 14 7 51 122 ⟨1310720000,⟨1234040000,1249560000⟩,⟨-441620000,-395780000⟩,⟨191277000,193923000⟩,⟨93732000,103146000⟩,⟨167373000,172827000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_051Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_052Parts : List Piece :=
  [⟨8790016,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,64⟩,true,0⟩,⟨⟨64,66⟩,true,0⟩,⟨⟨67,69⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩],[⟨⟨0,79⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_052 : Block grid 14 7 52 53 121 :=
  single grid 14 7 52 121 ⟨1310720000,⟨1216940000,1234160000⟩,⟨-486740000,-441500000⟩,⟨192336000,194661000⟩,⟨95847000,105192000⟩,⟨166095000,171666000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_052Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_053Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,65⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨67,68⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩],[⟨⟨0,78⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_053 : Block grid 14 7 53 54 120 :=
  single grid 14 7 53 120 ⟨1310720000,⟨1198200000,1217060000⟩,⟨-531200000,-486620000⟩,⟨193275000,195282000⟩,⟨97944000,107223000⟩,⟨164790000,170475000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_053Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_054Parts : List Piece :=
  [⟨8790016,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,66⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩],[⟨⟨0,70⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩],[⟨⟨0,78⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_054 : Block grid 14 7 54 55 117 :=
  single grid 14 7 54 117 ⟨1310720000,⟨1177840000,1198320000⟩,⟨-574960000,-531080000⟩,⟨194100000,195783000⟩,⟨100029000,109236000⟩,⟨163464000,169260000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_054Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_055Parts : List Piece :=
  [⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_055 : Block grid 14 7 55 56 114 :=
  single grid 14 7 55 114 ⟨1310720000,⟨1155880000,1177960000⟩,⟨-617920000,-574840000⟩,⟨194808000,196167000⟩,⟨102099000,111234000⟩,⟨162111000,168021000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_055Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_056Parts : List Piece :=
  [⟨4395008,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩],[⟨⟨0,68⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_056 : Block grid 14 7 56 57 114 :=
  single grid 14 7 56 114 ⟨1310720000,⟨1132360000,1156000000⟩,⟨-660040000,-617800000⟩,⟨195399000,196434000⟩,⟨104154000,113217000⟩,⟨160734000,166755000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_056Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_057Parts : List Piece :=
  [⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_057 : Block grid 14 7 57 58 111 :=
  single grid 14 7 57 111 ⟨1310720000,⟨1107300000,1132480000⟩,⟨-701280000,-659920000⟩,⟨195873000,196581000⟩,⟨106191000,115179000⟩,⟨159333000,165465000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_057Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_058Parts : List Piece :=
  [⟨4395008,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩],[⟨⟨0,67⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_058 : Block grid 14 7 58 59 109 :=
  single grid 14 7 58 109 ⟨1310720000,⟨1080740000,1107420000⟩,⟨-741560000,-701160000⟩,⟨196227000,196608000⟩,⟨108213000,117126000⟩,⟨157908000,164148000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_058Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_059Parts : List Piece :=
  [⟨4395008,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩,⟨⟨46,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,61⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩],[⟨⟨0,66⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_059 : Block grid 14 7 59 60 108 :=
  single grid 14 7 59 108 ⟨1310720000,⟨1052720000,1080860000⟩,⟨-780840000,-741440000⟩,⟨196464000,196608000⟩,⟨110220000,119055000⟩,⟨156456000,162807000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_059Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_060Parts : List Piece :=
  [⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_060 : Block grid 14 7 60 61 105 :=
  single grid 14 7 60 105 ⟨1310720000,⟨1023260000,1052840000⟩,⟨-819060000,-780720000⟩,⟨196299000,196608000⟩,⟨112209000,120966000⟩,⟨154986000,161442000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_060Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_061Parts : List Piece :=
  [⟨4395008,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,59⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_061 : Block grid 14 7 61 62 104 :=
  single grid 14 7 61 104 ⟨1310720000,⟨992420000,1023380000⟩,⟨-856180000,-818940000⟩,⟨195972000,196602000⟩,⟨114183000,122859000⟩,⟨153489000,160053000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_061Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_062Parts : List Piece :=
  [⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩,⟨⟨46,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_062 : Block grid 14 7 62 63 101 :=
  single grid 14 7 62 101 ⟨1310720000,⟨960240000,992540000⟩,⟨-892120000,-856060000⟩,⟨195528000,196482000⟩,⟨116139000,124734000⟩,⟨151971000,158640000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_062Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_063Parts : List Piece :=
  [⟨4395008,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨45,47⟩,true,0⟩,⟨⟨48,49⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,56⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_063 : Block grid 14 7 63 64 99 :=
  single grid 14 7 63 99 ⟨1310720000,⟨926740000,960360000⟩,⟨-926860000,-892000000⟩,⟨194967000,196245000⟩,⟨118077000,126591000⟩,⟨150429000,157203000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_063Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_0 : Block grid 14 7 32 34 274 :=
  SexticBands.join (i:=32) (j:=33) (k:=34) (u:=138) (v:=136) r014_007_032 r014_007_033
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_1 : Block grid 14 7 34 36 270 :=
  SexticBands.join (i:=34) (j:=35) (k:=36) (u:=135) (v:=135) r014_007_034 r014_007_035
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_2 : Block grid 14 7 36 38 269 :=
  SexticBands.join (i:=36) (j:=37) (k:=38) (u:=135) (v:=134) r014_007_036 r014_007_037
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_3 : Block grid 14 7 38 40 269 :=
  SexticBands.join (i:=38) (j:=39) (k:=40) (u:=134) (v:=135) r014_007_038 r014_007_039
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_4 : Block grid 14 7 40 42 267 :=
  SexticBands.join (i:=40) (j:=41) (k:=42) (u:=134) (v:=133) r014_007_040 r014_007_041
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_5 : Block grid 14 7 42 44 265 :=
  SexticBands.join (i:=42) (j:=43) (k:=44) (u:=133) (v:=132) r014_007_042 r014_007_043
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_6 : Block grid 14 7 44 46 261 :=
  SexticBands.join (i:=44) (j:=45) (k:=46) (u:=131) (v:=130) r014_007_044 r014_007_045
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_7 : Block grid 14 7 46 48 256 :=
  SexticBands.join (i:=46) (j:=47) (k:=48) (u:=129) (v:=127) r014_007_046 r014_007_047
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_8 : Block grid 14 7 48 50 252 :=
  SexticBands.join (i:=48) (j:=49) (k:=50) (u:=126) (v:=126) r014_007_048 r014_007_049
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_9 : Block grid 14 7 50 52 245 :=
  SexticBands.join (i:=50) (j:=51) (k:=52) (u:=123) (v:=122) r014_007_050 r014_007_051
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_10 : Block grid 14 7 52 54 241 :=
  SexticBands.join (i:=52) (j:=53) (k:=54) (u:=121) (v:=120) r014_007_052 r014_007_053
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_11 : Block grid 14 7 54 56 231 :=
  SexticBands.join (i:=54) (j:=55) (k:=56) (u:=117) (v:=114) r014_007_054 r014_007_055
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_12 : Block grid 14 7 56 58 225 :=
  SexticBands.join (i:=56) (j:=57) (k:=58) (u:=114) (v:=111) r014_007_056 r014_007_057
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_13 : Block grid 14 7 58 60 217 :=
  SexticBands.join (i:=58) (j:=59) (k:=60) (u:=109) (v:=108) r014_007_058 r014_007_059
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_14 : Block grid 14 7 60 62 209 :=
  SexticBands.join (i:=60) (j:=61) (k:=62) (u:=105) (v:=104) r014_007_060 r014_007_061
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_0_15 : Block grid 14 7 62 64 200 :=
  SexticBands.join (i:=62) (j:=63) (k:=64) (u:=101) (v:=99) r014_007_062 r014_007_063
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_1_0 : Block grid 14 7 32 36 544 :=
  SexticBands.join (i:=32) (j:=34) (k:=36) (u:=274) (v:=270) partA014W007R032_0_0 partA014W007R032_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_1_1 : Block grid 14 7 36 40 538 :=
  SexticBands.join (i:=36) (j:=38) (k:=40) (u:=269) (v:=269) partA014W007R032_0_2 partA014W007R032_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_1_2 : Block grid 14 7 40 44 532 :=
  SexticBands.join (i:=40) (j:=42) (k:=44) (u:=267) (v:=265) partA014W007R032_0_4 partA014W007R032_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_1_3 : Block grid 14 7 44 48 517 :=
  SexticBands.join (i:=44) (j:=46) (k:=48) (u:=261) (v:=256) partA014W007R032_0_6 partA014W007R032_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_1_4 : Block grid 14 7 48 52 497 :=
  SexticBands.join (i:=48) (j:=50) (k:=52) (u:=252) (v:=245) partA014W007R032_0_8 partA014W007R032_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_1_5 : Block grid 14 7 52 56 472 :=
  SexticBands.join (i:=52) (j:=54) (k:=56) (u:=241) (v:=231) partA014W007R032_0_10 partA014W007R032_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_1_6 : Block grid 14 7 56 60 442 :=
  SexticBands.join (i:=56) (j:=58) (k:=60) (u:=225) (v:=217) partA014W007R032_0_12 partA014W007R032_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_1_7 : Block grid 14 7 60 64 409 :=
  SexticBands.join (i:=60) (j:=62) (k:=64) (u:=209) (v:=200) partA014W007R032_0_14 partA014W007R032_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_2_0 : Block grid 14 7 32 40 1082 :=
  SexticBands.join (i:=32) (j:=36) (k:=40) (u:=544) (v:=538) partA014W007R032_1_0 partA014W007R032_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_2_1 : Block grid 14 7 40 48 1049 :=
  SexticBands.join (i:=40) (j:=44) (k:=48) (u:=532) (v:=517) partA014W007R032_1_2 partA014W007R032_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_2_2 : Block grid 14 7 48 56 969 :=
  SexticBands.join (i:=48) (j:=52) (k:=56) (u:=497) (v:=472) partA014W007R032_1_4 partA014W007R032_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_2_3 : Block grid 14 7 56 64 851 :=
  SexticBands.join (i:=56) (j:=60) (k:=64) (u:=442) (v:=409) partA014W007R032_1_6 partA014W007R032_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_3_0 : Block grid 14 7 32 48 2131 :=
  SexticBands.join (i:=32) (j:=40) (k:=48) (u:=1082) (v:=1049) partA014W007R032_2_0 partA014W007R032_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_3_1 : Block grid 14 7 48 64 1820 :=
  SexticBands.join (i:=48) (j:=56) (k:=64) (u:=969) (v:=851) partA014W007R032_2_2 partA014W007R032_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R032_4_0 : Block grid 14 7 32 64 3951 :=
  SexticBands.join (i:=32) (j:=48) (k:=64) (u:=2131) (v:=1820) partA014W007R032_3_0 partA014W007R032_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA014W007R032 : Block grid 14 7 32 64 3951 := partA014W007R032_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_000Parts : List Piece :=
  [⟨17580032,[⟨⟨50,57⟩,false,17580032⟩,⟨⟨63,70⟩,false,17580032⟩,⟨⟨76,83⟩,false,17580032⟩],[⟨⟨9,98⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨62,63⟩,false,26370048⟩,⟨⟨63,64⟩,false,26370048⟩],[⟨⟨6,57⟩,false,0⟩,⟨⟨57,82⟩,false,0⟩,⟨⟨82,95⟩,false,0⟩,⟨⟨95,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨106,107⟩,false,0⟩,⟨⟨107,108⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨6,59⟩,false,0⟩,⟨⟨59,85⟩,false,0⟩,⟨⟨85,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩,⟨⟨110,112⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨6,61⟩,false,0⟩,⟨⟨61,88⟩,false,0⟩,⟨⟨88,102⟩,false,0⟩,⟨⟨102,109⟩,false,0⟩,⟨⟨109,112⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_000 : Block grid 14 7 0 1 104 :=
  single grid 14 7 0 104 ⟨1310720000,⟨-60000,48300000⟩,⟨1309760000,1310720000⟩,⟨16857000,30048000⟩,⟨-25272000,-14454000⟩,⟨194967000,196083000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_000Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_001Parts : List Piece :=
  [⟨17580032,[⟨⟨50,57⟩,false,17580032⟩,⟨⟨57,63⟩,false,17580032⟩,⟨⟨63,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩,⟨⟨79,83⟩,false,17580032⟩],[⟨⟨10,98⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,2⟩,true,0⟩,⟨⟨56,57⟩,false,26370048⟩,⟨⟨57,58⟩,false,26370048⟩,⟨⟨58,59⟩,false,26370048⟩,⟨⟨59,60⟩,false,26370048⟩,⟨⟨60,61⟩,false,26370048⟩,⟨⟨61,62⟩,false,26370048⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨7,57⟩,false,0⟩,⟨⟨57,82⟩,false,0⟩,⟨⟨82,95⟩,false,0⟩,⟨⟨95,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩,⟨⟨106,107⟩,false,0⟩,⟨⟨107,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,2⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩,⟨⟨108,110⟩,false,0⟩,⟨⟨111,112⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩,⟨⟨86,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩,⟨⟨107,111⟩,false,0⟩,⟨⟨113,115⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_001 : Block grid 14 7 1 2 115 :=
  single grid 14 7 1 115 ⟨1310720000,⟨48180000,96480000⟩,⟨1307100000,1309880000⟩,⟨21660000,34809000⟩,⟨-22878000,-12045000⟩,⟨195264000,196245000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_001Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_002Parts : List Piece :=
  [⟨17580032,[⟨⟨50,57⟩,false,17580032⟩,⟨⟨57,63⟩,false,17580032⟩,⟨⟨63,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨12,98⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,4⟩,true,0⟩,⟨⟨58,62⟩,false,21975040⟩,⟨⟨64,67⟩,false,21975040⟩,⟨⟨67,71⟩,false,21975040⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩,⟨⟨109,110⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩,⟨⟨108,110⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩,⟨⟨86,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩,⟨⟨107,111⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_002 : Block grid 14 7 2 3 117 :=
  single grid 14 7 2 117 ⟨1310720000,⟨96360000,144520000⟩,⟨1302660000,1307220000⟩,⟨26448000,39546000⟩,⟨-20478000,-9636000⟩,⟨195528000,196380000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_002Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_003Parts : List Piece :=
  [⟨17580032,[⟨⟨0,7⟩,true,0⟩,⟨⟨51,57⟩,false,17580032⟩,⟨⟨57,63⟩,false,17580032⟩,⟨⟨63,69⟩,false,17580032⟩,⟨⟨69,75⟩,false,17580032⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨13,98⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,10⟩,true,0⟩,⟨⟨63,67⟩,false,21975040⟩,⟨⟨67,71⟩,false,21975040⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨103,107⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,28⟩,false,0⟩,⟨⟨28,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩,⟨⟨105,108⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩,⟨⟨86,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_003 : Block grid 14 7 3 4 119 :=
  single grid 14 7 3 119 ⟨1310720000,⟨144400000,192380000⟩,⟨1296460000,1302780000⟩,⟨31221000,44262000⟩,⟨-18078000,-7227000⟩,⟨195765000,196482000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_003Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_004Parts : List Piece :=
  [⟨17580032,[⟨⟨0,9⟩,true,0⟩,⟨⟨52,58⟩,false,17580032⟩,⟨⟨58,64⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩,⟨⟨76,82⟩,false,17580032⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨20,31⟩,false,0⟩,⟨⟨31,53⟩,false,0⟩,⟨⟨53,97⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,12⟩,true,0⟩,⟨⟨66,70⟩,false,21975040⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨103,107⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨105,109⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩,⟨⟨104,107⟩,false,0⟩,⟨⟨107,109⟩,false,0⟩,⟨⟨109,111⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩,⟨⟨86,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_004 : Block grid 14 7 4 5 120 :=
  single grid 14 7 4 120 ⟨1310720000,⟨192260000,239960000⟩,⟨1288500000,1296580000⟩,⟨35976000,48948000⟩,⟨-15675000,-4815000⟩,⟨195972000,196557000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_004Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_005Parts : List Piece :=
  [⟨17580032,[⟨⟨0,11⟩,true,0⟩,⟨⟨52,58⟩,false,17580032⟩,⟨⟨58,64⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,97⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,14⟩,true,0⟩,⟨⟨59,63⟩,false,21975040⟩,⟨⟨63,67⟩,false,21975040⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨107,109⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩,⟨⟨104,107⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩,⟨⟨86,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_005 : Block grid 14 7 5 6 122 :=
  single grid 14 7 5 122 ⟨1310720000,⟨239840000,287240000⟩,⟨1278800000,1288620000⟩,⟨40710000,53607000⟩,⟨-13269000,-2403000⟩,⟨196149000,196602000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_005Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_006Parts : List Piece :=
  [⟨17580032,[⟨⟨0,12⟩,true,0⟩,⟨⟨53,59⟩,false,17580032⟩,⟨⟨59,64⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,76⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,97⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,16⟩,true,0⟩,⟨⟨59,62⟩,false,21975040⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩,⟨⟨105,107⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨105,107⟩,false,0⟩,⟨⟨107,109⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩,⟨⟨104,107⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,28⟩,false,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩,⟨⟨86,100⟩,false,0⟩,⟨⟨100,107⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_006 : Block grid 14 7 6 7 125 :=
  single grid 14 7 6 125 ⟨1310720000,⟨287120000,334100000⟩,⟨1267360000,1278920000⟩,⟨45417000,58233000⟩,⟨-10860000,9000⟩,⟨196299000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_006Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_007Parts : List Piece :=
  [⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨53,59⟩,false,17580032⟩,⟨⟨59,64⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,75⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,97⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,18⟩,true,0⟩,⟨⟨59,62⟩,false,21975040⟩],[⟨⟨0,26⟩,false,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨105,107⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩,⟨⟨104,107⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,57⟩,false,0⟩,⟨⟨57,85⟩,false,0⟩,⟨⟨85,99⟩,false,0⟩,⟨⟨99,106⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_007 : Block grid 14 7 7 8 126 :=
  single grid 14 7 7 126 ⟨1310720000,⟨333980000,380540000⟩,⟨1254220000,1267480000⟩,⟨50097000,62823000⟩,⟨-8451000,2421000⟩,⟨196416000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_007Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_008Parts : List Piece :=
  [⟨17580032,[⟨⟨0,16⟩,true,0⟩,⟨⟨53,59⟩,false,17580032⟩,⟨⟨59,64⟩,false,17580032⟩,⟨⟨64,70⟩,false,17580032⟩,⟨⟨70,75⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,97⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,19⟩,true,0⟩,⟨⟨63,66⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨102,106⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩,⟨⟨105,107⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩,⟨⟨97,104⟩,false,0⟩,⟨⟨104,107⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,57⟩,false,0⟩,⟨⟨57,85⟩,false,0⟩,⟨⟨85,99⟩,false,0⟩,⟨⟨99,106⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_008 : Block grid 14 7 8 9 127 :=
  single grid 14 7 8 127 ⟨1310720000,⟨380420000,426440000⟩,⟨1239360000,1254340000⟩,⟨54750000,67377000⟩,⟨-6039000,4833000⟩,⟨196506000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_008Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_009Parts : List Piece :=
  [⟨17580032,[⟨⟨0,17⟩,true,0⟩,⟨⟨59,64⟩,false,17580032⟩,⟨⟨64,69⟩,false,17580032⟩,⟨⟨69,74⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,96⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,21⟩,true,0⟩,⟨⟨67,69⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,57⟩,false,0⟩,⟨⟨57,85⟩,false,0⟩,⟨⟨85,99⟩,false,0⟩,⟨⟨99,106⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_009 : Block grid 14 7 9 10 128 :=
  single grid 14 7 9 128 ⟨1310720000,⟨426320000,471780000⟩,⟨1222820000,1239480000⟩,⟨59367000,71889000⟩,⟨-3627000,7245000⟩,⟨196464000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_009Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_010Parts : List Piece :=
  [⟨17580032,[⟨⟨0,19⟩,true,0⟩,⟨⟨60,65⟩,false,17580032⟩,⟨⟨65,70⟩,false,17580032⟩,⟨⟨70,75⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,true,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,96⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,22⟩,true,0⟩,⟨⟨67,69⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨106,108⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩,⟨⟨103,106⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,57⟩,false,0⟩,⟨⟨57,85⟩,false,0⟩,⟨⟨85,99⟩,false,0⟩,⟨⟨99,106⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_010 : Block grid 14 7 10 11 130 :=
  single grid 14 7 10 130 ⟨1310720000,⟨471660000,516460000⟩,⟨1204640000,1222940000⟩,⟨63948000,76359000⟩,⟨-1215000,9654000⟩,⟨196362000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_010Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_011Parts : List Piece :=
  [⟨17580032,[⟨⟨0,21⟩,true,0⟩,⟨⟨55,60⟩,false,17580032⟩,⟨⟨64,69⟩,false,17580032⟩,⟨⟨69,74⟩,false,17580032⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,true,0⟩,⟨⟨24,48⟩,false,0⟩,⟨⟨48,96⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,24⟩,true,0⟩,⟨⟨65,67⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨105,109⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_011 : Block grid 14 7 11 12 131 :=
  single grid 14 7 11 131 ⟨1310720000,⟨516340000,560460000⟩,⟨1184800000,1204760000⟩,⟨68490000,80784000⟩,⟨1197000,12063000⟩,⟨196227000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_011Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_012Parts : List Piece :=
  [⟨17580032,[⟨⟨0,22⟩,true,0⟩,⟨⟨56,61⟩,false,17580032⟩,⟨⟨61,65⟩,false,17580032⟩,⟨⟨65,70⟩,false,17580032⟩,⟨⟨70,74⟩,false,17580032⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,true,0⟩,⟨⟨23,47⟩,false,0⟩,⟨⟨47,95⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,25⟩,true,0⟩,⟨⟨67,68⟩,false,21975040⟩,⟨⟨68,69⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨105,107⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_012 : Block grid 14 7 12 13 132 :=
  single grid 14 7 12 132 ⟨1310720000,⟨560340000,603680000⟩,⟨1163380000,1184920000⟩,⟨72993000,85158000⟩,⟨3609000,14472000⟩,⟨196065000,196581000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_012Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_013Parts : List Piece :=
  [⟨17580032,[⟨⟨0,24⟩,true,0⟩,⟨⟨57,61⟩,false,17580032⟩,⟨⟨61,65⟩,false,17580032⟩,⟨⟨65,69⟩,false,17580032⟩,⟨⟨69,73⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,47⟩,false,0⟩,⟨⟨47,95⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,26⟩,true,0⟩,⟨⟨65,66⟩,false,21975040⟩,⟨⟨66,67⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩,⟨⟨98,101⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩,⟨⟨103,104⟩,false,0⟩,⟨⟨104,105⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩,⟨⟨100,103⟩,false,0⟩,⟨⟨103,105⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩,⟨⟨102,105⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_013 : Block grid 14 7 13 14 133 :=
  single grid 14 7 13 133 ⟨1310720000,⟨603560000,646100000⟩,⟨1140380000,1163500000⟩,⟨77451000,89481000⟩,⟨6021000,16875000⟩,⟨195873000,196524000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_013Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_014Parts : List Piece :=
  [⟨17580032,[⟨⟨0,25⟩,true,0⟩,⟨⟨57,61⟩,false,17580032⟩,⟨⟨61,65⟩,false,17580032⟩,⟨⟨65,69⟩,false,17580032⟩,⟨⟨69,73⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,29⟩,true,0⟩,⟨⟨29,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,94⟩,false,0⟩]⟩,
   ⟨21975040,[⟨⟨0,27⟩,true,0⟩,⟨⟨62,63⟩,false,21975040⟩,⟨⟨63,64⟩,false,21975040⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩,⟨⟨102,104⟩,false,0⟩]⟩,
   ⟨26370048,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩,⟨⟨99,102⟩,false,0⟩,⟨⟨104,106⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩,⟨⟨101,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,56⟩,false,0⟩,⟨⟨56,84⟩,false,0⟩,⟨⟨84,98⟩,false,0⟩,⟨⟨98,105⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_014 : Block grid 14 7 14 15 133 :=
  single grid 14 7 14 133 ⟨1310720000,⟨645980000,687640000⟩,⟨1115820000,1140500000⟩,⟨81864000,93750000⟩,⟨8433000,19278000⟩,⟨195651000,196434000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_014Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_015Parts : List Piece :=
  [⟨17580032,[⟨⟨0,27⟩,true,0⟩,⟨⟨58,62⟩,false,17580032⟩,⟨⟨65,69⟩,false,17580032⟩,⟨⟨69,72⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,94⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,52⟩,false,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,97⟩,false,0⟩,⟨⟨97,100⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩,⟨⟨103,104⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_015 : Block grid 14 7 15 16 132 :=
  single grid 14 7 15 132 ⟨1310720000,⟨687520000,728240000⟩,⟨1089760000,1115940000⟩,⟨86226000,97962000⟩,⟨10842000,21678000⟩,⟨195399000,196317000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_015Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_016Parts : List Piece :=
  [⟨17580032,[⟨⟨0,28⟩,true,0⟩,⟨⟨62,65⟩,false,17580032⟩,⟨⟨65,69⟩,false,17580032⟩,⟨⟨69,72⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨101,103⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,83⟩,false,0⟩,⟨⟨83,97⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_016 : Block grid 14 7 16 17 131 :=
  single grid 14 7 16 131 ⟨1310720000,⟨728120000,767860000⟩,⟨1062220000,1089880000⟩,⟨90534000,102117000⟩,⟨13251000,24075000⟩,⟨195120000,196167000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_016Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_017Parts : List Piece :=
  [⟨17580032,[⟨⟨0,30⟩,true,0⟩,⟨⟨63,66⟩,false,17580032⟩,⟨⟨66,69⟩,false,17580032⟩,⟨⟨69,72⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩,⟨⟨90,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_017 : Block grid 14 7 17 18 132 :=
  single grid 14 7 17 132 ⟨1310720000,⟨767740000,806440000⟩,⟨1033240000,1062340000⟩,⟨94791000,106209000⟩,⟨15657000,26466000⟩,⟨194808000,195990000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_017Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_018Parts : List Piece :=
  [⟨17580032,[⟨⟨0,31⟩,true,0⟩,⟨⟨60,62⟩,false,17580032⟩,⟨⟨62,64⟩,false,17580032⟩,⟨⟨64,67⟩,false,17580032⟩,⟨⟨67,70⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,true,0⟩,⟨⟨46,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,false,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_018 : Block grid 14 7 18 19 132 :=
  single grid 14 7 18 132 ⟨1310720000,⟨806320000,843940000⟩,⟨1002860000,1033360000⟩,⟨98988000,110238000⟩,⟨18060000,28857000⟩,⟨194469000,195783000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_018Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_019Parts : List Piece :=
  [⟨17580032,[⟨⟨0,33⟩,true,0⟩,⟨⟨60,62⟩,false,17580032⟩,⟨⟨63,65⟩,false,17580032⟩,⟨⟨66,68⟩,false,17580032⟩,⟨⟨68,70⟩,false,17580032⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,true,0⟩,⟨⟨46,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,51⟩,true,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩,⟨⟨89,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_019 : Block grid 14 7 19 20 133 :=
  single grid 14 7 19 133 ⟨1310720000,⟨843820000,880280000⟩,⟨971100000,1002980000⟩,⟨103128000,114201000⟩,⟨20460000,31239000⟩,⟨194100000,195546000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_019Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_020Parts : List Piece :=
  [⟨17580032,[⟨⟨0,34⟩,true,0⟩,⟨⟨62,64⟩,false,17580032⟩,⟨⟨65,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩,⟨⟨68,69⟩,false,17580032⟩,⟨⟨69,70⟩,false,17580032⟩,⟨⟨70,71⟩,false,17580032⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,45⟩,true,0⟩,⟨⟨45,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,34⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨99,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_020 : Block grid 14 7 20 21 133 :=
  single grid 14 7 20 133 ⟨1310720000,⟨880160000,915420000⟩,⟨938060000,971220000⟩,⟨107205000,118095000⟩,⟨22860000,33621000⟩,⟨193704000,195282000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_020Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_021Parts : List Piece :=
  [⟨17580032,[⟨⟨0,35⟩,true,0⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,63⟩,false,17580032⟩,⟨⟨63,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩,⟨⟨65,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩,⟨⟨67,68⟩,false,17580032⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,45⟩,true,0⟩,⟨⟨45,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_021 : Block grid 14 7 21 22 133 :=
  single grid 14 7 21 133 ⟨1310720000,⟨915300000,949340000⟩,⟨903720000,938180000⟩,⟨111216000,121917000⟩,⟨25254000,35994000⟩,⟨193275000,194985000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_021Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_022Parts : List Piece :=
  [⟨17580032,[⟨⟨0,37⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,45⟩,true,0⟩,⟨⟨45,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,37⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_022 : Block grid 14 7 22 23 135 :=
  single grid 14 7 22 135 ⟨1310720000,⟨949220000,981960000⟩,⟨868180000,903840000⟩,⟨115161000,125664000⟩,⟨27645000,38364000⟩,⟨192819000,194661000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_022Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_023Parts : List Piece :=
  [⟨17580032,[⟨⟨0,38⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,44⟩,true,0⟩,⟨⟨44,89⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_023 : Block grid 14 7 23 24 135 :=
  single grid 14 7 23 135 ⟨1310720000,⟨981840000,1013260000⟩,⟨831440000,868300000⟩,⟨119037000,129339000⟩,⟨30030000,40728000⟩,⟨192336000,194307000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_023Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_024Parts : List Piece :=
  [⟨17580032,[⟨⟨0,39⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,44⟩,true,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_024 : Block grid 14 7 24 25 135 :=
  single grid 14 7 24 135 ⟨1310720000,⟨1013140000,1043160000⟩,⟨793580000,831560000⟩,⟨122841000,132933000⟩,⟨32412000,43086000⟩,⟨191820000,193923000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_024Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_025Parts : List Piece :=
  [⟨17580032,[⟨⟨0,40⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,44⟩,true,0⟩,⟨⟨44,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_025 : Block grid 14 7 25 26 136 :=
  single grid 14 7 25 136 ⟨1310720000,⟨1043040000,1071680000⟩,⟨754660000,793700000⟩,⟨126573000,136449000⟩,⟨34791000,45435000⟩,⟨191277000,193512000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_025Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_026Parts : List Piece :=
  [⟨17580032,[⟨⟨0,42⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,43⟩,true,0⟩,⟨⟨43,87⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,42⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_026 : Block grid 14 7 26 27 137 :=
  single grid 14 7 26 137 ⟨1310720000,⟨1071560000,1098720000⟩,⟨714700000,754780000⟩,⟨130227000,139881000⟩,⟨37161000,47778000⟩,⟨190704000,193068000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_026Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_027Parts : List Piece :=
  [⟨17580032,[⟨⟨0,43⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_027 : Block grid 14 7 27 28 137 :=
  single grid 14 7 27 137 ⟨1310720000,⟨1098600000,1124300000⟩,⟨673780000,714820000⟩,⟨133800000,143229000⟩,⟨39528000,50115000⟩,⟨190104000,192600000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_027Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_028Parts : List Piece :=
  [⟨17580032,[⟨⟨0,44⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,true,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_028 : Block grid 14 7 28 29 137 :=
  single grid 14 7 28 137 ⟨1310720000,⟨1124180000,1148340000⟩,⟨631940000,673900000⟩,⟨137295000,146493000⟩,⟨41889000,52446000⟩,⟨189477000,192099000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_028Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_029Parts : List Piece :=
  [⟨17580032,[⟨⟨0,45⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨94,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,true,0⟩,⟨⟨76,89⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_029 : Block grid 14 7 29 30 138 :=
  single grid 14 7 29 138 ⟨1310720000,⟨1148220000,1170820000⟩,⟨589240000,632060000⟩,⟨140709000,149667000⟩,⟨44244000,54768000⟩,⟨188817000,191571000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_029Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_030Parts : List Piece :=
  [⟨17580032,[⟨⟨0,46⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,84⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩,⟨⟨92,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,88⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_030 : Block grid 14 7 30 31 138 :=
  single grid 14 7 30 138 ⟨1310720000,⟨1170700000,1191720000⟩,⟨545760000,589360000⟩,⟨144036000,152751000⟩,⟨46590000,57081000⟩,⟨188133000,191013000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_030Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r014_007_031Parts : List Piece :=
  [⟨17580032,[⟨⟨0,47⟩,true,0⟩,⟨⟨50,51⟩,true,0⟩,⟨⟨51,52⟩,true,0⟩,⟨⟨52,53⟩,true,0⟩,⟨⟨53,54⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,83⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩,⟨⟨69,81⟩,true,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,true,0⟩,⟨⟨75,88⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r014_007_031 : Block grid 14 7 31 32 138 :=
  single grid 14 7 31 138 ⟨1310720000,⟨1191600000,1211000000⟩,⟨501520000,545880000⟩,⟨147276000,155742000⟩,⟨48930000,59385000⟩,⟨187416000,190428000⟩,⟨0,0⟩⟩
    (by rfl) r014_007_031Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_0 : Block grid 14 7 0 2 219 :=
  SexticBands.join (i:=0) (j:=1) (k:=2) (u:=104) (v:=115) r014_007_000 r014_007_001
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_1 : Block grid 14 7 2 4 236 :=
  SexticBands.join (i:=2) (j:=3) (k:=4) (u:=117) (v:=119) r014_007_002 r014_007_003
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_2 : Block grid 14 7 4 6 242 :=
  SexticBands.join (i:=4) (j:=5) (k:=6) (u:=120) (v:=122) r014_007_004 r014_007_005
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_3 : Block grid 14 7 6 8 251 :=
  SexticBands.join (i:=6) (j:=7) (k:=8) (u:=125) (v:=126) r014_007_006 r014_007_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_4 : Block grid 14 7 8 10 255 :=
  SexticBands.join (i:=8) (j:=9) (k:=10) (u:=127) (v:=128) r014_007_008 r014_007_009
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_5 : Block grid 14 7 10 12 261 :=
  SexticBands.join (i:=10) (j:=11) (k:=12) (u:=130) (v:=131) r014_007_010 r014_007_011
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_6 : Block grid 14 7 12 14 265 :=
  SexticBands.join (i:=12) (j:=13) (k:=14) (u:=132) (v:=133) r014_007_012 r014_007_013
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_7 : Block grid 14 7 14 16 265 :=
  SexticBands.join (i:=14) (j:=15) (k:=16) (u:=133) (v:=132) r014_007_014 r014_007_015
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_8 : Block grid 14 7 16 18 263 :=
  SexticBands.join (i:=16) (j:=17) (k:=18) (u:=131) (v:=132) r014_007_016 r014_007_017
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_9 : Block grid 14 7 18 20 265 :=
  SexticBands.join (i:=18) (j:=19) (k:=20) (u:=132) (v:=133) r014_007_018 r014_007_019
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_10 : Block grid 14 7 20 22 266 :=
  SexticBands.join (i:=20) (j:=21) (k:=22) (u:=133) (v:=133) r014_007_020 r014_007_021
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_11 : Block grid 14 7 22 24 270 :=
  SexticBands.join (i:=22) (j:=23) (k:=24) (u:=135) (v:=135) r014_007_022 r014_007_023
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_12 : Block grid 14 7 24 26 271 :=
  SexticBands.join (i:=24) (j:=25) (k:=26) (u:=135) (v:=136) r014_007_024 r014_007_025
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_13 : Block grid 14 7 26 28 274 :=
  SexticBands.join (i:=26) (j:=27) (k:=28) (u:=137) (v:=137) r014_007_026 r014_007_027
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_14 : Block grid 14 7 28 30 275 :=
  SexticBands.join (i:=28) (j:=29) (k:=30) (u:=137) (v:=138) r014_007_028 r014_007_029
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_0_15 : Block grid 14 7 30 32 276 :=
  SexticBands.join (i:=30) (j:=31) (k:=32) (u:=138) (v:=138) r014_007_030 r014_007_031
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_1_0 : Block grid 14 7 0 4 455 :=
  SexticBands.join (i:=0) (j:=2) (k:=4) (u:=219) (v:=236) partA014W007R000_0_0 partA014W007R000_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_1_1 : Block grid 14 7 4 8 493 :=
  SexticBands.join (i:=4) (j:=6) (k:=8) (u:=242) (v:=251) partA014W007R000_0_2 partA014W007R000_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_1_2 : Block grid 14 7 8 12 516 :=
  SexticBands.join (i:=8) (j:=10) (k:=12) (u:=255) (v:=261) partA014W007R000_0_4 partA014W007R000_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_1_3 : Block grid 14 7 12 16 530 :=
  SexticBands.join (i:=12) (j:=14) (k:=16) (u:=265) (v:=265) partA014W007R000_0_6 partA014W007R000_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_1_4 : Block grid 14 7 16 20 528 :=
  SexticBands.join (i:=16) (j:=18) (k:=20) (u:=263) (v:=265) partA014W007R000_0_8 partA014W007R000_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_1_5 : Block grid 14 7 20 24 536 :=
  SexticBands.join (i:=20) (j:=22) (k:=24) (u:=266) (v:=270) partA014W007R000_0_10 partA014W007R000_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_1_6 : Block grid 14 7 24 28 545 :=
  SexticBands.join (i:=24) (j:=26) (k:=28) (u:=271) (v:=274) partA014W007R000_0_12 partA014W007R000_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_1_7 : Block grid 14 7 28 32 551 :=
  SexticBands.join (i:=28) (j:=30) (k:=32) (u:=275) (v:=276) partA014W007R000_0_14 partA014W007R000_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_2_0 : Block grid 14 7 0 8 948 :=
  SexticBands.join (i:=0) (j:=4) (k:=8) (u:=455) (v:=493) partA014W007R000_1_0 partA014W007R000_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_2_1 : Block grid 14 7 8 16 1046 :=
  SexticBands.join (i:=8) (j:=12) (k:=16) (u:=516) (v:=530) partA014W007R000_1_2 partA014W007R000_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_2_2 : Block grid 14 7 16 24 1064 :=
  SexticBands.join (i:=16) (j:=20) (k:=24) (u:=528) (v:=536) partA014W007R000_1_4 partA014W007R000_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_2_3 : Block grid 14 7 24 32 1096 :=
  SexticBands.join (i:=24) (j:=28) (k:=32) (u:=545) (v:=551) partA014W007R000_1_6 partA014W007R000_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_3_0 : Block grid 14 7 0 16 1994 :=
  SexticBands.join (i:=0) (j:=8) (k:=16) (u:=948) (v:=1046) partA014W007R000_2_0 partA014W007R000_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_3_1 : Block grid 14 7 16 32 2160 :=
  SexticBands.join (i:=16) (j:=24) (k:=32) (u:=1064) (v:=1096) partA014W007R000_2_2 partA014W007R000_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA014W007R000_4_0 : Block grid 14 7 0 32 4154 :=
  SexticBands.join (i:=0) (j:=16) (k:=32) (u:=1994) (v:=2160) partA014W007R000_3_0 partA014W007R000_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA014W007R000 : Block grid 14 7 0 32 4154 := partA014W007R000_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_0_0 : Block grid 14 7 0 64 8105 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4154) (v:=3951) blockA014W007R000 blockA014W007R032
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_0_1 : Block grid 14 7 64 128 4525 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=1755) (v:=2770) blockA014W007R064 blockA014W007R096
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_0_2 : Block grid 14 7 128 192 3510 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3043) (v:=467) blockA014W007R128 blockA014W007R160
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_0_3 : Block grid 14 7 192 256 20 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=20) blockA014W007R192 blockA014W007R224
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_0_4 : Block grid 14 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA014W007R256 blockA014W007R288
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_0_5 : Block grid 14 7 320 384 3044 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=433) (v:=2611) blockA014W007R320 blockA014W007R352
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_0_6 : Block grid 14 7 384 448 3119 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=1690) (v:=1429) blockA014W007R384 blockA014W007R416
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_0_7 : Block grid 14 7 448 512 8134 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4059) (v:=4075) blockA014W007R448 blockA014W007R480
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_1_0 : Block grid 14 7 0 128 12630 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=8105) (v:=4525) Leaf014W007Join_0_0 Leaf014W007Join_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_1_1 : Block grid 14 7 128 256 3530 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3510) (v:=20) Leaf014W007Join_0_2 Leaf014W007Join_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_1_2 : Block grid 14 7 256 384 3044 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=3044) Leaf014W007Join_0_4 Leaf014W007Join_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_1_3 : Block grid 14 7 384 512 11253 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=3119) (v:=8134) Leaf014W007Join_0_6 Leaf014W007Join_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_2_0 : Block grid 14 7 0 256 16160 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=12630) (v:=3530) Leaf014W007Join_1_0 Leaf014W007Join_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_2_1 : Block grid 14 7 256 512 14297 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=3044) (v:=11253) Leaf014W007Join_1_2 Leaf014W007Join_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf014W007Join_3_0 : Block grid 14 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=16160) (v:=14297) Leaf014W007Join_2_0 Leaf014W007Join_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem leaf014_007 : Covered grid 30457 14 7 :=
  .leaf 14 7 30457 (by decide) (by decide) Leaf014W007Join_3_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
