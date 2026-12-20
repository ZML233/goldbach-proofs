import Conjectures.Erdos.P114.M2854
import Conjectures.Erdos.P114.M3080
import Conjectures.Erdos.P114.M3082
import Conjectures.Erdos.P114.M3085
import Conjectures.Erdos.P114.M3089
import Conjectures.Erdos.P114.M3092
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_032Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,68⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,55⟩,true,0⟩,⟨⟨55,64⟩,true,0⟩,⟨⟨64,69⟩,true,0⟩,⟨⟨69,71⟩,true,0⟩,⟨⟨72,74⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩,⟨⟨58,68⟩,true,0⟩,⟨⟨68,73⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,73⟩,true,0⟩,⟨⟨73,78⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,68⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_032 : Block grid 71 7 32 33 126 :=
  single grid 71 7 32 126 ⟨1310720000,⟨1210880000,1228640000⟩,⟨456600000,501640000⟩,⟨184695000,188835000⟩,⟨-16875000,-6021000⟩,⟨195873000,196524000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_032Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_033Parts : List Piece :=
  [⟨4395008,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩,⟨⟨59,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩,⟨⟨66,67⟩,true,0⟩,⟨⟨67,68⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,68⟩,true,0⟩,⟨⟨68,70⟩,true,0⟩,⟨⟨70,73⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,true,0⟩,⟨⟨67,72⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,61⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩,⟨⟨62,72⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,69⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_033 : Block grid 71 7 33 34 125 :=
  single grid 71 7 33 125 ⟨1310720000,⟨1228520000,1244620000⟩,⟨411080000,456720000⟩,⟨186291000,190122000⟩,⟨-14472000,-3609000⟩,⟨196065000,196581000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_033Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_034Parts : List Piece :=
  [⟨4395008,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩,⟨⟨58,62⟩,true,0⟩,⟨⟨62,64⟩,true,0⟩,⟨⟨64,65⟩,true,0⟩,⟨⟨65,66⟩,true,0⟩,⟨⟨66,67⟩,true,0⟩]⟩,
   ⟨8790016,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩,⟨⟨63,67⟩,true,0⟩,⟨⟨69,72⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,true,0⟩,⟨⟨66,71⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,62⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,61⟩,true,0⟩,⟨⟨61,71⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,70⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_034 : Block grid 71 7 34 35 124 :=
  single grid 71 7 34 124 ⟨1310720000,⟨1244500000,1258900000⟩,⟨365000000,411200000⟩,⟨187779000,191295000⟩,⟨-12063000,-1197000⟩,⟨196227000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_034Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_035Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩,⟨⟨64,65⟩,true,0⟩,⟨⟨65,66⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_035 : Block grid 71 7 35 36 120 :=
  single grid 71 7 35 120 ⟨1310720000,⟨1258780000,1271480000⟩,⟨318400000,365120000⟩,⟨189150000,192354000⟩,⟨-9654000,1215000⟩,⟨196362000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_035Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_036Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,63⟩,true,0⟩,⟨⟨63,65⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_036 : Block grid 71 7 36 37 120 :=
  single grid 71 7 36 120 ⟨1310720000,⟨1271360000,1282360000⟩,⟨271400000,318520000⟩,⟨190410000,193293000⟩,⟨-7245000,3627000⟩,⟨196464000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_036Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_037Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨63,64⟩,true,0⟩,⟨⟨64,65⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_037 : Block grid 71 7 37 38 119 :=
  single grid 71 7 37 119 ⟨1310720000,⟨1282240000,1291480000⟩,⟨224020000,271520000⟩,⟨191553000,194118000⟩,⟨-4833000,6039000⟩,⟨196506000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_037Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_038Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨63,64⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_038 : Block grid 71 7 38 39 119 :=
  single grid 71 7 38 119 ⟨1310720000,⟨1291360000,1298840000⟩,⟨176320000,224140000⟩,⟨192582000,194826000⟩,⟨-2421000,8451000⟩,⟨196416000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_038Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_039Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩,⟨⟨61,63⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_039 : Block grid 71 7 39 40 118 :=
  single grid 71 7 39 118 ⟨1310720000,⟨1298720000,1304460000⟩,⟨128400000,176440000⟩,⟨193494000,195417000⟩,⟨-9000,10860000⟩,⟨196299000,196608000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_039Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_040Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_040 : Block grid 71 7 40 41 118 :=
  single grid 71 7 40 118 ⟨1310720000,⟨1304340000,1308300000⟩,⟨80300000,128520000⟩,⟨194289000,195891000⟩,⟨2403000,13269000⟩,⟨196149000,196602000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_040Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_041Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩,⟨⟨57,61⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_041 : Block grid 71 7 41 42 116 :=
  single grid 71 7 41 116 ⟨1310720000,⟨1308180000,1310380000⟩,⟨32100000,80420000⟩,⟨194967000,196245000⟩,⟨4815000,15675000⟩,⟨195972000,196557000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_041Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_042Parts : List Piece :=
  [⟨70320128,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,60⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_042 : Block grid 71 7 42 43 116 :=
  single grid 71 7 42 116 ⟨1310720000,⟨1310260000,1310720000⟩,⟨-16140000,32220000⟩,⟨195528000,196482000⟩,⟨7227000,18078000⟩,⟨195765000,196482000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_042Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_043Parts : List Piece :=
  [⟨70320128,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_043 : Block grid 71 7 43 44 115 :=
  single grid 71 7 43 115 ⟨1310720000,⟨1309080000,1310680000⟩,⟨-64360000,-16020000⟩,⟨195972000,196602000⟩,⟨9636000,20478000⟩,⟨195528000,196380000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_043Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_044Parts : List Piece :=
  [⟨70320128,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,57⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_044 : Block grid 71 7 44 45 114 :=
  single grid 71 7 44 114 ⟨1310720000,⟨1305820000,1309200000⟩,⟨-112500000,-64240000⟩,⟨196299000,196608000⟩,⟨12045000,22878000⟩,⟨195264000,196245000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_044Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_045Parts : List Piece :=
  [⟨70320128,[⟨⟨0,57⟩,true,0⟩],[⟨⟨0,57⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_045 : Block grid 71 7 45 46 113 :=
  single grid 71 7 45 113 ⟨1310720000,⟨1300800000,1305940000⟩,⟨-160500000,-112380000⟩,⟨196464000,196608000⟩,⟨14454000,25272000⟩,⟨194967000,196083000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_045Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_046Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_046 : Block grid 71 7 46 47 111 :=
  single grid 71 7 46 111 ⟨1310720000,⟨1294000000,1300920000⟩,⟨-208260000,-160380000⟩,⟨196227000,196608000⟩,⟨16857000,27663000⟩,⟨194643000,195891000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_046Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_047Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_047 : Block grid 71 7 47 48 111 :=
  single grid 71 7 47 111 ⟨1310720000,⟨1285460000,1294120000⟩,⟨-255760000,-208140000⟩,⟨195873000,196581000⟩,⟨19260000,30048000⟩,⟨194289000,195669000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_047Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_048Parts : List Piece :=
  [⟨70320128,[⟨⟨0,56⟩,true,0⟩],[⟨⟨0,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_048 : Block grid 71 7 48 49 112 :=
  single grid 71 7 48 112 ⟨1310720000,⟨1275180000,1285580000⟩,⟨-302900000,-255640000⟩,⟨195399000,196434000⟩,⟨21660000,32430000⟩,⟨193905000,195417000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_048Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_049Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_049 : Block grid 71 7 49 50 109 :=
  single grid 71 7 49 109 ⟨1310720000,⟨1263180000,1275300000⟩,⟨-349640000,-302780000⟩,⟨194808000,196167000⟩,⟨24057000,34809000⟩,⟨193494000,195138000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_049Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_050Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_050 : Block grid 71 7 50 51 109 :=
  single grid 71 7 50 109 ⟨1310720000,⟨1249440000,1263300000⟩,⟨-395900000,-349520000⟩,⟨194100000,195783000⟩,⟨26448000,37179000⟩,⟨193050000,194826000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_050Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_051Parts : List Piece :=
  [⟨70320128,[⟨⟨0,55⟩,true,0⟩],[⟨⟨0,55⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_051 : Block grid 71 7 51 52 110 :=
  single grid 71 7 51 110 ⟨1310720000,⟨1234040000,1249560000⟩,⟨-441620000,-395780000⟩,⟨193275000,195282000⟩,⟨28839000,39546000⟩,⟨192582000,194487000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_051Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_052Parts : List Piece :=
  [⟨70320128,[⟨⟨0,54⟩,true,0⟩],[⟨⟨0,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_052 : Block grid 71 7 52 53 107 :=
  single grid 71 7 52 107 ⟨1310720000,⟨1216940000,1234160000⟩,⟨-486740000,-441500000⟩,⟨192336000,194661000⟩,⟨31221000,41907000⟩,⟨192081000,194118000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_052Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_053Parts : List Piece :=
  [⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,53⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_053 : Block grid 71 7 53 54 108 :=
  single grid 71 7 53 108 ⟨1310720000,⟨1198200000,1217060000⟩,⟨-531200000,-486620000⟩,⟨191277000,193923000⟩,⟨33603000,44262000⟩,⟨191553000,193722000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_053Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_054Parts : List Piece :=
  [⟨70320128,[⟨⟨0,53⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨54,55⟩,true,0⟩,⟨⟨55,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_054 : Block grid 71 7 54 55 111 :=
  single grid 71 7 54 111 ⟨1310720000,⟨1177840000,1198320000⟩,⟨-574960000,-531080000⟩,⟨190104000,193068000⟩,⟨35976000,46608000⟩,⟨190995000,193293000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_054Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_055Parts : List Piece :=
  [⟨70320128,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_055 : Block grid 71 7 55 56 112 :=
  single grid 71 7 55 112 ⟨1310720000,⟨1155880000,1177960000⟩,⟨-617920000,-574840000⟩,⟨188817000,192099000⟩,⟨38346000,48948000⟩,⟨190410000,192837000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_055Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_056Parts : List Piece :=
  [⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_056 : Block grid 71 7 56 57 111 :=
  single grid 71 7 56 111 ⟨1310720000,⟨1132360000,1156000000⟩,⟨-660040000,-617800000⟩,⟨187416000,191013000⟩,⟨40710000,51282000⟩,⟨189795000,192354000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_056Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_057Parts : List Piece :=
  [⟨70320128,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_057 : Block grid 71 7 57 58 111 :=
  single grid 71 7 57 111 ⟨1310720000,⟨1107300000,1132480000⟩,⟨-701280000,-659920000⟩,⟨185904000,189813000⟩,⟨43068000,53607000⟩,⟨189150000,191838000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_057Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_058Parts : List Piece :=
  [⟨70320128,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩,⟨⟨61,62⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_058 : Block grid 71 7 58 59 112 :=
  single grid 71 7 58 112 ⟨1310720000,⟨1080740000,1107420000⟩,⟨-741560000,-701160000⟩,⟨184278000,188496000⟩,⟨45417000,55923000⟩,⟨188478000,191295000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_058Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_059Parts : List Piece :=
  [⟨70320128,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩,⟨⟨61,62⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_059 : Block grid 71 7 59 60 110 :=
  single grid 71 7 59 110 ⟨1310720000,⟨1052720000,1080860000⟩,⟨-780840000,-741440000⟩,⟨182541000,187068000⟩,⟨47760000,58233000⟩,⟨187779000,190722000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_059Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_060Parts : List Piece :=
  [⟨70320128,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩,⟨⟨61,62⟩,true,0⟩,⟨⟨62,63⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_060 : Block grid 71 7 60 61 110 :=
  single grid 71 7 60 110 ⟨1310720000,⟨1023260000,1052840000⟩,⟨-819060000,-780720000⟩,⟨180696000,185526000⟩,⟨50097000,60534000⟩,⟨187050000,190122000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_060Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_061Parts : List Piece :=
  [⟨70320128,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩,⟨⟨61,62⟩,true,0⟩,⟨⟨62,63⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_061 : Block grid 71 7 61 62 109 :=
  single grid 71 7 61 109 ⟨1310720000,⟨992420000,1023380000⟩,⟨-856180000,-818940000⟩,⟨178740000,183873000⟩,⟨52428000,62823000⟩,⟨186291000,189495000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_061Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_062Parts : List Piece :=
  [⟨70320128,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,40⟩,true,0⟩,⟨⟨40,44⟩,true,0⟩,⟨⟨44,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨50,52⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩,⟨⟨61,62⟩,true,0⟩,⟨⟨62,63⟩,true,0⟩,⟨⟨63,65⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_062 : Block grid 71 7 62 63 111 :=
  single grid 71 7 62 111 ⟨1310720000,⟨960240000,992540000⟩,⟨-892120000,-856060000⟩,⟨176676000,182109000⟩,⟨54750000,65106000⟩,⟨185508000,188835000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_062Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_063Parts : List Piece :=
  [⟨70320128,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨42,44⟩,true,0⟩,⟨⟨44,46⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,true,0⟩,⟨⟨53,55⟩,true,0⟩,⟨⟨55,57⟩,true,0⟩,⟨⟨57,58⟩,true,0⟩,⟨⟨58,59⟩,true,0⟩,⟨⟨59,60⟩,true,0⟩,⟨⟨60,61⟩,true,0⟩,⟨⟨61,63⟩,false,0⟩,⟨⟨63,68⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_063 : Block grid 71 7 63 64 112 :=
  single grid 71 7 63 112 ⟨1310720000,⟨926740000,960360000⟩,⟨-926860000,-892000000⟩,⟨174507000,180234000⟩,⟨57063000,67377000⟩,⟨184695000,188151000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_063Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_0 : Block grid 71 7 32 34 251 :=
  SexticBands.join (i:=32) (j:=33) (k:=34) (u:=126) (v:=125) r071_007_032 r071_007_033
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_1 : Block grid 71 7 34 36 244 :=
  SexticBands.join (i:=34) (j:=35) (k:=36) (u:=124) (v:=120) r071_007_034 r071_007_035
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_2 : Block grid 71 7 36 38 239 :=
  SexticBands.join (i:=36) (j:=37) (k:=38) (u:=120) (v:=119) r071_007_036 r071_007_037
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_3 : Block grid 71 7 38 40 237 :=
  SexticBands.join (i:=38) (j:=39) (k:=40) (u:=119) (v:=118) r071_007_038 r071_007_039
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_4 : Block grid 71 7 40 42 234 :=
  SexticBands.join (i:=40) (j:=41) (k:=42) (u:=118) (v:=116) r071_007_040 r071_007_041
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_5 : Block grid 71 7 42 44 231 :=
  SexticBands.join (i:=42) (j:=43) (k:=44) (u:=116) (v:=115) r071_007_042 r071_007_043
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_6 : Block grid 71 7 44 46 227 :=
  SexticBands.join (i:=44) (j:=45) (k:=46) (u:=114) (v:=113) r071_007_044 r071_007_045
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_7 : Block grid 71 7 46 48 222 :=
  SexticBands.join (i:=46) (j:=47) (k:=48) (u:=111) (v:=111) r071_007_046 r071_007_047
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_8 : Block grid 71 7 48 50 221 :=
  SexticBands.join (i:=48) (j:=49) (k:=50) (u:=112) (v:=109) r071_007_048 r071_007_049
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_9 : Block grid 71 7 50 52 219 :=
  SexticBands.join (i:=50) (j:=51) (k:=52) (u:=109) (v:=110) r071_007_050 r071_007_051
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_10 : Block grid 71 7 52 54 215 :=
  SexticBands.join (i:=52) (j:=53) (k:=54) (u:=107) (v:=108) r071_007_052 r071_007_053
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_11 : Block grid 71 7 54 56 223 :=
  SexticBands.join (i:=54) (j:=55) (k:=56) (u:=111) (v:=112) r071_007_054 r071_007_055
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_12 : Block grid 71 7 56 58 222 :=
  SexticBands.join (i:=56) (j:=57) (k:=58) (u:=111) (v:=111) r071_007_056 r071_007_057
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_13 : Block grid 71 7 58 60 222 :=
  SexticBands.join (i:=58) (j:=59) (k:=60) (u:=112) (v:=110) r071_007_058 r071_007_059
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_14 : Block grid 71 7 60 62 219 :=
  SexticBands.join (i:=60) (j:=61) (k:=62) (u:=110) (v:=109) r071_007_060 r071_007_061
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_0_15 : Block grid 71 7 62 64 223 :=
  SexticBands.join (i:=62) (j:=63) (k:=64) (u:=111) (v:=112) r071_007_062 r071_007_063
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_1_0 : Block grid 71 7 32 36 495 :=
  SexticBands.join (i:=32) (j:=34) (k:=36) (u:=251) (v:=244) partA071W007R032_0_0 partA071W007R032_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_1_1 : Block grid 71 7 36 40 476 :=
  SexticBands.join (i:=36) (j:=38) (k:=40) (u:=239) (v:=237) partA071W007R032_0_2 partA071W007R032_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_1_2 : Block grid 71 7 40 44 465 :=
  SexticBands.join (i:=40) (j:=42) (k:=44) (u:=234) (v:=231) partA071W007R032_0_4 partA071W007R032_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_1_3 : Block grid 71 7 44 48 449 :=
  SexticBands.join (i:=44) (j:=46) (k:=48) (u:=227) (v:=222) partA071W007R032_0_6 partA071W007R032_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_1_4 : Block grid 71 7 48 52 440 :=
  SexticBands.join (i:=48) (j:=50) (k:=52) (u:=221) (v:=219) partA071W007R032_0_8 partA071W007R032_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_1_5 : Block grid 71 7 52 56 438 :=
  SexticBands.join (i:=52) (j:=54) (k:=56) (u:=215) (v:=223) partA071W007R032_0_10 partA071W007R032_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_1_6 : Block grid 71 7 56 60 444 :=
  SexticBands.join (i:=56) (j:=58) (k:=60) (u:=222) (v:=222) partA071W007R032_0_12 partA071W007R032_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_1_7 : Block grid 71 7 60 64 442 :=
  SexticBands.join (i:=60) (j:=62) (k:=64) (u:=219) (v:=223) partA071W007R032_0_14 partA071W007R032_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_2_0 : Block grid 71 7 32 40 971 :=
  SexticBands.join (i:=32) (j:=36) (k:=40) (u:=495) (v:=476) partA071W007R032_1_0 partA071W007R032_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_2_1 : Block grid 71 7 40 48 914 :=
  SexticBands.join (i:=40) (j:=44) (k:=48) (u:=465) (v:=449) partA071W007R032_1_2 partA071W007R032_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_2_2 : Block grid 71 7 48 56 878 :=
  SexticBands.join (i:=48) (j:=52) (k:=56) (u:=440) (v:=438) partA071W007R032_1_4 partA071W007R032_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_2_3 : Block grid 71 7 56 64 886 :=
  SexticBands.join (i:=56) (j:=60) (k:=64) (u:=444) (v:=442) partA071W007R032_1_6 partA071W007R032_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_3_0 : Block grid 71 7 32 48 1885 :=
  SexticBands.join (i:=32) (j:=40) (k:=48) (u:=971) (v:=914) partA071W007R032_2_0 partA071W007R032_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_3_1 : Block grid 71 7 48 64 1764 :=
  SexticBands.join (i:=48) (j:=56) (k:=64) (u:=878) (v:=886) partA071W007R032_2_2 partA071W007R032_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R032_4_0 : Block grid 71 7 32 64 3649 :=
  SexticBands.join (i:=32) (j:=48) (k:=64) (u:=1885) (v:=1764) partA071W007R032_3_0 partA071W007R032_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA071W007R032 : Block grid 71 7 32 64 3649 := partA071W007R032_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_000Parts : List Piece :=
  [⟨17580032,[⟨⟨50,51⟩,false,17580032⟩,⟨⟨51,52⟩,false,17580032⟩,⟨⟨52,53⟩,false,17580032⟩,⟨⟨53,54⟩,false,17580032⟩,⟨⟨54,55⟩,false,17580032⟩,⟨⟨55,56⟩,false,17580032⟩,⟨⟨56,58⟩,false,17580032⟩,⟨⟨58,60⟩,false,17580032⟩,⟨⟨60,62⟩,false,17580032⟩,⟨⟨62,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩,⟨⟨65,66⟩,false,17580032⟩,⟨⟨66,67⟩,false,17580032⟩],[⟨⟨21,91⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨14,19⟩,false,0⟩,⟨⟨19,25⟩,false,0⟩,⟨⟨25,36⟩,false,0⟩,⟨⟨36,58⟩,false,0⟩,⟨⟨58,80⟩,false,0⟩,⟨⟨80,91⟩,false,0⟩,⟨⟨91,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨13,25⟩,false,0⟩,⟨⟨25,37⟩,false,0⟩,⟨⟨37,62⟩,false,0⟩,⟨⟨62,86⟩,false,0⟩,⟨⟨86,98⟩,false,0⟩,⟨⟨98,104⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_000 : Block grid 71 7 0 1 87 :=
  single grid 71 7 0 87 ⟨1310720000,⟨-60000,48300000⟩,⟨1309760000,1310720000⟩,⟨82959000,94809000⟩,⟨-90552000,-80766000⟩,⟨174507000,179256000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_000Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_001Parts : List Piece :=
  [⟨8790016,[⟨⟨50,57⟩,false,8790016⟩,⟨⟨57,69⟩,false,8790016⟩,⟨⟨69,82⟩,false,8790016⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨23,90⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,7⟩,true,0⟩,⟨⟨58,59⟩,false,17580032⟩,⟨⟨59,60⟩,false,17580032⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩,⟨⟨62,63⟩,false,17580032⟩,⟨⟨63,64⟩,false,17580032⟩,⟨⟨64,65⟩,false,17580032⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨19,58⟩,false,0⟩,⟨⟨58,77⟩,false,0⟩,⟨⟨77,87⟩,false,0⟩,⟨⟨87,92⟩,false,0⟩,⟨⟨92,94⟩,false,0⟩,⟨⟨94,95⟩,false,0⟩,⟨⟨95,96⟩,false,0⟩,⟨⟨96,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨17,59⟩,false,0⟩,⟨⟨59,80⟩,false,0⟩,⟨⟨80,91⟩,false,0⟩,⟨⟨91,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨100,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨20,26⟩,false,0⟩,⟨⟨26,38⟩,false,0⟩,⟨⟨38,62⟩,false,0⟩,⟨⟨62,86⟩,false,0⟩,⟨⟨86,98⟩,false,0⟩,⟨⟨98,104⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_001 : Block grid 71 7 1 2 100 :=
  single grid 71 7 1 100 ⟨1310720000,⟨48180000,96480000⟩,⟨1307100000,1309880000⟩,⟨87306000,99006000⟩,⟨-88404000,-78558000⟩,⟨175605000,180234000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_001Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_002Parts : List Piece :=
  [⟨8790016,[⟨⟨0,10⟩,true,0⟩,⟨⟨45,51⟩,false,8790016⟩,⟨⟨51,57⟩,false,8790016⟩,⟨⟨57,69⟩,false,8790016⟩,⟨⟨69,81⟩,false,8790016⟩],[⟨⟨25,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,10⟩,true,0⟩,⟨⟨53,58⟩,false,13185024⟩,⟨⟨62,67⟩,false,13185024⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨21,58⟩,false,0⟩,⟨⟨58,77⟩,false,0⟩,⟨⟨77,86⟩,false,0⟩,⟨⟨86,91⟩,false,0⟩,⟨⟨91,96⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,10⟩,true,0⟩,⟨⟨58,59⟩,false,17580032⟩,⟨⟨59,60⟩,false,17580032⟩,⟨⟨60,61⟩,false,17580032⟩,⟨⟨61,62⟩,false,17580032⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨20,59⟩,false,0⟩,⟨⟨59,79⟩,false,0⟩,⟨⟨79,89⟩,false,0⟩,⟨⟨89,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨19,60⟩,false,0⟩,⟨⟨60,81⟩,false,0⟩,⟨⟨81,91⟩,false,0⟩,⟨⟨91,96⟩,false,0⟩,⟨⟨96,99⟩,false,0⟩,⟨⟨99,100⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩,⟨⟨101,102⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨17,28⟩,false,0⟩,⟨⟨28,40⟩,false,0⟩,⟨⟨40,63⟩,false,0⟩,⟨⟨63,86⟩,false,0⟩,⟨⟨86,98⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_002 : Block grid 71 7 2 3 106 :=
  single grid 71 7 2 106 ⟨1310720000,⟨96360000,144520000⟩,⟨1302660000,1307220000⟩,⟨91605000,103146000⟩,⟨-86244000,-76341000⟩,⟨176676000,181185000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_002Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_003Parts : List Piece :=
  [⟨8790016,[⟨⟨0,13⟩,true,0⟩,⟨⟨58,69⟩,false,8790016⟩,⟨⟨69,81⟩,false,8790016⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨26,90⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,13⟩,true,0⟩,⟨⟨59,63⟩,false,13185024⟩,⟨⟨63,67⟩,false,13185024⟩,⟨⟨67,71⟩,false,13185024⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨23,59⟩,false,0⟩,⟨⟨59,77⟩,false,0⟩,⟨⟨77,86⟩,false,0⟩,⟨⟨86,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨22,60⟩,false,0⟩,⟨⟨60,79⟩,false,0⟩,⟨⟨79,89⟩,false,0⟩,⟨⟨89,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨97,98⟩,false,0⟩,⟨⟨98,99⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨21,61⟩,false,0⟩,⟨⟨61,81⟩,false,0⟩,⟨⟨81,91⟩,false,0⟩,⟨⟨91,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨20,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_003 : Block grid 71 7 3 4 105 :=
  single grid 71 7 3 105 ⟨1310720000,⟨144400000,192380000⟩,⟨1296460000,1302780000⟩,⟨95847000,107223000⟩,⟨-84069000,-74112000⟩,⟨177720000,182109000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_003Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_004Parts : List Piece :=
  [⟨8790016,[⟨⟨0,15⟩,true,0⟩,⟨⟨58,69⟩,false,8790016⟩,⟨⟨69,80⟩,false,8790016⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨28,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,15⟩,true,0⟩,⟨⟨55,59⟩,false,13185024⟩,⟨⟨62,66⟩,false,13185024⟩,⟨⟨66,70⟩,false,13185024⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨25,60⟩,false,0⟩,⟨⟨60,78⟩,false,0⟩,⟨⟨78,87⟩,false,0⟩,⟨⟨87,91⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨23,60⟩,false,0⟩,⟨⟨60,79⟩,false,0⟩,⟨⟨79,88⟩,false,0⟩,⟨⟨88,93⟩,false,0⟩,⟨⟨93,95⟩,false,0⟩,⟨⟨95,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨22,61⟩,false,0⟩,⟨⟨61,81⟩,false,0⟩,⟨⟨81,91⟩,false,0⟩,⟨⟨91,96⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,27⟩,false,0⟩,⟨⟨27,55⟩,false,0⟩,⟨⟨55,82⟩,false,0⟩,⟨⟨82,96⟩,false,0⟩,⟨⟨96,103⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_004 : Block grid 71 7 4 5 108 :=
  single grid 71 7 4 108 ⟨1310720000,⟨192260000,239960000⟩,⟨1288500000,1296580000⟩,⟨100029000,111234000⟩,⟨-81882000,-71871000⟩,⟨178740000,183003000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_004Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_005Parts : List Piece :=
  [⟨8790016,[⟨⟨0,17⟩,true,0⟩,⟨⟨53,59⟩,false,8790016⟩,⟨⟨59,69⟩,false,8790016⟩,⟨⟨69,80⟩,false,8790016⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨30,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,17⟩,true,0⟩,⟨⟨55,59⟩,false,13185024⟩,⟨⟨62,66⟩,false,13185024⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨26,60⟩,false,0⟩,⟨⟨60,77⟩,false,0⟩,⟨⟨77,86⟩,false,0⟩,⟨⟨86,90⟩,false,0⟩,⟨⟨90,95⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩,⟨⟨88,94⟩,false,0⟩,⟨⟨94,97⟩,false,0⟩,⟨⟨97,99⟩,false,0⟩,⟨⟨100,101⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩],[⟨⟨0,27⟩,false,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_005 : Block grid 71 7 5 6 115 :=
  single grid 71 7 5 115 ⟨1310720000,⟨239840000,287240000⟩,⟨1278800000,1288620000⟩,⟨104154000,115179000⟩,⟨-79680000,-69621000⟩,⟨179730000,183873000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_005Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_006Parts : List Piece :=
  [⟨8790016,[⟨⟨0,19⟩,true,0⟩,⟨⟨54,59⟩,false,8790016⟩,⟨⟨59,69⟩,false,8790016⟩,⟨⟨69,79⟩,false,8790016⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨31,89⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,19⟩,true,0⟩,⟨⟨57,60⟩,false,13185024⟩,⟨⟨60,63⟩,false,13185024⟩,⟨⟨63,66⟩,false,13185024⟩,⟨⟨66,69⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨29,35⟩,false,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩,⟨⟨94,96⟩,false,0⟩,⟨⟨96,97⟩,false,0⟩,⟨⟨97,98⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_006 : Block grid 71 7 6 7 120 :=
  single grid 71 7 6 120 ⟨1310720000,⟨287120000,334100000⟩,⟨1267360000,1278920000⟩,⟨108213000,119055000⟩,⟨-77469000,-67359000⟩,⟨180696000,184713000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_006Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_007Parts : List Piece :=
  [⟨8790016,[⟨⟨0,21⟩,true,0⟩,⟨⟨55,60⟩,false,8790016⟩,⟨⟨60,69⟩,false,8790016⟩,⟨⟨69,79⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨33,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨57,60⟩,false,13185024⟩,⟨⟨60,62⟩,false,13185024⟩,⟨⟨62,65⟩,false,13185024⟩,⟨⟨65,68⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,26⟩,true,0⟩,⟨⟨29,35⟩,false,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,27⟩,true,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,28⟩,true,0⟩,⟨⟨28,31⟩,true,0⟩,⟨⟨31,37⟩,false,0⟩,⟨⟨37,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩,⟨⟨98,100⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,95⟩,false,0⟩,⟨⟨95,102⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_007 : Block grid 71 7 7 8 120 :=
  single grid 71 7 7 120 ⟨1310720000,⟨333980000,380540000⟩,⟨1254220000,1267480000⟩,⟨112209000,122859000⟩,⟨-75246000,-65088000⟩,⟨181632000,185526000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_007Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_008Parts : List Piece :=
  [⟨8790016,[⟨⟨0,23⟩,true,0⟩,⟨⟨55,60⟩,false,8790016⟩,⟨⟨60,69⟩,false,8790016⟩,⟨⟨69,78⟩,false,8790016⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨34,88⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨58,60⟩,false,13185024⟩,⟨⟨60,62⟩,false,13185024⟩,⟨⟨62,64⟩,false,13185024⟩,⟨⟨64,66⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,29⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,95⟩,false,0⟩,⟨⟨95,97⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,31⟩,true,0⟩,⟨⟨31,37⟩,false,0⟩,⟨⟨37,50⟩,false,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩,⟨⟨87,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩,⟨⟨96,98⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_008 : Block grid 71 7 8 9 122 :=
  single grid 71 7 8 122 ⟨1310720000,⟨380420000,426440000⟩,⟨1239360000,1254340000⟩,⟨116139000,126591000⟩,⟨-73011000,-62805000⟩,⟨182541000,186309000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_008Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_009Parts : List Piece :=
  [⟨8790016,[⟨⟨0,25⟩,true,0⟩,⟨⟨53,57⟩,false,8790016⟩,⟨⟨57,61⟩,false,8790016⟩,⟨⟨61,69⟩,false,8790016⟩,⟨⟨69,77⟩,false,8790016⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨38,45⟩,false,0⟩,⟨⟨45,59⟩,false,0⟩,⟨⟨59,87⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨61,63⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,29⟩,true,0⟩,⟨⟨29,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩,⟨⟨91,92⟩,false,0⟩,⟨⟨92,93⟩,false,0⟩,⟨⟨93,94⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_009 : Block grid 71 7 9 10 122 :=
  single grid 71 7 9 122 ⟨1310720000,⟨426320000,471780000⟩,⟨1222820000,1239480000⟩,⟨119997000,130245000⟩,⟨-70767000,-60516000⟩,⟨183423000,187068000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_009Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_010Parts : List Piece :=
  [⟨8790016,[⟨⟨0,27⟩,true,0⟩,⟨⟨53,57⟩,false,8790016⟩,⟨⟨57,61⟩,false,8790016⟩,⟨⟨61,68⟩,false,8790016⟩,⟨⟨68,76⟩,false,8790016⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,58⟩,false,0⟩,⟨⟨58,87⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨60,61⟩,false,13185024⟩,⟨⟨61,62⟩,false,13185024⟩,⟨⟨62,63⟩,false,13185024⟩,⟨⟨63,64⟩,false,13185024⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,28⟩,true,0⟩,⟨⟨28,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,30⟩,true,0⟩,⟨⟨30,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩,⟨⟨93,96⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩,⟨⟨86,92⟩,false,0⟩,⟨⟨92,95⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,54⟩,false,0⟩,⟨⟨54,81⟩,false,0⟩,⟨⟨81,94⟩,false,0⟩,⟨⟨94,101⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_010 : Block grid 71 7 10 11 125 :=
  single grid 71 7 10 125 ⟨1310720000,⟨471660000,516460000⟩,⟨1204640000,1222940000⟩,⟨123780000,133818000⟩,⟨-68508000,-58215000⟩,⟨184278000,187797000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_010Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_011Parts : List Piece :=
  [⟨8790016,[⟨⟨0,28⟩,true,0⟩,⟨⟨58,62⟩,false,8790016⟩,⟨⟨62,69⟩,false,8790016⟩,⟨⟨69,72⟩,false,8790016⟩,⟨⟨72,76⟩,false,8790016⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨39,43⟩,false,0⟩,⟨⟨43,57⟩,false,0⟩,⟨⟨57,86⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩,⟨⟨87,90⟩,false,0⟩,⟨⟨91,93⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_011 : Block grid 71 7 11 12 121 :=
  single grid 71 7 11 121 ⟨1310720000,⟨516340000,560460000⟩,⟨1184800000,1204760000⟩,⟨127494000,137313000⟩,⟨-66243000,-55905000⟩,⟨185106000,188496000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_011Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_012Parts : List Piece :=
  [⟨8790016,[⟨⟨0,30⟩,true,0⟩,⟨⟨53,56⟩,false,8790016⟩,⟨⟨56,59⟩,false,8790016⟩,⟨⟨59,62⟩,false,8790016⟩,⟨⟨62,68⟩,false,8790016⟩,⟨⟨68,71⟩,false,8790016⟩,⟨⟨71,75⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,26⟩,true,0⟩,⟨⟨39,42⟩,false,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩,⟨⟨89,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,49⟩,false,0⟩,⟨⟨49,73⟩,false,0⟩,⟨⟨73,85⟩,false,0⟩,⟨⟨85,91⟩,false,0⟩,⟨⟨91,94⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,53⟩,false,0⟩,⟨⟨53,80⟩,false,0⟩,⟨⟨80,93⟩,false,0⟩,⟨⟨93,100⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_012 : Block grid 71 7 12 13 122 :=
  single grid 71 7 12 122 ⟨1310720000,⟨560340000,603680000⟩,⟨1163380000,1184920000⟩,⟨131127000,140727000⟩,⟨-63966000,-53589000⟩,⟨185904000,189168000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_012Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_013Parts : List Piece :=
  [⟨8790016,[⟨⟨0,32⟩,true,0⟩,⟨⟨59,62⟩,false,8790016⟩,⟨⟨62,65⟩,false,8790016⟩,⟨⟨65,68⟩,false,8790016⟩,⟨⟨68,71⟩,false,8790016⟩,⟨⟨71,74⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨42,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,40⟩,true,0⟩,⟨⟨40,46⟩,false,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩,⟨⟨90,91⟩,false,0⟩,⟨⟨91,92⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩,⟨⟨92,99⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_013 : Block grid 71 7 13 14 123 :=
  single grid 71 7 13 123 ⟨1310720000,⟨603560000,646100000⟩,⟨1140380000,1163500000⟩,⟨134682000,144054000⟩,⟨-61680000,-51264000⟩,⟨186675000,189813000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_013Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_014Parts : List Piece :=
  [⟨8790016,[⟨⟨0,33⟩,true,0⟩,⟨⟨60,63⟩,false,8790016⟩,⟨⟨65,68⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨88,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩,⟨⟨90,93⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,20⟩,true,0⟩,⟨⟨30,41⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩,⟨⟨53,79⟩,false,0⟩,⟨⟨79,92⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_014 : Block grid 71 7 14 15 123 :=
  single grid 71 7 14 123 ⟨1310720000,⟨645980000,687640000⟩,⟨1115820000,1140500000⟩,⟨138156000,147294000⟩,⟨-59385000,-48930000⟩,⟨187416000,190428000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_014Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_015Parts : List Piece :=
  [⟨8790016,[⟨⟨0,35⟩,true,0⟩,⟨⟨63,65⟩,false,8790016⟩,⟨⟨65,67⟩,false,8790016⟩,⟨⟨67,69⟩,false,8790016⟩,⟨⟨69,71⟩,false,8790016⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,44⟩,true,0⟩,⟨⟨44,47⟩,true,0⟩,⟨⟨47,52⟩,false,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,35⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩,⟨⟨88,89⟩,false,0⟩,⟨⟨89,90⟩,false,0⟩,⟨⟨90,91⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_015 : Block grid 71 7 15 16 126 :=
  single grid 71 7 15 126 ⟨1310720000,⟨687520000,728240000⟩,⟨1089760000,1115940000⟩,⟨141549000,150447000⟩,⟨-57081000,-46590000⟩,⟨188133000,191013000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_015Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_016Parts : List Piece :=
  [⟨8790016,[⟨⟨0,36⟩,true,0⟩,⟨⟨61,63⟩,false,8790016⟩,⟨⟨64,66⟩,false,8790016⟩,⟨⟨67,68⟩,false,8790016⟩,⟨⟨68,69⟩,false,8790016⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,51⟩,false,0⟩,⟨⟨51,62⟩,false,0⟩,⟨⟨62,83⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,36⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩,⟨⟨88,90⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,false,0⟩,⟨⟨72,84⟩,false,0⟩,⟨⟨84,90⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩,⟨⟨91,98⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_016 : Block grid 71 7 16 17 125 :=
  single grid 71 7 16 125 ⟨1310720000,⟨728120000,767860000⟩,⟨1062220000,1089880000⟩,⟨144855000,153507000⟩,⟨-54768000,-44244000⟩,⟨188817000,191571000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_016Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_017Parts : List Piece :=
  [⟨8790016,[⟨⟨0,38⟩,true,0⟩,⟨⟨61,62⟩,false,8790016⟩,⟨⟨62,63⟩,false,8790016⟩,⟨⟨63,64⟩,false,8790016⟩,⟨⟨64,65⟩,false,8790016⟩,⟨⟨65,66⟩,false,8790016⟩,⟨⟨66,67⟩,false,8790016⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩,⟨⟨41,43⟩,true,0⟩,⟨⟨43,46⟩,true,0⟩,⟨⟨46,51⟩,false,0⟩,⟨⟨51,61⟩,false,0⟩,⟨⟨61,82⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,38⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩,⟨⟨86,89⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,false,0⟩,⟨⟨71,83⟩,false,0⟩,⟨⟨83,89⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩],[⟨⟨0,52⟩,true,0⟩,⟨⟨52,78⟩,false,0⟩,⟨⟨78,91⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_017 : Block grid 71 7 17 18 126 :=
  single grid 71 7 17 126 ⟨1310720000,⟨767740000,806440000⟩,⟨1033240000,1062340000⟩,⟨148071000,156474000⟩,⟨-52446000,-41889000⟩,⟨189477000,192099000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_017Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_018Parts : List Piece :=
  [⟨4395008,[⟨⟨0,38⟩,true,0⟩,⟨⟨57,66⟩,false,4395008⟩,⟨⟨66,76⟩,false,4395008⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨45,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,81⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,39⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩,⟨⟨83,86⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_018 : Block grid 71 7 18 19 123 :=
  single grid 71 7 18 123 ⟨1310720000,⟨806320000,843940000⟩,⟨1002860000,1033360000⟩,⟨151200000,159351000⟩,⟨-50115000,-39528000⟩,⟨190104000,192600000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_018Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_019Parts : List Piece :=
  [⟨4395008,[⟨⟨0,37⟩,true,0⟩,⟨⟨65,75⟩,false,4395008⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,45⟩,true,0⟩,⟨⟨45,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,81⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩,⟨⟨79,82⟩,false,0⟩,⟨⟨83,84⟩,false,0⟩,⟨⟨84,85⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,40⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,82⟩,false,0⟩,⟨⟨85,88⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,38⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,false,0⟩,⟨⟨70,82⟩,false,0⟩,⟨⟨82,88⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,77⟩,false,0⟩,⟨⟨77,90⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_019 : Block grid 71 7 19 20 124 :=
  single grid 71 7 19 124 ⟨1310720000,⟨843820000,880280000⟩,⟨971100000,1002980000⟩,⟨154239000,162129000⟩,⟨-47778000,-37161000⟩,⟨190704000,193068000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_019Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_020Parts : List Piece :=
  [⟨4395008,[⟨⟨0,37⟩,true,0⟩,⟨⟨64,74⟩,false,4395008⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,45⟩,true,0⟩,⟨⟨45,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,80⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,63⟩,false,0⟩,⟨⟨63,73⟩,false,0⟩,⟨⟨73,78⟩,false,0⟩,⟨⟨78,81⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,41⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,false,0⟩,⟨⟨65,76⟩,false,0⟩,⟨⟨76,81⟩,false,0⟩,⟨⟨84,87⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,81⟩,false,0⟩,⟨⟨81,87⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩,⟨⟨38,51⟩,true,0⟩],[⟨⟨0,51⟩,true,0⟩,⟨⟨51,76⟩,false,0⟩,⟨⟨76,89⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_020 : Block grid 71 7 20 21 125 :=
  single grid 71 7 20 125 ⟨1310720000,⟨880160000,915420000⟩,⟨938060000,971220000⟩,⟨157185000,164808000⟩,⟨-45435000,-34791000⟩,⟨191277000,193512000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_020Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_021Parts : List Piece :=
  [⟨4395008,[⟨⟨0,36⟩,true,0⟩,⟨⟨63,68⟩,false,4395008⟩,⟨⟨68,73⟩,false,4395008⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,44⟩,true,0⟩,⟨⟨44,49⟩,true,0⟩,⟨⟨49,59⟩,false,0⟩,⟨⟨59,79⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,51⟩,true,0⟩,⟨⟨51,62⟩,false,0⟩,⟨⟨62,72⟩,false,0⟩,⟨⟨72,77⟩,false,0⟩,⟨⟨77,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,43⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,false,0⟩,⟨⟨65,76⟩,false,0⟩,⟨⟨76,81⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,41⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_021 : Block grid 71 7 21 22 125 :=
  single grid 71 7 21 125 ⟨1310720000,⟨915300000,949340000⟩,⟨903720000,938180000⟩,⟨160035000,167391000⟩,⟨-43086000,-32412000⟩,⟨191820000,193923000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_021Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_022Parts : List Piece :=
  [⟨4395008,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,44⟩,true,0⟩,⟨⟨66,71⟩,false,4395008⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,43⟩,true,0⟩,⟨⟨43,48⟩,true,0⟩,⟨⟨48,53⟩,true,0⟩,⟨⟨53,58⟩,true,0⟩,⟨⟨58,78⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,51⟩,true,0⟩,⟨⟨51,61⟩,false,0⟩,⟨⟨61,71⟩,false,0⟩,⟨⟨71,76⟩,false,0⟩,⟨⟨76,82⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,44⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,false,0⟩,⟨⟨64,75⟩,false,0⟩,⟨⟨75,80⟩,false,0⟩,⟨⟨80,83⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩],[⟨⟨0,46⟩,true,0⟩,⟨⟨46,69⟩,false,0⟩,⟨⟨69,80⟩,false,0⟩,⟨⟨80,86⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩,⟨⟨40,54⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,88⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_022 : Block grid 71 7 22 23 125 :=
  single grid 71 7 22 125 ⟨1310720000,⟨949220000,981960000⟩,⟨868180000,903840000⟩,⟨162789000,169872000⟩,⟨-40728000,-30030000⟩,⟨192336000,194307000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_022Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_023Parts : List Piece :=
  [⟨4395008,[⟨⟨0,35⟩,true,0⟩,⟨⟨35,43⟩,true,0⟩,⟨⟨49,52⟩,true,0⟩,⟨⟨67,70⟩,false,4395008⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,42⟩,true,0⟩,⟨⟨42,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,57⟩,true,0⟩,⟨⟨57,77⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,51⟩,true,0⟩,⟨⟨51,61⟩,false,0⟩,⟨⟨61,71⟩,false,0⟩,⟨⟨71,76⟩,false,0⟩,⟨⟨76,79⟩,false,0⟩,⟨⟨80,81⟩,false,0⟩,⟨⟨81,82⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,45⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,false,0⟩,⟨⟨63,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩,⟨⟨82,85⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,68⟩,false,0⟩,⟨⟨68,79⟩,false,0⟩,⟨⟨79,85⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩],[⟨⟨0,50⟩,true,0⟩,⟨⟨50,75⟩,false,0⟩,⟨⟨75,87⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_023 : Block grid 71 7 23 24 126 :=
  single grid 71 7 23 126 ⟨1310720000,⟨981840000,1013260000⟩,⟨831440000,868300000⟩,⟨165447000,172251000⟩,⟨-38364000,-27645000⟩,⟨192819000,194661000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_023Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_024Parts : List Piece :=
  [⟨4395008,[⟨⟨0,34⟩,true,0⟩,⟨⟨34,42⟩,true,0⟩,⟨⟨42,46⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,42⟩,true,0⟩,⟨⟨42,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,57⟩,true,0⟩,⟨⟨57,77⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,70⟩,false,0⟩,⟨⟨70,75⟩,false,0⟩,⟨⟨75,78⟩,false,0⟩,⟨⟨78,81⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,46⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,false,0⟩,⟨⟨63,73⟩,false,0⟩,⟨⟨73,78⟩,false,0⟩,⟨⟨81,84⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩,⟨⟨45,67⟩,false,0⟩,⟨⟨67,78⟩,false,0⟩,⟨⟨78,84⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,57⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_024 : Block grid 71 7 24 25 126 :=
  single grid 71 7 24 126 ⟨1310720000,⟨1013140000,1043160000⟩,⟨793580000,831560000⟩,⟨168003000,174525000⟩,⟨-35994000,-25254000⟩,⟨193275000,194985000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_024Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_025Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,40⟩,true,0⟩,⟨⟨40,44⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,47⟩,true,0⟩,⟨⟨47,52⟩,true,0⟩,⟨⟨52,57⟩,true,0⟩,⟨⟨57,76⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,50⟩,true,0⟩,⟨⟨50,60⟩,false,0⟩,⟨⟨60,70⟩,false,0⟩,⟨⟨70,75⟩,false,0⟩,⟨⟨75,77⟩,false,0⟩,⟨⟨77,80⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,47⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,false,0⟩,⟨⟨63,73⟩,false,0⟩,⟨⟨73,78⟩,false,0⟩,⟨⟨78,81⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,51⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,74⟩,false,0⟩,⟨⟨74,86⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_025 : Block grid 71 7 25 26 126 :=
  single grid 71 7 25 126 ⟨1310720000,⟨1043040000,1071680000⟩,⟨754660000,793700000⟩,⟨170457000,176694000⟩,⟨-33621000,-22860000⟩,⟨193704000,195282000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_025Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_026Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,46⟩,true,0⟩,⟨⟨46,51⟩,true,0⟩,⟨⟨51,56⟩,true,0⟩,⟨⟨56,75⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,49⟩,true,0⟩,⟨⟨49,59⟩,true,0⟩,⟨⟨59,69⟩,false,0⟩,⟨⟨69,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,48⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,51⟩,true,0⟩,⟨⟨51,62⟩,true,0⟩,⟨⟨62,72⟩,false,0⟩,⟨⟨72,77⟩,false,0⟩,⟨⟨77,80⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩,⟨⟨77,83⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,60⟩,true,0⟩],[⟨⟨0,49⟩,true,0⟩,⟨⟨49,73⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_026 : Block grid 71 7 26 27 127 :=
  single grid 71 7 26 127 ⟨1310720000,⟨1071560000,1098720000⟩,⟨714700000,754780000⟩,⟨172809000,178758000⟩,⟨-31239000,-20460000⟩,⟨194100000,195546000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_026Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_027Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,46⟩,true,0⟩,⟨⟨46,55⟩,true,0⟩,⟨⟨55,74⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,48⟩,true,0⟩,⟨⟨48,58⟩,true,0⟩,⟨⟨58,68⟩,false,0⟩,⟨⟨68,73⟩,false,0⟩,⟨⟨73,78⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,49⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,51⟩,true,0⟩,⟨⟨51,61⟩,true,0⟩,⟨⟨61,71⟩,false,0⟩,⟨⟨71,76⟩,false,0⟩,⟨⟨79,82⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,54⟩,true,0⟩],[⟨⟨0,44⟩,true,0⟩,⟨⟨44,66⟩,false,0⟩,⟨⟨66,77⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩,⟨⟨30,61⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_027 : Block grid 71 7 27 28 126 :=
  single grid 71 7 27 126 ⟨1310720000,⟨1098600000,1124300000⟩,⟨673780000,714820000⟩,⟨175059000,180714000⟩,⟨-28857000,-18060000⟩,⟨194469000,195783000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_027Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_028Parts : List Piece :=
  [⟨4395008,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,45⟩,true,0⟩,⟨⟨45,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,63⟩,true,0⟩,⟨⟨63,73⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,false,0⟩,⟨⟨67,72⟩,false,0⟩,⟨⟨72,77⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,50⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,false,0⟩,⟨⟨70,75⟩,false,0⟩,⟨⟨78,81⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,55⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,65⟩,true,0⟩,⟨⟨65,76⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩],[⟨⟨0,48⟩,true,0⟩,⟨⟨48,72⟩,true,0⟩,⟨⟨72,84⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_028 : Block grid 71 7 28 29 126 :=
  single grid 71 7 28 126 ⟨1310720000,⟨1124180000,1148340000⟩,⟨631940000,673900000⟩,⟨177201000,182559000⟩,⟨-26466000,-15657000⟩,⟨194808000,195990000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_028Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_029Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,51⟩,true,0⟩,⟨⟨57,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,45⟩,true,0⟩,⟨⟨45,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,63⟩,true,0⟩,⟨⟨63,72⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,67⟩,false,0⟩,⟨⟨67,72⟩,false,0⟩,⟨⟨72,74⟩,false,0⟩,⟨⟨75,76⟩,false,0⟩,⟨⟨76,77⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩,⟨⟨40,60⟩,true,0⟩,⟨⟨60,70⟩,false,0⟩,⟨⟨70,75⟩,false,0⟩,⟨⟨77,80⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,56⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,64⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_029 : Block grid 71 7 29 30 127 :=
  single grid 71 7 29 127 ⟨1310720000,⟨1148220000,1170820000⟩,⟨589240000,632060000⟩,⟨179238000,184296000⟩,⟨-24075000,-13251000⟩,⟨195120000,196167000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_029Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_030Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,50⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,43⟩,true,0⟩,⟨⟨43,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,61⟩,true,0⟩,⟨⟨61,70⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩,⟨⟨57,66⟩,false,0⟩,⟨⟨66,71⟩,false,0⟩,⟨⟨71,73⟩,true,0⟩,⟨⟨74,75⟩,false,0⟩,⟨⟨75,76⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,51⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,false,0⟩,⟨⟨74,79⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,28⟩,true,0⟩,⟨⟨28,57⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩,⟨⟨43,64⟩,true,0⟩,⟨⟨64,75⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩,⟨⟨32,65⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,71⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_030 : Block grid 71 7 30 31 126 :=
  single grid 71 7 30 126 ⟨1310720000,⟨1170700000,1191720000⟩,⟨545760000,589360000⟩,⟨181167000,185922000⟩,⟨-21678000,-10842000⟩,⟨195399000,196317000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_030Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r071_007_031Parts : List Piece :=
  [⟨4395008,[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,50⟩,true,0⟩,⟨⟨52,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩,⟨⟨60,69⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩,⟨⟨56,65⟩,true,0⟩,⟨⟨65,70⟩,false,0⟩,⟨⟨70,72⟩,true,0⟩,⟨⟨72,73⟩,true,0⟩,⟨⟨73,75⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,52⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩,⟨⟨59,69⟩,true,0⟩,⟨⟨69,74⟩,false,0⟩,⟨⟨74,76⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,29⟩,true,0⟩,⟨⟨29,58⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩,⟨⟨42,63⟩,true,0⟩,⟨⟨63,74⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩],[⟨⟨0,47⟩,true,0⟩,⟨⟨47,70⟩,true,0⟩,⟨⟨70,82⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r071_007_031 : Block grid 71 7 31 32 127 :=
  single grid 71 7 31 127 ⟨1310720000,⟨1191600000,1211000000⟩,⟨501520000,545880000⟩,⟨182985000,187434000⟩,⟨-19278000,-8433000⟩,⟨195651000,196434000⟩,⟨0,0⟩⟩
    (by rfl) r071_007_031Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_0 : Block grid 71 7 0 2 187 :=
  SexticBands.join (i:=0) (j:=1) (k:=2) (u:=87) (v:=100) r071_007_000 r071_007_001
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_1 : Block grid 71 7 2 4 211 :=
  SexticBands.join (i:=2) (j:=3) (k:=4) (u:=106) (v:=105) r071_007_002 r071_007_003
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_2 : Block grid 71 7 4 6 223 :=
  SexticBands.join (i:=4) (j:=5) (k:=6) (u:=108) (v:=115) r071_007_004 r071_007_005
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_3 : Block grid 71 7 6 8 240 :=
  SexticBands.join (i:=6) (j:=7) (k:=8) (u:=120) (v:=120) r071_007_006 r071_007_007
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_4 : Block grid 71 7 8 10 244 :=
  SexticBands.join (i:=8) (j:=9) (k:=10) (u:=122) (v:=122) r071_007_008 r071_007_009
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_5 : Block grid 71 7 10 12 246 :=
  SexticBands.join (i:=10) (j:=11) (k:=12) (u:=125) (v:=121) r071_007_010 r071_007_011
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_6 : Block grid 71 7 12 14 245 :=
  SexticBands.join (i:=12) (j:=13) (k:=14) (u:=122) (v:=123) r071_007_012 r071_007_013
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_7 : Block grid 71 7 14 16 249 :=
  SexticBands.join (i:=14) (j:=15) (k:=16) (u:=123) (v:=126) r071_007_014 r071_007_015
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_8 : Block grid 71 7 16 18 251 :=
  SexticBands.join (i:=16) (j:=17) (k:=18) (u:=125) (v:=126) r071_007_016 r071_007_017
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_9 : Block grid 71 7 18 20 247 :=
  SexticBands.join (i:=18) (j:=19) (k:=20) (u:=123) (v:=124) r071_007_018 r071_007_019
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_10 : Block grid 71 7 20 22 250 :=
  SexticBands.join (i:=20) (j:=21) (k:=22) (u:=125) (v:=125) r071_007_020 r071_007_021
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_11 : Block grid 71 7 22 24 251 :=
  SexticBands.join (i:=22) (j:=23) (k:=24) (u:=125) (v:=126) r071_007_022 r071_007_023
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_12 : Block grid 71 7 24 26 252 :=
  SexticBands.join (i:=24) (j:=25) (k:=26) (u:=126) (v:=126) r071_007_024 r071_007_025
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_13 : Block grid 71 7 26 28 253 :=
  SexticBands.join (i:=26) (j:=27) (k:=28) (u:=127) (v:=126) r071_007_026 r071_007_027
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_14 : Block grid 71 7 28 30 253 :=
  SexticBands.join (i:=28) (j:=29) (k:=30) (u:=126) (v:=127) r071_007_028 r071_007_029
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_0_15 : Block grid 71 7 30 32 253 :=
  SexticBands.join (i:=30) (j:=31) (k:=32) (u:=126) (v:=127) r071_007_030 r071_007_031
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_1_0 : Block grid 71 7 0 4 398 :=
  SexticBands.join (i:=0) (j:=2) (k:=4) (u:=187) (v:=211) partA071W007R000_0_0 partA071W007R000_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_1_1 : Block grid 71 7 4 8 463 :=
  SexticBands.join (i:=4) (j:=6) (k:=8) (u:=223) (v:=240) partA071W007R000_0_2 partA071W007R000_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_1_2 : Block grid 71 7 8 12 490 :=
  SexticBands.join (i:=8) (j:=10) (k:=12) (u:=244) (v:=246) partA071W007R000_0_4 partA071W007R000_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_1_3 : Block grid 71 7 12 16 494 :=
  SexticBands.join (i:=12) (j:=14) (k:=16) (u:=245) (v:=249) partA071W007R000_0_6 partA071W007R000_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_1_4 : Block grid 71 7 16 20 498 :=
  SexticBands.join (i:=16) (j:=18) (k:=20) (u:=251) (v:=247) partA071W007R000_0_8 partA071W007R000_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_1_5 : Block grid 71 7 20 24 501 :=
  SexticBands.join (i:=20) (j:=22) (k:=24) (u:=250) (v:=251) partA071W007R000_0_10 partA071W007R000_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_1_6 : Block grid 71 7 24 28 505 :=
  SexticBands.join (i:=24) (j:=26) (k:=28) (u:=252) (v:=253) partA071W007R000_0_12 partA071W007R000_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_1_7 : Block grid 71 7 28 32 506 :=
  SexticBands.join (i:=28) (j:=30) (k:=32) (u:=253) (v:=253) partA071W007R000_0_14 partA071W007R000_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_2_0 : Block grid 71 7 0 8 861 :=
  SexticBands.join (i:=0) (j:=4) (k:=8) (u:=398) (v:=463) partA071W007R000_1_0 partA071W007R000_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_2_1 : Block grid 71 7 8 16 984 :=
  SexticBands.join (i:=8) (j:=12) (k:=16) (u:=490) (v:=494) partA071W007R000_1_2 partA071W007R000_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_2_2 : Block grid 71 7 16 24 999 :=
  SexticBands.join (i:=16) (j:=20) (k:=24) (u:=498) (v:=501) partA071W007R000_1_4 partA071W007R000_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_2_3 : Block grid 71 7 24 32 1011 :=
  SexticBands.join (i:=24) (j:=28) (k:=32) (u:=505) (v:=506) partA071W007R000_1_6 partA071W007R000_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_3_0 : Block grid 71 7 0 16 1845 :=
  SexticBands.join (i:=0) (j:=8) (k:=16) (u:=861) (v:=984) partA071W007R000_2_0 partA071W007R000_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_3_1 : Block grid 71 7 16 32 2010 :=
  SexticBands.join (i:=16) (j:=24) (k:=32) (u:=999) (v:=1011) partA071W007R000_2_2 partA071W007R000_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA071W007R000_4_0 : Block grid 71 7 0 32 3855 :=
  SexticBands.join (i:=0) (j:=16) (k:=32) (u:=1845) (v:=2010) partA071W007R000_3_0 partA071W007R000_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA071W007R000 : Block grid 71 7 0 32 3855 := partA071W007R000_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_0_0 : Block grid 71 7 0 64 7504 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=3855) (v:=3649) blockA071W007R000 blockA071W007R032
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_0_1 : Block grid 71 7 64 128 6974 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=3248) (v:=3726) blockA071W007R064 blockA071W007R096
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_0_2 : Block grid 71 7 128 192 3991 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3488) (v:=503) blockA071W007R128 blockA071W007R160
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_0_3 : Block grid 71 7 192 256 1030 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=29) (v:=1001) blockA071W007R192 blockA071W007R224
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_0_4 : Block grid 71 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA071W007R256 blockA071W007R288
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_0_5 : Block grid 71 7 320 384 1814 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=342) (v:=1472) blockA071W007R320 blockA071W007R352
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_0_6 : Block grid 71 7 384 448 1521 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=34) (v:=1487) blockA071W007R384 blockA071W007R416
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_0_7 : Block grid 71 7 448 512 7623 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=3953) (v:=3670) blockA071W007R448 blockA071W007R480
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_1_0 : Block grid 71 7 0 128 14478 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7504) (v:=6974) Leaf071W007Join_0_0 Leaf071W007Join_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_1_1 : Block grid 71 7 128 256 5021 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3991) (v:=1030) Leaf071W007Join_0_2 Leaf071W007Join_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_1_2 : Block grid 71 7 256 384 1814 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=1814) Leaf071W007Join_0_4 Leaf071W007Join_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_1_3 : Block grid 71 7 384 512 9144 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=1521) (v:=7623) Leaf071W007Join_0_6 Leaf071W007Join_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_2_0 : Block grid 71 7 0 256 19499 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=14478) (v:=5021) Leaf071W007Join_1_0 Leaf071W007Join_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_2_1 : Block grid 71 7 256 512 10958 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=1814) (v:=9144) Leaf071W007Join_1_2 Leaf071W007Join_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem Leaf071W007Join_3_0 : Block grid 71 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=19499) (v:=10958) Leaf071W007Join_2_0 Leaf071W007Join_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem leaf071_007 : Covered grid 30457 71 7 :=
  .leaf 71 7 30457 (by decide) (by decide) Leaf071W007Join_3_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
