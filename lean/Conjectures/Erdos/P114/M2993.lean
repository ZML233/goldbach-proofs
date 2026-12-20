import Conjectures.Erdos.P114.M2854
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_384Parts : List Piece :=
  [⟨4395008,[⟨⟨33,52⟩,false,4395008⟩],[⟨⟨7,57⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨33,35⟩,true,0⟩,⟨⟨35,37⟩,false,8790016⟩,⟨⟨37,39⟩,false,8790016⟩,⟨⟨39,41⟩,false,8790016⟩,⟨⟨41,43⟩,false,8790016⟩],[⟨⟨1,31⟩,false,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,53⟩,true,0⟩,⟨⟨53,61⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,64⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_384 : Block grid 35 8 384 385 69 :=
  single grid 35 8 384 69 ⟨1310720000,⟨1309760000,1310720000⟩,⟨-48300000,60000⟩,⟨-55923000,-41889000⟩,⟨-192600000,-189795000⟩,⟨-51282000,-39528000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_384Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_385Parts : List Piece :=
  [⟨4395008,[⟨⟨25,34⟩,false,4395008⟩,⟨⟨34,52⟩,false,4395008⟩],[⟨⟨8,57⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,8790016⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,false,8790016⟩,⟨⟨39,40⟩,false,8790016⟩,⟨⟨40,41⟩,false,8790016⟩,⟨⟨41,42⟩,false,8790016⟩],[⟨⟨1,31⟩,false,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,53⟩,true,0⟩,⟨⟨53,61⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,62⟩,true,0⟩,⟨⟨62,63⟩,true,0⟩,⟨⟨63,65⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,29⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,59⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_385 : Block grid 35 8 385 386 69 :=
  single grid 35 8 385 69 ⟨1310720000,⟨1307100000,1309880000⟩,⟨-96480000,-48180000⟩,⟨-60534000,-46590000⟩,⟨-193068000,-190410000⟩,⟨-48948000,-37161000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_385Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_386Parts : List Piece :=
  [⟨4395008,[⟨⟨34,51⟩,false,4395008⟩],[⟨⟨9,57⟩,false,0⟩]⟩,
   ⟨8790016,[⟨⟨36,37⟩,false,8790016⟩],[⟨⟨2,31⟩,false,0⟩,⟨⟨31,46⟩,false,0⟩,⟨⟨46,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨60,65⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,28⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_386 : Block grid 35 8 386 387 60 :=
  single grid 35 8 386 60 ⟨1310720000,⟨1302660000,1307220000⟩,⟨-144520000,-96360000⟩,⟨-65106000,-51264000⟩,⟨-193512000,-190995000⟩,⟨-46608000,-34791000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_386Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_387Parts : List Piece :=
  [⟨4395008,[⟨⟨35,51⟩,false,4395008⟩],[⟨⟨10,57⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨3,32⟩,false,0⟩,⟨⟨32,46⟩,false,0⟩,⟨⟨46,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨60,65⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,35⟩,false,0⟩,⟨⟨35,53⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,27⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_387 : Block grid 35 8 387 388 58 :=
  single grid 35 8 387 58 ⟨1310720000,⟨1296460000,1302780000⟩,⟨-192380000,-144400000⟩,⟨-69639000,-55905000⟩,⟨-193923000,-191553000⟩,⟨-44262000,-32412000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_387Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_388Parts : List Piece :=
  [⟨4395008,[⟨⟨35,51⟩,false,4395008⟩],[⟨⟨11,57⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨4,33⟩,false,0⟩,⟨⟨33,47⟩,false,0⟩,⟨⟨47,54⟩,false,0⟩,⟨⟨54,58⟩,false,0⟩,⟨⟨58,60⟩,false,0⟩,⟨⟨60,61⟩,false,0⟩,⟨⟨61,62⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨60,65⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,35⟩,false,0⟩,⟨⟨35,53⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,26⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_388 : Block grid 35 8 388 389 58 :=
  single grid 35 8 388 58 ⟨1310720000,⟨1288500000,1296580000⟩,⟨-239960000,-192260000⟩,⟨-74130000,-60516000⟩,⟨-194307000,-192081000⟩,⟨-41907000,-30030000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_388Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_389Parts : List Piece :=
  [⟨4395008,[⟨⟨36,50⟩,false,4395008⟩],[⟨⟨12,57⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨5,33⟩,false,0⟩,⟨⟨33,47⟩,false,0⟩,⟨⟨47,54⟩,false,0⟩,⟨⟨54,58⟩,false,0⟩,⟨⟨58,60⟩,false,0⟩,⟨⟨60,61⟩,false,0⟩,⟨⟨61,62⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,false,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨60,65⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_389 : Block grid 35 8 389 390 57 :=
  single grid 35 8 389 57 ⟨1310720000,⟨1278800000,1288620000⟩,⟨-287240000,-239840000⟩,⟨-78576000,-65088000⟩,⟨-194661000,-192582000⟩,⟨-39546000,-27645000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_389Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_390Parts : List Piece :=
  [⟨4395008,[⟨⟨36,49⟩,false,4395008⟩],[⟨⟨13,57⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨6,34⟩,false,0⟩,⟨⟨34,48⟩,false,0⟩,⟨⟨48,55⟩,false,0⟩,⟨⟨55,58⟩,false,0⟩,⟨⟨58,60⟩,false,0⟩,⟨⟨60,61⟩,false,0⟩,⟨⟨61,62⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,false,0⟩,⟨⟨48,56⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_390 : Block grid 35 8 390 391 56 :=
  single grid 35 8 390 56 ⟨1310720000,⟨1267360000,1278920000⟩,⟨-334100000,-287120000⟩,⟨-82977000,-69621000⟩,⟨-194985000,-193050000⟩,⟨-37179000,-25254000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_390Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_391Parts : List Piece :=
  [⟨4395008,[⟨⟨36,48⟩,false,4395008⟩],[⟨⟨14,56⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨7,34⟩,false,0⟩,⟨⟨34,47⟩,false,0⟩,⟨⟨47,54⟩,false,0⟩,⟨⟨54,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨1,33⟩,false,0⟩,⟨⟨33,49⟩,false,0⟩,⟨⟨49,57⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_391 : Block grid 35 8 391 392 53 :=
  single grid 35 8 391 53 ⟨1310720000,⟨1254220000,1267480000⟩,⟨-380540000,-333980000⟩,⟨-87324000,-74112000⟩,⟨-195282000,-193494000⟩,⟨-34809000,-22860000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_391Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_392Parts : List Piece :=
  [⟨4395008,[⟨⟨32,37⟩,false,4395008⟩,⟨⟨37,47⟩,false,4395008⟩],[⟨⟨15,56⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨8,34⟩,false,0⟩,⟨⟨34,47⟩,false,0⟩,⟨⟨47,54⟩,false,0⟩,⟨⟨54,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨2,34⟩,false,0⟩,⟨⟨34,50⟩,false,0⟩,⟨⟨50,58⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_392 : Block grid 35 8 392 393 53 :=
  single grid 35 8 392 53 ⟨1310720000,⟨1239360000,1254340000⟩,⟨-426440000,-380420000⟩,⟨-91623000,-78558000⟩,⟨-195546000,-193905000⟩,⟨-32430000,-20460000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_392Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_393Parts : List Piece :=
  [⟨4395008,[⟨⟨33,37⟩,false,4395008⟩,⟨⟨37,41⟩,false,4395008⟩,⟨⟨41,46⟩,false,4395008⟩],[⟨⟨16,56⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨9,35⟩,false,0⟩,⟨⟨35,48⟩,false,0⟩,⟨⟨48,54⟩,false,0⟩,⟨⟨54,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨3,34⟩,false,0⟩,⟨⟨34,50⟩,false,0⟩,⟨⟨50,58⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,41⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_393 : Block grid 35 8 393 394 52 :=
  single grid 35 8 393 52 ⟨1310720000,⟨1222820000,1239480000⟩,⟨-471780000,-426320000⟩,⟨-95865000,-82959000⟩,⟨-195783000,-194289000⟩,⟨-30048000,-18060000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_393Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_394Parts : List Piece :=
  [⟨4395008,[⟨⟨32,33⟩,false,4395008⟩,⟨⟨33,35⟩,false,4395008⟩,⟨⟨35,38⟩,false,4395008⟩,⟨⟨38,41⟩,false,4395008⟩,⟨⟨41,44⟩,false,4395008⟩],[⟨⟨18,55⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨10,35⟩,false,0⟩,⟨⟨35,48⟩,false,0⟩,⟨⟨48,54⟩,false,0⟩,⟨⟨54,57⟩,false,0⟩,⟨⟨57,61⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨4,35⟩,false,0⟩,⟨⟨35,50⟩,false,0⟩,⟨⟨50,58⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨0,41⟩,true,0⟩,⟨⟨41,62⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_394 : Block grid 35 8 394 395 49 :=
  single grid 35 8 394 49 ⟨1310720000,⟨1204640000,1222940000⟩,⟨-516460000,-471660000⟩,⟨-100047000,-87306000⟩,⟨-195990000,-194643000⟩,⟨-27663000,-15657000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_394Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_395Parts : List Piece :=
  [⟨4395008,[⟨⟨36,37⟩,false,4395008⟩,⟨⟨37,38⟩,false,4395008⟩,⟨⟨38,39⟩,false,4395008⟩,⟨⟨39,40⟩,false,4395008⟩],[⟨⟨19,55⟩,false,0⟩]⟩,
   ⟨8790016,[],[⟨⟨11,36⟩,false,0⟩,⟨⟨36,48⟩,false,0⟩,⟨⟨48,54⟩,false,0⟩]⟩,
   ⟨17580032,[],[⟨⟨5,35⟩,false,0⟩,⟨⟨35,50⟩,false,0⟩]⟩,
   ⟨35160064,[],[⟨⟨0,36⟩,false,0⟩,⟨⟨36,54⟩,false,0⟩]⟩,
   ⟨70320128,[],[⟨⟨0,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_395 : Block grid 35 8 395 396 40 :=
  single grid 35 8 395 40 ⟨1310720000,⟨1184800000,1204760000⟩,⟨-560460000,-516340000⟩,⟨-104172000,-91605000⟩,⟨-196167000,-194967000⟩,⟨-25272000,-13251000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_395Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_396Parts : List Piece :=
  [⟨70320128,[],[⟨⟨20,54⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_396 : Block grid 35 8 396 397 34 :=
  single grid 35 8 396 34 ⟨1310720000,⟨1163380000,1184920000⟩,⟨-603680000,-560340000⟩,⟨-108231000,-95847000⟩,⟨-196317000,-195264000⟩,⟨-22878000,-10842000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_396Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_397Parts : List Piece :=
  [⟨70320128,[],[⟨⟨22,53⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_397 : Block grid 35 8 397 398 31 :=
  single grid 35 8 397 31 ⟨1310720000,⟨1140380000,1163500000⟩,⟨-646100000,-603560000⟩,⟨-112227000,-100029000⟩,⟨-196434000,-195528000⟩,⟨-20478000,-8433000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_397Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_398Parts : List Piece :=
  [⟨70320128,[],[⟨⟨23,53⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_398 : Block grid 35 8 398 399 30 :=
  single grid 35 8 398 30 ⟨1310720000,⟨1115820000,1140500000⟩,⟨-687640000,-645980000⟩,⟨-116157000,-104154000⟩,⟨-196524000,-195765000⟩,⟨-18078000,-6021000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_398Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_399Parts : List Piece :=
  [⟨70320128,[],[⟨⟨25,52⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_399 : Block grid 35 8 399 400 27 :=
  single grid 35 8 399 27 ⟨1310720000,⟨1089760000,1115940000⟩,⟨-728240000,-687520000⟩,⟨-120015000,-108213000⟩,⟨-196581000,-195972000⟩,⟨-15675000,-3609000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_399Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_400Parts : List Piece :=
  [⟨70320128,[],[⟨⟨27,50⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_400 : Block grid 35 8 400 401 23 :=
  single grid 35 8 400 23 ⟨1310720000,⟨1062220000,1089880000⟩,⟨-767860000,-728120000⟩,⟨-123798000,-112209000⟩,⟨-196608000,-196149000⟩,⟨-13269000,-1197000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_400Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_401Parts : List Piece :=
  [⟨70320128,[],[⟨⟨29,49⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_401 : Block grid 35 8 401 402 20 :=
  single grid 35 8 401 20 ⟨1310720000,⟨1033240000,1062340000⟩,⟨-806440000,-767740000⟩,⟨-127512000,-116139000⟩,⟨-196608000,-196299000⟩,⟨-10860000,1215000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_401Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_402Parts : List Piece :=
  [⟨70320128,[],[⟨⟨32,47⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_402 : Block grid 35 8 402 403 15 :=
  single grid 35 8 402 15 ⟨1310720000,⟨1002860000,1033360000⟩,⟨-843940000,-806320000⟩,⟨-131145000,-119997000⟩,⟨-196608000,-196416000⟩,⟨-8451000,3627000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_402Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_403Parts : List Piece :=
  [⟨70320128,[],[⟨⟨35,45⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_403 : Block grid 35 8 403 404 10 :=
  single grid 35 8 403 10 ⟨1310720000,⟨971100000,1002980000⟩,⟨-880280000,-843820000⟩,⟨-134700000,-123780000⟩,⟨-196608000,-196506000⟩,⟨-6039000,6039000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_403Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_404Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_404 : Block grid 35 8 404 405 0 :=
  single grid 35 8 404 0 ⟨1310720000,⟨938060000,971220000⟩,⟨-915420000,-880160000⟩,⟨-138174000,-127494000⟩,⟨-196608000,-196416000⟩,⟨-3627000,8451000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_404Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_405Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_405 : Block grid 35 8 405 406 0 :=
  single grid 35 8 405 0 ⟨1310720000,⟨903720000,938180000⟩,⟨-949340000,-915300000⟩,⟨-141567000,-131127000⟩,⟨-196608000,-196299000⟩,⟨-1215000,10860000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_405Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_406Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_406 : Block grid 35 8 406 407 0 :=
  single grid 35 8 406 0 ⟨1310720000,⟨868180000,903840000⟩,⟨-981960000,-949220000⟩,⟨-144873000,-134682000⟩,⟨-196608000,-196149000⟩,⟨1197000,13269000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_406Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_407Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_407 : Block grid 35 8 407 408 0 :=
  single grid 35 8 407 0 ⟨1310720000,⟨831440000,868300000⟩,⟨-1013260000,-981840000⟩,⟨-148089000,-138156000⟩,⟨-196581000,-195972000⟩,⟨3609000,15675000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_407Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_408Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_408 : Block grid 35 8 408 409 0 :=
  single grid 35 8 408 0 ⟨1310720000,⟨793580000,831560000⟩,⟨-1043160000,-1013140000⟩,⟨-151218000,-141549000⟩,⟨-196524000,-195765000⟩,⟨6021000,18078000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_408Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_409Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_409 : Block grid 35 8 409 410 0 :=
  single grid 35 8 409 0 ⟨1310720000,⟨754660000,793700000⟩,⟨-1071680000,-1043040000⟩,⟨-154257000,-144855000⟩,⟨-196434000,-195528000⟩,⟨8433000,20478000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_409Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_410Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_410 : Block grid 35 8 410 411 0 :=
  single grid 35 8 410 0 ⟨1310720000,⟨714700000,754780000⟩,⟨-1098720000,-1071560000⟩,⟨-157203000,-148071000⟩,⟨-196317000,-195264000⟩,⟨10842000,22878000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_410Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_411Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_411 : Block grid 35 8 411 412 0 :=
  single grid 35 8 411 0 ⟨1310720000,⟨673780000,714820000⟩,⟨-1124300000,-1098600000⟩,⟨-160053000,-151200000⟩,⟨-196167000,-194967000⟩,⟨13251000,25272000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_411Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_412Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_412 : Block grid 35 8 412 413 0 :=
  single grid 35 8 412 0 ⟨1310720000,⟨631940000,673900000⟩,⟨-1148340000,-1124180000⟩,⟨-162807000,-154239000⟩,⟨-195990000,-194643000⟩,⟨15657000,27663000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_412Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_413Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_413 : Block grid 35 8 413 414 0 :=
  single grid 35 8 413 0 ⟨1310720000,⟨589240000,632060000⟩,⟨-1170820000,-1148220000⟩,⟨-165465000,-157185000⟩,⟨-195783000,-194289000⟩,⟨18060000,30048000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_413Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_414Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_414 : Block grid 35 8 414 415 0 :=
  single grid 35 8 414 0 ⟨1310720000,⟨545760000,589360000⟩,⟨-1191720000,-1170700000⟩,⟨-168021000,-160035000⟩,⟨-195546000,-193905000⟩,⟨20460000,32430000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_414Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_415Parts : List Piece :=
  [⟨70320128,[],[]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_415 : Block grid 35 8 415 416 0 :=
  single grid 35 8 415 0 ⟨1310720000,⟨501520000,545880000⟩,⟨-1211000000,-1191600000⟩,⟨-170475000,-162789000⟩,⟨-195282000,-193494000⟩,⟨22860000,34809000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_415Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_0 : Block grid 35 8 384 386 138 :=
  SexticBands.join (i:=384) (j:=385) (k:=386) (u:=69) (v:=69) r035_008_384 r035_008_385
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_1 : Block grid 35 8 386 388 118 :=
  SexticBands.join (i:=386) (j:=387) (k:=388) (u:=60) (v:=58) r035_008_386 r035_008_387
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_2 : Block grid 35 8 388 390 115 :=
  SexticBands.join (i:=388) (j:=389) (k:=390) (u:=58) (v:=57) r035_008_388 r035_008_389
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_3 : Block grid 35 8 390 392 109 :=
  SexticBands.join (i:=390) (j:=391) (k:=392) (u:=56) (v:=53) r035_008_390 r035_008_391
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_4 : Block grid 35 8 392 394 105 :=
  SexticBands.join (i:=392) (j:=393) (k:=394) (u:=53) (v:=52) r035_008_392 r035_008_393
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_5 : Block grid 35 8 394 396 89 :=
  SexticBands.join (i:=394) (j:=395) (k:=396) (u:=49) (v:=40) r035_008_394 r035_008_395
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_6 : Block grid 35 8 396 398 65 :=
  SexticBands.join (i:=396) (j:=397) (k:=398) (u:=34) (v:=31) r035_008_396 r035_008_397
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_7 : Block grid 35 8 398 400 57 :=
  SexticBands.join (i:=398) (j:=399) (k:=400) (u:=30) (v:=27) r035_008_398 r035_008_399
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_8 : Block grid 35 8 400 402 43 :=
  SexticBands.join (i:=400) (j:=401) (k:=402) (u:=23) (v:=20) r035_008_400 r035_008_401
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_9 : Block grid 35 8 402 404 25 :=
  SexticBands.join (i:=402) (j:=403) (k:=404) (u:=15) (v:=10) r035_008_402 r035_008_403
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_10 : Block grid 35 8 404 406 0 :=
  SexticBands.join (i:=404) (j:=405) (k:=406) (u:=0) (v:=0) r035_008_404 r035_008_405
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_11 : Block grid 35 8 406 408 0 :=
  SexticBands.join (i:=406) (j:=407) (k:=408) (u:=0) (v:=0) r035_008_406 r035_008_407
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_12 : Block grid 35 8 408 410 0 :=
  SexticBands.join (i:=408) (j:=409) (k:=410) (u:=0) (v:=0) r035_008_408 r035_008_409
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_13 : Block grid 35 8 410 412 0 :=
  SexticBands.join (i:=410) (j:=411) (k:=412) (u:=0) (v:=0) r035_008_410 r035_008_411
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_14 : Block grid 35 8 412 414 0 :=
  SexticBands.join (i:=412) (j:=413) (k:=414) (u:=0) (v:=0) r035_008_412 r035_008_413
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_0_15 : Block grid 35 8 414 416 0 :=
  SexticBands.join (i:=414) (j:=415) (k:=416) (u:=0) (v:=0) r035_008_414 r035_008_415
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_1_0 : Block grid 35 8 384 388 256 :=
  SexticBands.join (i:=384) (j:=386) (k:=388) (u:=138) (v:=118) partA035W008R384_0_0 partA035W008R384_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_1_1 : Block grid 35 8 388 392 224 :=
  SexticBands.join (i:=388) (j:=390) (k:=392) (u:=115) (v:=109) partA035W008R384_0_2 partA035W008R384_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_1_2 : Block grid 35 8 392 396 194 :=
  SexticBands.join (i:=392) (j:=394) (k:=396) (u:=105) (v:=89) partA035W008R384_0_4 partA035W008R384_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_1_3 : Block grid 35 8 396 400 122 :=
  SexticBands.join (i:=396) (j:=398) (k:=400) (u:=65) (v:=57) partA035W008R384_0_6 partA035W008R384_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_1_4 : Block grid 35 8 400 404 68 :=
  SexticBands.join (i:=400) (j:=402) (k:=404) (u:=43) (v:=25) partA035W008R384_0_8 partA035W008R384_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_1_5 : Block grid 35 8 404 408 0 :=
  SexticBands.join (i:=404) (j:=406) (k:=408) (u:=0) (v:=0) partA035W008R384_0_10 partA035W008R384_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_1_6 : Block grid 35 8 408 412 0 :=
  SexticBands.join (i:=408) (j:=410) (k:=412) (u:=0) (v:=0) partA035W008R384_0_12 partA035W008R384_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_1_7 : Block grid 35 8 412 416 0 :=
  SexticBands.join (i:=412) (j:=414) (k:=416) (u:=0) (v:=0) partA035W008R384_0_14 partA035W008R384_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_2_0 : Block grid 35 8 384 392 480 :=
  SexticBands.join (i:=384) (j:=388) (k:=392) (u:=256) (v:=224) partA035W008R384_1_0 partA035W008R384_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_2_1 : Block grid 35 8 392 400 316 :=
  SexticBands.join (i:=392) (j:=396) (k:=400) (u:=194) (v:=122) partA035W008R384_1_2 partA035W008R384_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_2_2 : Block grid 35 8 400 408 68 :=
  SexticBands.join (i:=400) (j:=404) (k:=408) (u:=68) (v:=0) partA035W008R384_1_4 partA035W008R384_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_2_3 : Block grid 35 8 408 416 0 :=
  SexticBands.join (i:=408) (j:=412) (k:=416) (u:=0) (v:=0) partA035W008R384_1_6 partA035W008R384_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_3_0 : Block grid 35 8 384 400 796 :=
  SexticBands.join (i:=384) (j:=392) (k:=400) (u:=480) (v:=316) partA035W008R384_2_0 partA035W008R384_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_3_1 : Block grid 35 8 400 416 68 :=
  SexticBands.join (i:=400) (j:=408) (k:=416) (u:=68) (v:=0) partA035W008R384_2_2 partA035W008R384_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R384_4_0 : Block grid 35 8 384 416 864 :=
  SexticBands.join (i:=384) (j:=400) (k:=416) (u:=796) (v:=68) partA035W008R384_3_0 partA035W008R384_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA035W008R384 : Block grid 35 8 384 416 864 := partA035W008R384_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
section
namespace EHP.Certificates.SexticBands.ThreeQuarters
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_352Parts : List Piece :=
  [⟨8790016,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩],[⟨⟨0,40⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_352 : Block grid 35 8 352 353 61 :=
  single grid 35 8 352 61 ⟨1310720000,⟨501520000,545880000⟩,⟨1191600000,1211000000⟩,⟨93732000,106209000⟩,⟨-162807000,-155724000⟩,⟨-120015000,-110220000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_352Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_353Parts : List Piece :=
  [⟨8790016,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩],[⟨⟨0,42⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_353 : Block grid 35 8 353 354 63 :=
  single grid 35 8 353 63 ⟨1310720000,⟨545760000,589360000⟩,⟨1170700000,1191720000⟩,⟨89463000,102117000⟩,⟨-164148000,-157185000⟩,⟨-118095000,-108213000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_353Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_354Parts : List Piece :=
  [⟨8790016,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩],[⟨⟨0,43⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_354 : Block grid 35 8 354 355 65 :=
  single grid 35 8 354 65 ⟨1310720000,⟨589240000,632060000⟩,⟨1148220000,1170820000⟩,⟨85140000,97962000⟩,⟨-165465000,-158622000⟩,⟨-116157000,-106191000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_354Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_355Parts : List Piece :=
  [⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩,⟨⟨31,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,40⟩,true,0⟩,⟨⟨40,42⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩],[⟨⟨0,45⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_355 : Block grid 35 8 355 356 67 :=
  single grid 35 8 355 67 ⟨1310720000,⟨631940000,673900000⟩,⟨1124180000,1148340000⟩,⟨80766000,93750000⟩,⟨-166755000,-160035000⟩,⟨-114201000,-104154000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_355Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_356Parts : List Piece :=
  [⟨17580032,[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩,⟨⟨21,32⟩,true,0⟩,⟨⟨32,43⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,35⟩,true,0⟩,⟨⟨35,47⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_356 : Block grid 35 8 356 357 68 :=
  single grid 35 8 356 68 ⟨1310720000,⟨673780000,714820000⟩,⟨1098600000,1124300000⟩,⟨76341000,89481000⟩,⟨-168021000,-161424000⟩,⟨-112227000,-102099000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_356Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_357Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,40⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩,⟨⟨22,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩,⟨⟨39,42⟩,true,0⟩,⟨⟨42,45⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_357 : Block grid 35 8 357 358 70 :=
  single grid 35 8 357 70 ⟨1310720000,⟨714700000,754780000⟩,⟨1071560000,1098720000⟩,⟨71871000,85158000⟩,⟨-169260000,-162789000⟩,⟨-110238000,-100029000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_357Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_358Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,true,0⟩,⟨⟨38,41⟩,true,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩,⟨⟨23,34⟩,true,0⟩,⟨⟨34,46⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,50⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_358 : Block grid 35 8 358 359 71 :=
  single grid 35 8 358 71 ⟨1310720000,⟨754660000,793700000⟩,⟨1043040000,1071680000⟩,⟨67359000,80784000⟩,⟨-170475000,-164130000⟩,⟨-108231000,-97944000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_358Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_359Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,42⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,25⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,45⟩,true,0⟩,⟨⟨46,48⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨45,52⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_359 : Block grid 35 8 359 360 72 :=
  single grid 35 8 359 72 ⟨1310720000,⟨793580000,831560000⟩,⟨1013140000,1043160000⟩,⟨62805000,76359000⟩,⟨-171666000,-165447000⟩,⟨-106209000,-95847000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_359Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_360Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,43⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,24⟩,true,0⟩,⟨⟨24,36⟩,true,0⟩,⟨⟨36,42⟩,true,0⟩,⟨⟨42,49⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,53⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_360 : Block grid 35 8 360 361 73 :=
  single grid 35 8 360 73 ⟨1310720000,⟨831440000,868300000⟩,⟨981840000,1013260000⟩,⟨58215000,71889000⟩,⟨-172827000,-166737000⟩,⟨-104172000,-93732000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_360Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_361Parts : List Piece :=
  [⟨17580032,[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,44⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,24⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,50⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨48,55⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_361 : Block grid 35 8 361 362 74 :=
  single grid 35 8 361 74 ⟨1310720000,⟨868180000,903840000⟩,⟨949220000,981960000⟩,⟨53589000,67377000⟩,⟨-173967000,-168003000⟩,⟨-102117000,-91605000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_361Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_362Parts : List Piece :=
  [⟨17580032,[⟨⟨0,23⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩],[⟨⟨0,45⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,23⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,48⟩,true,0⟩,⟨⟨48,50⟩,true,0⟩,⟨⟨50,52⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,56⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_362 : Block grid 35 8 362 363 75 :=
  single grid 35 8 362 75 ⟨1310720000,⟨903720000,938180000⟩,⟨915300000,949340000⟩,⟨48930000,62823000⟩,⟨-175077000,-169242000⟩,⟨-100047000,-89463000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_362Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_363Parts : List Piece :=
  [⟨8790016,[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩],[⟨⟨0,46⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,22⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,37⟩,true,0⟩,⟨⟨37,43⟩,true,0⟩,⟨⟨43,50⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩,⟨⟨46,53⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨50,58⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_363 : Block grid 35 8 363 364 75 :=
  single grid 35 8 363 75 ⟨1310720000,⟨938060000,971220000⟩,⟨880160000,915420000⟩,⟨44244000,58233000⟩,⟨-176163000,-170457000⟩,⟨-97962000,-87306000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_363Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_364Parts : List Piece :=
  [⟨8790016,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩],[⟨⟨0,47⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,19⟩,true,0⟩,⟨⟨23,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩],[⟨⟨0,25⟩,true,0⟩,⟨⟨25,38⟩,true,0⟩,⟨⟨38,44⟩,true,0⟩,⟨⟨44,51⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,22⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩,⟨⟨46,49⟩,true,0⟩,⟨⟨49,51⟩,true,0⟩,⟨⟨51,53⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,22⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,54⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,59⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_364 : Block grid 35 8 364 365 76 :=
  single grid 35 8 364 76 ⟨1310720000,⟨971100000,1002980000⟩,⟨843820000,880280000⟩,⟨39528000,53607000⟩,⟨-177219000,-171648000⟩,⟨-95865000,-85140000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_364Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_365Parts : List Piece :=
  [⟨8790016,[⟨⟨0,21⟩,true,0⟩,⟨⟨21,31⟩,true,0⟩],[⟨⟨0,48⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,19⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,45⟩,true,0⟩,⟨⟨45,52⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,50⟩,true,0⟩,⟨⟨50,54⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,21⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,55⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,60⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_365 : Block grid 35 8 365 366 75 :=
  single grid 35 8 365 75 ⟨1310720000,⟨1002860000,1033360000⟩,⟨806320000,843940000⟩,⟨34791000,48948000⟩,⟨-178251000,-172809000⟩,⟨-93750000,-82959000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_365Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_366Parts : List Piece :=
  [⟨8790016,[⟨⟨0,10⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩,⟨⟨26,32⟩,true,0⟩,⟨⟨32,37⟩,true,0⟩],[⟨⟨0,49⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,19⟩,true,0⟩,⟨⟨24,29⟩,true,0⟩],[⟨⟨0,26⟩,true,0⟩,⟨⟨26,39⟩,true,0⟩,⟨⟨39,46⟩,true,0⟩,⟨⟨46,53⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,51⟩,true,0⟩,⟨⟨51,55⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,56⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_366 : Block grid 35 8 366 367 74 :=
  single grid 35 8 366 74 ⟨1310720000,⟨1033240000,1062340000⟩,⟨767740000,806440000⟩,⟨30030000,44262000⟩,⟨-179256000,-173949000⟩,⟨-91623000,-80766000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_366Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_367Parts : List Piece :=
  [⟨8790016,[⟨⟨0,11⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩,⟨⟨27,33⟩,true,0⟩],[⟨⟨0,50⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨24,29⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,40⟩,true,0⟩,⟨⟨40,47⟩,true,0⟩,⟨⟨47,54⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,56⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,57⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_367 : Block grid 35 8 367 368 73 :=
  single grid 35 8 367 73 ⟨1310720000,⟨1062220000,1089880000⟩,⟨728120000,767860000⟩,⟨25254000,39546000⟩,⟨-180234000,-175059000⟩,⟨-89481000,-78558000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_367Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_368Parts : List Piece :=
  [⟨8790016,[⟨⟨0,11⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩,⟨⟨27,33⟩,true,0⟩],[⟨⟨0,51⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,16⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩],[⟨⟨0,27⟩,true,0⟩,⟨⟨27,41⟩,true,0⟩,⟨⟨41,48⟩,true,0⟩,⟨⟨48,55⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,57⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_368 : Block grid 35 8 368 369 73 :=
  single grid 35 8 368 73 ⟨1310720000,⟨1089760000,1115940000⟩,⟨687520000,728240000⟩,⟨20460000,34809000⟩,⟨-181185000,-176145000⟩,⟨-87324000,-76341000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_368Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_369Parts : List Piece :=
  [⟨8790016,[⟨⟨0,11⟩,true,0⟩,⟨⟨16,22⟩,true,0⟩,⟨⟨27,33⟩,true,0⟩],[⟨⟨0,52⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,14⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,56⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,58⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,20⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨56,65⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_369 : Block grid 35 8 369 370 73 :=
  single grid 35 8 369 73 ⟨1310720000,⟨1115820000,1140500000⟩,⟨645980000,687640000⟩,⟨15657000,30048000⟩,⟨-182109000,-177201000⟩,⟨-85158000,-74112000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_369Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_370Parts : List Piece :=
  [⟨8790016,[⟨⟨0,11⟩,true,0⟩,⟨⟨27,33⟩,true,0⟩,⟨⟨33,39⟩,true,0⟩],[⟨⟨0,52⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,12⟩,true,0⟩,⟨⟨26,29⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩],[⟨⟨0,28⟩,true,0⟩,⟨⟨28,42⟩,true,0⟩,⟨⟨42,49⟩,true,0⟩,⟨⟨49,53⟩,true,0⟩,⟨⟨53,57⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,55⟩,true,0⟩,⟨⟨55,59⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,57⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_370 : Block grid 35 8 370 371 74 :=
  single grid 35 8 370 74 ⟨1310720000,⟨1140380000,1163500000⟩,⟨603560000,646100000⟩,⟨10842000,25272000⟩,⟨-183003000,-178233000⟩,⟨-82977000,-71871000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_370Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_371Parts : List Piece :=
  [⟨8790016,[⟨⟨0,9⟩,true,0⟩,⟨⟨20,28⟩,true,0⟩,⟨⟨28,36⟩,true,0⟩],[⟨⟨0,53⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,10⟩,true,0⟩,⟨⟨27,30⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,50⟩,true,0⟩,⟨⟨50,54⟩,true,0⟩,⟨⟨54,56⟩,true,0⟩,⟨⟨56,58⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,58⟩,true,0⟩,⟨⟨58,60⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,61⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_371 : Block grid 35 8 371 372 75 :=
  single grid 35 8 371 75 ⟨1310720000,⟨1163380000,1184920000⟩,⟨560340000,603680000⟩,⟨6021000,20478000⟩,⟨-183873000,-179238000⟩,⟨-80784000,-69621000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_371Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_372Parts : List Piece :=
  [⟨8790016,[⟨⟨17,21⟩,true,0⟩,⟨⟨21,29⟩,true,0⟩,⟨⟨29,33⟩,true,0⟩,⟨⟨33,37⟩,true,0⟩,⟨⟨37,41⟩,true,0⟩],[⟨⟨0,54⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,10⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,43⟩,true,0⟩,⟨⟨43,58⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,60⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,62⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_372 : Block grid 35 8 372 373 75 :=
  single grid 35 8 372 75 ⟨1310720000,⟨1184800000,1204760000⟩,⟨516340000,560460000⟩,⟨1197000,15675000⟩,⟨-184713000,-180216000⟩,⟨-78576000,-67359000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_372Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_373Parts : List Piece :=
  [⟨8790016,[⟨⟨21,29⟩,true,0⟩,⟨⟨29,33⟩,true,0⟩,⟨⟨33,37⟩,true,0⟩,⟨⟨37,41⟩,true,0⟩,⟨⟨41,46⟩,false,8790016⟩],[⟨⟨1,54⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,10⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩],[⟨⟨0,29⟩,true,0⟩,⟨⟨29,44⟩,true,0⟩,⟨⟨44,51⟩,true,0⟩,⟨⟨51,59⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,61⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,63⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,52⟩,true,0⟩,⟨⟨52,61⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_373 : Block grid 35 8 373 374 76 :=
  single grid 35 8 373 76 ⟨1310720000,⟨1204640000,1222940000⟩,⟨471660000,516460000⟩,⟨-3627000,10860000⟩,⟨-185526000,-181167000⟩,⟨-76359000,-65088000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_373Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_374Parts : List Piece :=
  [⟨8790016,[⟨⟨22,30⟩,true,0⟩,⟨⟨30,38⟩,false,8790016⟩,⟨⟨38,46⟩,false,8790016⟩],[⟨⟨1,55⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,10⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,52⟩,true,0⟩,⟨⟨52,56⟩,true,0⟩,⟨⟨56,60⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,62⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨60,64⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,35⟩,true,0⟩,⟨⟨35,53⟩,true,0⟩,⟨⟨53,62⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_374 : Block grid 35 8 374 375 76 :=
  single grid 35 8 374 76 ⟨1310720000,⟨1222820000,1239480000⟩,⟨426320000,471780000⟩,⟨-8451000,6039000⟩,⟨-186309000,-182091000⟩,⟨-74130000,-62805000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_374Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_375Parts : List Piece :=
  [⟨8790016,[⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,34⟩,true,0⟩,⟨⟨34,38⟩,true,0⟩,⟨⟨38,46⟩,false,8790016⟩],[⟨⟨1,55⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,10⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,60⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩,⟨⟨61,63⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨54,63⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_375 : Block grid 35 8 375 376 77 :=
  single grid 35 8 375 77 ⟨1310720000,⟨1239360000,1254340000⟩,⟨380420000,426440000⟩,⟨-13269000,1215000⟩,⟨-187068000,-182985000⟩,⟨-71889000,-60516000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_375Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_376Parts : List Piece :=
  [⟨8790016,[⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,35⟩,true,0⟩,⟨⟨35,39⟩,true,0⟩,⟨⟨39,43⟩,false,8790016⟩],[⟨⟨2,56⟩,false,0⟩]⟩,
   ⟨13185024,[⟨⟨0,9⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩],[⟨⟨0,30⟩,true,0⟩,⟨⟨30,45⟩,true,0⟩,⟨⟨45,53⟩,true,0⟩,⟨⟨53,61⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,63⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,32⟩,true,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨56,65⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩,⟨⟨63,72⟩,false,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_376 : Block grid 35 8 376 377 73 :=
  single grid 35 8 376 73 ⟨1310720000,⟨1254220000,1267480000⟩,⟨333980000,380540000⟩,⟨-18078000,-3609000⟩,⟨-187797000,-183855000⟩,⟨-69639000,-58215000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_376Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_377Parts : List Piece :=
  [⟨8790016,[⟨⟨27,31⟩,true,0⟩,⟨⟨31,38⟩,false,8790016⟩,⟨⟨38,46⟩,false,8790016⟩],[⟨⟨2,56⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,58⟩,true,0⟩,⟨⟨58,60⟩,true,0⟩,⟨⟨60,62⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,49⟩,true,0⟩,⟨⟨49,57⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,36⟩,true,0⟩,⟨⟨36,54⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_377 : Block grid 35 8 377 378 71 :=
  single grid 35 8 377 71 ⟨1310720000,⟨1267360000,1278920000⟩,⟨287120000,334100000⟩,⟨-22878000,-8433000⟩,⟨-188496000,-184695000⟩,⟨-67377000,-55905000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_377Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_378Parts : List Piece :=
  [⟨8790016,[⟨⟨28,32⟩,true,0⟩,⟨⟨32,39⟩,false,8790016⟩,⟨⟨39,46⟩,false,8790016⟩],[⟨⟨3,56⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,31⟩,true,0⟩,⟨⟨31,46⟩,true,0⟩,⟨⟨46,54⟩,true,0⟩,⟨⟨54,62⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨50,58⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,33⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_378 : Block grid 35 8 378 379 70 :=
  single grid 35 8 378 70 ⟨1310720000,⟨1278800000,1288620000⟩,⟨239840000,287240000⟩,⟨-27663000,-13251000⟩,⟨-189168000,-185508000⟩,⟨-65106000,-53589000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_378Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_379Parts : List Piece :=
  [⟨8790016,[⟨⟨28,32⟩,true,0⟩,⟨⟨32,35⟩,true,0⟩,⟨⟨35,39⟩,true,0⟩,⟨⟨39,46⟩,false,8790016⟩],[⟨⟨3,57⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,31⟩,false,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,61⟩,true,0⟩,⟨⟨61,62⟩,true,0⟩,⟨⟨62,63⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,33⟩,true,0⟩,⟨⟨33,50⟩,true,0⟩,⟨⟨58,67⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,37⟩,true,0⟩,⟨⟨37,56⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_379 : Block grid 35 8 379 380 71 :=
  single grid 35 8 379 71 ⟨1310720000,⟨1288500000,1296580000⟩,⟨192260000,239960000⟩,⟨-32430000,-18060000⟩,⟨-189813000,-186291000⟩,⟨-62823000,-51264000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_379Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_380Parts : List Piece :=
  [⟨8790016,[⟨⟨29,33⟩,true,0⟩,⟨⟨33,39⟩,false,8790016⟩,⟨⟨39,46⟩,false,8790016⟩],[⟨⟨4,57⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,31⟩,false,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,59⟩,true,0⟩,⟨⟨59,63⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,59⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,32⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_380 : Block grid 35 8 380 381 70 :=
  single grid 35 8 380 70 ⟨1310720000,⟨1296460000,1302780000⟩,⟨144400000,192380000⟩,⟨-37179000,-22860000⟩,⟨-190428000,-187050000⟩,⟨-60534000,-48930000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_380Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_381Parts : List Piece :=
  [⟨8790016,[⟨⟨27,30⟩,true,0⟩,⟨⟨30,33⟩,true,0⟩,⟨⟨33,36⟩,true,0⟩,⟨⟨36,39⟩,true,0⟩,⟨⟨39,45⟩,false,8790016⟩],[⟨⟨5,57⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,31⟩,false,0⟩,⟨⟨31,47⟩,true,0⟩,⟨⟨47,55⟩,true,0⟩,⟨⟨55,63⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨59,68⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩,⟨⟨38,57⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_381 : Block grid 35 8 381 382 70 :=
  single grid 35 8 381 70 ⟨1310720000,⟨1302660000,1307220000⟩,⟨96360000,144520000⟩,⟨-41907000,-27645000⟩,⟨-191013000,-187779000⟩,⟨-58233000,-46590000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_381Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_382Parts : List Piece :=
  [⟨8790016,[⟨⟨28,31⟩,true,0⟩,⟨⟨31,34⟩,true,0⟩,⟨⟨34,39⟩,false,8790016⟩,⟨⟨39,42⟩,false,8790016⟩,⟨⟨42,45⟩,false,8790016⟩],[⟨⟨5,57⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,60⟩,true,0⟩,⟨⟨60,64⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨51,60⟩,true,0⟩]⟩,
   ⟨70320128,[⟨⟨0,31⟩,true,0⟩],[⟨⟨0,38⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_382 : Block grid 35 8 382 383 69 :=
  single grid 35 8 382 69 ⟨1310720000,⟨1307100000,1309880000⟩,⟨48180000,96480000⟩,⟨-46608000,-32412000⟩,⟨-191571000,-188478000⟩,⟨-55923000,-44244000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_382Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private def r035_008_383Parts : List Piece :=
  [⟨8790016,[⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,8790016⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,8790016⟩,⟨⟨39,41⟩,false,8790016⟩,⟨⟨41,44⟩,false,8790016⟩],[⟨⟨6,57⟩,false,0⟩]⟩,
   ⟨17580032,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,32⟩,false,0⟩,⟨⟨32,48⟩,true,0⟩,⟨⟨48,56⟩,true,0⟩,⟨⟨56,64⟩,false,0⟩]⟩,
   ⟨35160064,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,34⟩,true,0⟩,⟨⟨34,51⟩,true,0⟩,⟨⟨60,69⟩,false,0⟩]⟩,
   ⟨70320128,[⟨⟨0,30⟩,true,0⟩],[⟨⟨0,39⟩,true,0⟩,⟨⟨39,58⟩,true,0⟩]⟩]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem r035_008_383 : Block grid 35 8 383 384 70 :=
  single grid 35 8 383 70 ⟨1310720000,⟨1309760000,1310720000⟩,⟨-60000,48300000⟩,⟨-51282000,-37161000⟩,⟨-192099000,-189150000⟩,⟨-53607000,-41889000⟩,⟨0,0⟩⟩
    (by rfl) r035_008_383Parts (by decide +kernel)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_0 : Block grid 35 8 352 354 124 :=
  SexticBands.join (i:=352) (j:=353) (k:=354) (u:=61) (v:=63) r035_008_352 r035_008_353
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_1 : Block grid 35 8 354 356 132 :=
  SexticBands.join (i:=354) (j:=355) (k:=356) (u:=65) (v:=67) r035_008_354 r035_008_355
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_2 : Block grid 35 8 356 358 138 :=
  SexticBands.join (i:=356) (j:=357) (k:=358) (u:=68) (v:=70) r035_008_356 r035_008_357
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_3 : Block grid 35 8 358 360 143 :=
  SexticBands.join (i:=358) (j:=359) (k:=360) (u:=71) (v:=72) r035_008_358 r035_008_359
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_4 : Block grid 35 8 360 362 147 :=
  SexticBands.join (i:=360) (j:=361) (k:=362) (u:=73) (v:=74) r035_008_360 r035_008_361
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_5 : Block grid 35 8 362 364 150 :=
  SexticBands.join (i:=362) (j:=363) (k:=364) (u:=75) (v:=75) r035_008_362 r035_008_363
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_6 : Block grid 35 8 364 366 151 :=
  SexticBands.join (i:=364) (j:=365) (k:=366) (u:=76) (v:=75) r035_008_364 r035_008_365
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_7 : Block grid 35 8 366 368 147 :=
  SexticBands.join (i:=366) (j:=367) (k:=368) (u:=74) (v:=73) r035_008_366 r035_008_367
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_8 : Block grid 35 8 368 370 146 :=
  SexticBands.join (i:=368) (j:=369) (k:=370) (u:=73) (v:=73) r035_008_368 r035_008_369
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_9 : Block grid 35 8 370 372 149 :=
  SexticBands.join (i:=370) (j:=371) (k:=372) (u:=74) (v:=75) r035_008_370 r035_008_371
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_10 : Block grid 35 8 372 374 151 :=
  SexticBands.join (i:=372) (j:=373) (k:=374) (u:=75) (v:=76) r035_008_372 r035_008_373
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_11 : Block grid 35 8 374 376 153 :=
  SexticBands.join (i:=374) (j:=375) (k:=376) (u:=76) (v:=77) r035_008_374 r035_008_375
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_12 : Block grid 35 8 376 378 144 :=
  SexticBands.join (i:=376) (j:=377) (k:=378) (u:=73) (v:=71) r035_008_376 r035_008_377
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_13 : Block grid 35 8 378 380 141 :=
  SexticBands.join (i:=378) (j:=379) (k:=380) (u:=70) (v:=71) r035_008_378 r035_008_379
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_14 : Block grid 35 8 380 382 140 :=
  SexticBands.join (i:=380) (j:=381) (k:=382) (u:=70) (v:=70) r035_008_380 r035_008_381
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_0_15 : Block grid 35 8 382 384 139 :=
  SexticBands.join (i:=382) (j:=383) (k:=384) (u:=69) (v:=70) r035_008_382 r035_008_383
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_1_0 : Block grid 35 8 352 356 256 :=
  SexticBands.join (i:=352) (j:=354) (k:=356) (u:=124) (v:=132) partA035W008R352_0_0 partA035W008R352_0_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_1_1 : Block grid 35 8 356 360 281 :=
  SexticBands.join (i:=356) (j:=358) (k:=360) (u:=138) (v:=143) partA035W008R352_0_2 partA035W008R352_0_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_1_2 : Block grid 35 8 360 364 297 :=
  SexticBands.join (i:=360) (j:=362) (k:=364) (u:=147) (v:=150) partA035W008R352_0_4 partA035W008R352_0_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_1_3 : Block grid 35 8 364 368 298 :=
  SexticBands.join (i:=364) (j:=366) (k:=368) (u:=151) (v:=147) partA035W008R352_0_6 partA035W008R352_0_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_1_4 : Block grid 35 8 368 372 295 :=
  SexticBands.join (i:=368) (j:=370) (k:=372) (u:=146) (v:=149) partA035W008R352_0_8 partA035W008R352_0_9
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_1_5 : Block grid 35 8 372 376 304 :=
  SexticBands.join (i:=372) (j:=374) (k:=376) (u:=151) (v:=153) partA035W008R352_0_10 partA035W008R352_0_11
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_1_6 : Block grid 35 8 376 380 285 :=
  SexticBands.join (i:=376) (j:=378) (k:=380) (u:=144) (v:=141) partA035W008R352_0_12 partA035W008R352_0_13
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_1_7 : Block grid 35 8 380 384 279 :=
  SexticBands.join (i:=380) (j:=382) (k:=384) (u:=140) (v:=139) partA035W008R352_0_14 partA035W008R352_0_15
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_2_0 : Block grid 35 8 352 360 537 :=
  SexticBands.join (i:=352) (j:=356) (k:=360) (u:=256) (v:=281) partA035W008R352_1_0 partA035W008R352_1_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_2_1 : Block grid 35 8 360 368 595 :=
  SexticBands.join (i:=360) (j:=364) (k:=368) (u:=297) (v:=298) partA035W008R352_1_2 partA035W008R352_1_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_2_2 : Block grid 35 8 368 376 599 :=
  SexticBands.join (i:=368) (j:=372) (k:=376) (u:=295) (v:=304) partA035W008R352_1_4 partA035W008R352_1_5
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_2_3 : Block grid 35 8 376 384 564 :=
  SexticBands.join (i:=376) (j:=380) (k:=384) (u:=285) (v:=279) partA035W008R352_1_6 partA035W008R352_1_7
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_3_0 : Block grid 35 8 352 368 1132 :=
  SexticBands.join (i:=352) (j:=360) (k:=368) (u:=537) (v:=595) partA035W008R352_2_0 partA035W008R352_2_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_3_1 : Block grid 35 8 368 384 1163 :=
  SexticBands.join (i:=368) (j:=376) (k:=384) (u:=599) (v:=564) partA035W008R352_2_2 partA035W008R352_2_3
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem partA035W008R352_4_0 : Block grid 35 8 352 384 2295 :=
  SexticBands.join (i:=352) (j:=368) (k:=384) (u:=1132) (v:=1163) partA035W008R352_3_0 partA035W008R352_3_1
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
theorem blockA035W008R352 : Block grid 35 8 352 384 2295 := partA035W008R352_4_0
end EHP.Certificates.SexticBands.ThreeQuarters
end
