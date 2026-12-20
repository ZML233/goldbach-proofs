import Conjectures.Erdos.P114.M3899
section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I160Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I160 : Rows grid tA000W010 0 10 160 161 :=
  rows_single (checked_row grid tA000W010 0 10 160 ⟨1310720000,⟨-926860000,-856060000⟩,⟨926740000,992540000⟩,⟨148506400,176947200⟩,⟨-128160900,-92726800⟩,⟨-139503600,-103927800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I160Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I161Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[]⟩,
    ⟨36044800,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I161 : Rows grid tA000W010 0 10 161 162 :=
  rows_single (checked_row grid tA000W010 0 10 161 ⟨1310720000,⟨-856180000,-780720000⟩,⟨992420000,1052840000⟩,⟨147062000,176742000⟩,⟨-131114700,-95615600⟩,⟨-136790100,-101218400⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I161Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I162Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[]⟩,
    ⟨36044800,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I162 : Rows grid tA000W010 0 10 162 163 :=
  rows_single (checked_row grid tA000W010 0 10 162 ⟨1310720000,⟨-780840000,-701160000⟩,⟨1052720000,1107420000⟩,⟨145265700,176102100⟩,⟨-133992900,-98446900⟩,⟨-133992900,-98446900⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I162Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I163Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[]⟩,
    ⟨36044800,[],[]⟩,
    ⟨39321600,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I163 : Rows grid tA000W010 0 10 163 164 :=
  rows_single (checked_row grid tA000W010 0 10 163 ⟨1310720000,⟨-701280000,-617800000⟩,⟨1107300000,1156000000⟩,⟨143117500,175038300⟩,⟨-136790100,-101218400⟩,⟨-131114700,-95615600⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I163Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I164Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[]⟩,
    ⟨36044800,[],[]⟩,
    ⟨39321600,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I164 : Rows grid tA000W010 0 10 164 165 :=
  rows_single (checked_row grid tA000W010 0 10 164 ⟨1310720000,⟨-617920000,-531080000⟩,⟨1155880000,1198320000⟩,⟨140624300,173553300⟩,⟨-139503600,-103927800⟩,⟨-128160900,-92726800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I164Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I165Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[]⟩,
    ⟨36044800,[],[]⟩,
    ⟨39321600,[],[]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I165 : Rows grid tA000W010 0 10 165 166 :=
  rows_single (checked_row grid tA000W010 0 10 165 ⟨1310720000,⟨-531200000,-441500000⟩,⟨1198200000,1234160000⟩,⟨137793000,171649800⟩,⟨-142133400,-106575100⟩,⟨-125126100,-89782800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I165Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I166Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[]⟩,
    ⟨36044800,[],[]⟩,
    ⟨39321600,[],[]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I166 : Rows grid tA000W010 0 10 166 167 :=
  rows_single (checked_row grid tA000W010 0 10 166 ⟨1310720000,⟨-441620000,-349520000⟩,⟨1234040000,1263300000⟩,⟨134630500,169335900⟩,⟨-144676800,-109160300⟩,⟨-122018400,-86785900⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I166Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I167Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[]⟩,
    ⟨36044800,[],[]⟩,
    ⟨39321600,[],[]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I167 : Rows grid tA000W010 0 10 167 168 :=
  rows_single (checked_row grid tA000W010 0 10 167 ⟨1310720000,⟨-349640000,-255640000⟩,⟨1263180000,1285580000⟩,⟨131143700,166611600⟩,⟨-147133800,-111676500⟩,⟨-118837800,-83733800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I167Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I168Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[]⟩,
    ⟨36044800,[],[]⟩,
    ⟨39321600,[],[]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I168 : Rows grid tA000W010 0 10 168 169 :=
  rows_single (checked_row grid tA000W010 0 10 168 ⟨1310720000,⟨-255760000,-160380000⟩,⟨1285460000,1300920000⟩,⟨127339500,163485000⟩,⟨-149501700,-114128300⟩,⟨-115584300,-80633400⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I168Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I169Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[]⟩,
    ⟨36044800,[],[]⟩,
    ⟨39321600,[],[]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I169 : Rows grid tA000W010 0 10 169 170 :=
  rows_single (checked_row grid tA000W010 0 10 169 ⟨1310720000,⟨-160500000,-64240000⟩,⟨1300800000,1309200000⟩,⟨123229400,159964200⟩,⟨-151780500,-116511100⟩,⟨-112260600,-77484700⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I169Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I170Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[]⟩,
    ⟨36044800,[],[]⟩,
    ⟨39321600,[],[]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I170 : Rows grid tA000W010 0 10 170 171 :=
  rows_single (checked_row grid tA000W010 0 10 170 ⟨1310720000,⟨-64360000,32220000⟩,⟨1309080000,1310720000⟩,⟨118822600,156060000⟩,⟨-153967500,-118822600⟩,⟨-108869400,-74287700⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I170Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I171Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I171 : Rows grid tA000W010 0 10 171 172 :=
  rows_single (checked_row grid tA000W010 0 10 171 ⟨1310720000,⟨32100000,128520000⟩,⟨1304340000,1310380000⟩,⟨114128300,151780500⟩,⟨-156060000,-121062800⟩,⟨-105413400,-71047000⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I171Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I172Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I172 : Rows grid tA000W010 0 10 172 173 :=
  rows_single (checked_row grid tA000W010 0 10 172 ⟨1310720000,⟨128400000,224140000⟩,⟨1291360000,1304460000⟩,⟨109160300,147133800⟩,⟨-158060700,-123229400⟩,⟨-101895300,-67762600⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I172Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I173Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I173 : Rows grid tA000W010 0 10 173 174 :=
  rows_single (checked_row grid tA000W010 0 10 173 ⟨1310720000,⟨224020000,318520000⟩,⟨1271360000,1291480000⟩,⟨103927800,142133400⟩,⟨-159964200,-125322400⟩,⟨-98312400,-64439100⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I173Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I174Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I174 : Rows grid tA000W010 0 10 174 175 :=
  rows_single (checked_row grid tA000W010 0 10 174 ⟨1310720000,⟨318400000,411200000⟩,⟨1244500000,1271480000⟩,⟨98446900,136790100⟩,⟨-161773200,-127339500⟩,⟨-94672800,-61074200⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I174Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I175Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I175 : Rows grid tA000W010 0 10 175 176 :=
  rows_single (checked_row grid tA000W010 0 10 175 ⟨1310720000,⟨411080000,501640000⟩,⟨1210880000,1244620000⟩,⟨92726800,131114700⟩,⟨-163485000,-129280700⟩,⟨-90976500,-57674800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I175Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B160T162 : Rows grid tA000W010 0 10 160 162 :=
  rows_join (l:=160) (m:=161) (u:=162) rA000W010I160 rA000W010I161
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B162T164 : Rows grid tA000W010 0 10 162 164 :=
  rows_join (l:=162) (m:=163) (u:=164) rA000W010I162 rA000W010I163
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B164T166 : Rows grid tA000W010 0 10 164 166 :=
  rows_join (l:=164) (m:=165) (u:=166) rA000W010I164 rA000W010I165
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B166T168 : Rows grid tA000W010 0 10 166 168 :=
  rows_join (l:=166) (m:=167) (u:=168) rA000W010I166 rA000W010I167
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B168T170 : Rows grid tA000W010 0 10 168 170 :=
  rows_join (l:=168) (m:=169) (u:=170) rA000W010I168 rA000W010I169
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B170T172 : Rows grid tA000W010 0 10 170 172 :=
  rows_join (l:=170) (m:=171) (u:=172) rA000W010I170 rA000W010I171
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B172T174 : Rows grid tA000W010 0 10 172 174 :=
  rows_join (l:=172) (m:=173) (u:=174) rA000W010I172 rA000W010I173
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B174T176 : Rows grid tA000W010 0 10 174 176 :=
  rows_join (l:=174) (m:=175) (u:=176) rA000W010I174 rA000W010I175
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B160T164 : Rows grid tA000W010 0 10 160 164 :=
  rows_join (l:=160) (m:=162) (u:=164) blockA000W010I160B160T162 blockA000W010I160B162T164
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B164T168 : Rows grid tA000W010 0 10 164 168 :=
  rows_join (l:=164) (m:=166) (u:=168) blockA000W010I160B164T166 blockA000W010I160B166T168
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B168T172 : Rows grid tA000W010 0 10 168 172 :=
  rows_join (l:=168) (m:=170) (u:=172) blockA000W010I160B168T170 blockA000W010I160B170T172
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B172T176 : Rows grid tA000W010 0 10 172 176 :=
  rows_join (l:=172) (m:=174) (u:=176) blockA000W010I160B172T174 blockA000W010I160B174T176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B160T168 : Rows grid tA000W010 0 10 160 168 :=
  rows_join (l:=160) (m:=164) (u:=168) blockA000W010I160B160T164 blockA000W010I160B164T168
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I160B168T176 : Rows grid tA000W010 0 10 168 176 :=
  rows_join (l:=168) (m:=172) (u:=176) blockA000W010I160B168T172 blockA000W010I160B172T176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA000W010I160 : Rows grid tA000W010 0 10 160 176 :=
  rows_join (l:=160) (m:=168) (u:=176) blockA000W010I160B160T168 blockA000W010I160B168T176
end EHP.Certificates.SexticProjectedPhase.F575_675
end
section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I192Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨6,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,25⟩,false,3276800⟩],[⟨⟨2,27⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I192 : Rows grid tA000W010 0 10 192 193 :=
  rows_single (checked_row grid tA000W010 0 10 192 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-96480000,60000⟩,⟨-30258900,8100⟩,⟨-176947200,-149592000⟩,⟨-21667500,4349700⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I192Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I193Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨7,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,16⟩,true,0⟩,⟨⟨16,25⟩,false,3276800⟩],[⟨⟨3,28⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I193 : Rows grid tA000W010 0 10 193 194 :=
  rows_single (checked_row grid tA000W010 0 10 193 ⟨1310720000,⟨1296460000,1307220000⟩,⟨-192380000,-96360000⟩,⟨-38777400,-7387600⟩,⟨-176947200,-149999100⟩,⟨-17350200,8688600⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I193Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I194Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,16⟩,false,3276800⟩,⟨⟨16,25⟩,false,3276800⟩],[⟨⟨4,28⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨1,15⟩,false,0⟩,⟨⟨15,29⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,true,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I194 : Rows grid tA000W010 0 10 194 195 :=
  rows_single (checked_row grid tA000W010 0 10 194 ⟨1310720000,⟨1278800000,1296580000⟩,⟨-287240000,-192260000⟩,⟨-47201400,-14766000⟩,⟨-176947200,-150316500⟩,⟨-13024800,13024800⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I194Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I195Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨10,11⟩,true,0⟩,⟨⟨11,13⟩,false,3276800⟩,⟨⟨13,17⟩,false,3276800⟩,⟨⟨17,24⟩,false,3276800⟩],[⟨⟨5,28⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨2,15⟩,false,0⟩,⟨⟨15,29⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,40⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I195 : Rows grid tA000W010 0 10 195 196 :=
  rows_single (checked_row grid tA000W010 0 10 195 ⟨1310720000,⟨1254220000,1278920000⟩,⟨-380540000,-287120000⟩,⟨-55512000,-22109900⟩,⟨-176947200,-149999100⟩,⟨-8688600,17350200⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I195Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I196Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨12,13⟩,false,3276800⟩,⟨⟨13,15⟩,false,3276800⟩,⟨⟨15,18⟩,false,3276800⟩,⟨⟨18,24⟩,false,3276800⟩],[⟨⟨6,27⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨3,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,29⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,40⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I196 : Rows grid tA000W010 0 10 196 197 :=
  rows_single (checked_row grid tA000W010 0 10 196 ⟨1310720000,⟨1222820000,1254340000⟩,⟨-471780000,-380420000⟩,⟨-63690300,-29398600⟩,⟨-176947200,-149592000⟩,⟨-4349700,21667500⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I196Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I197Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨14,15⟩,false,3276800⟩,⟨⟨15,16⟩,false,3276800⟩,⟨⟨16,18⟩,false,3276800⟩,⟨⟨18,20⟩,false,3276800⟩,⟨⟨20,22⟩,false,3276800⟩],[⟨⟨7,27⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨4,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,29⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨1,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I197 : Rows grid tA000W010 0 10 197 198 :=
  rows_single (checked_row grid tA000W010 0 10 197 ⟨1310720000,⟨1184800000,1222940000⟩,⟨-560460000,-471660000⟩,⟨-71712000,-36616000⟩,⟨-176947200,-149092900⟩,⟨-8100,25971300⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I197Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I198Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨8,26⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨5,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨2,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I198 : Rows grid tA000W010 0 10 198 199 :=
  rows_single (checked_row grid tA000W010 0 10 198 ⟨1310720000,⟨1140380000,1184920000⟩,⟨-646100000,-560340000⟩,⟨-79563600,-43748300⟩,⟨-176901300,-148506400⟩,⟨3691500,30258900⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I198Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I199Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨10,26⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨6,17⟩,false,0⟩,⟨⟨17,22⟩,false,0⟩,⟨⟨22,28⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨3,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I199 : Rows grid tA000W010 0 10 199 200 :=
  rows_single (checked_row grid tA000W010 0 10 199 ⟨1310720000,⟨1089760000,1140500000⟩,⟨-728240000,-645980000⟩,⟨-87223500,-50772500⟩,⟨-176742000,-147827900⟩,⟨7387600,34527600⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I199Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I200Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨12,24⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨8,18⟩,false,0⟩,⟨⟨18,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨4,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨2,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I200 : Rows grid tA000W010 0 10 200 201 :=
  rows_single (checked_row grid tA000W010 0 10 200 ⟨1310720000,⟨1033240000,1089880000⟩,⟨-806440000,-728120000⟩,⟨-94672800,-57674800⟩,⟨-176474700,-147062000⟩,⟨11081400,38777400⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I200Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I201Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨15,22⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨9,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨6,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨3,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I201 : Rows grid tA000W010 0 10 201 202 :=
  rows_single (checked_row grid tA000W010 0 10 201 ⟨1310720000,⟨971100000,1033360000⟩,⟨-880280000,-806320000⟩,⟨-101895300,-64439100⟩,⟨-176102100,-146206400⟩,⟨14766000,43000200⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I201Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I202Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨11,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨7,18⟩,false,0⟩,⟨⟨18,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨4,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨2,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,false,22937600⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I202 : Rows grid tA000W010 0 10 202 203 :=
  rows_single (checked_row grid tA000W010 0 10 202 ⟨1310720000,⟨903720000,971220000⟩,⟨-949340000,-880160000⟩,⟨-108869400,-71047000⟩,⟨-175624200,-145265700⟩,⟨18443700,47201400⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I202Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I203Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨14,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨9,18⟩,false,0⟩,⟨⟨18,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨6,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨3,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨1,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,false,22937600⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,false,26214400⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,false,29491200⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I203 : Rows grid tA000W010 0 10 203 204 :=
  rows_single (checked_row grid tA000W010 0 10 203 ⟨1310720000,⟨831440000,903840000⟩,⟨-1013260000,-949220000⟩,⟨-115584300,-77484700⟩,⟨-175038300,-144235300⟩,⟨22109900,51372900⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I203Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I204Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨11,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨8,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨5,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨2,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨1,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,false,26214400⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩,⟨⟨21,31⟩,false,0⟩,⟨⟨31,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩,⟨⟨41,42⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I204 : Rows grid tA000W010 0 10 204 205 :=
  rows_single (checked_row grid tA000W010 0 10 204 ⟨1310720000,⟨754660000,831560000⟩,⟨-1071680000,-1013140000⟩,⟨-122018400,-83733800⟩,⟨-174349800,-143117500⟩,⟨25762300,55512000⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I204Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I205Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨10,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨7,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨4,11⟩,false,0⟩,⟨⟨11,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨2,10⟩,false,0⟩,⟨⟨10,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I205 : Rows grid tA000W010 0 10 205 206 :=
  rows_single (checked_row grid tA000W010 0 10 205 ⟨1310720000,⟨673780000,754780000⟩,⟨-1124300000,-1071560000⟩,⟨-128160900,-89782800⟩,⟨-173553300,-141914600⟩,⟨29398600,59618700⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I205Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I206Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨6,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,19⟩,false,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨2,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨1,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I206 : Rows grid tA000W010 0 10 206 207 :=
  rows_single (checked_row grid tA000W010 0 10 206 ⟨1310720000,⟨589240000,673900000⟩,⟨-1170820000,-1124180000⟩,⟨-133992900,-95615600⟩,⟨-172654200,-140624300⟩,⟨33018800,63690300⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I206Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W010I207Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,27⟩,false,0⟩,⟨⟨27,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨4,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,20⟩,false,0⟩,⟨⟨20,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨1,5⟩,false,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,20⟩,false,0⟩,⟨⟨20,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W010I207 : Rows grid tA000W010 0 10 207 208 :=
  rows_single (checked_row grid tA000W010 0 10 207 ⟨1310720000,⟨501520000,589360000⟩,⟨-1211000000,-1170700000⟩,⟨-139503600,-101218400⟩,⟨-171649800,-139251200⟩,⟨36616000,67721400⟩,⟨0,0⟩⟩
    (by rfl) rA000W010I207Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B192T194 : Rows grid tA000W010 0 10 192 194 :=
  rows_join (l:=192) (m:=193) (u:=194) rA000W010I192 rA000W010I193
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B194T196 : Rows grid tA000W010 0 10 194 196 :=
  rows_join (l:=194) (m:=195) (u:=196) rA000W010I194 rA000W010I195
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B196T198 : Rows grid tA000W010 0 10 196 198 :=
  rows_join (l:=196) (m:=197) (u:=198) rA000W010I196 rA000W010I197
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B198T200 : Rows grid tA000W010 0 10 198 200 :=
  rows_join (l:=198) (m:=199) (u:=200) rA000W010I198 rA000W010I199
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B200T202 : Rows grid tA000W010 0 10 200 202 :=
  rows_join (l:=200) (m:=201) (u:=202) rA000W010I200 rA000W010I201
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B202T204 : Rows grid tA000W010 0 10 202 204 :=
  rows_join (l:=202) (m:=203) (u:=204) rA000W010I202 rA000W010I203
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B204T206 : Rows grid tA000W010 0 10 204 206 :=
  rows_join (l:=204) (m:=205) (u:=206) rA000W010I204 rA000W010I205
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B206T208 : Rows grid tA000W010 0 10 206 208 :=
  rows_join (l:=206) (m:=207) (u:=208) rA000W010I206 rA000W010I207
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B192T196 : Rows grid tA000W010 0 10 192 196 :=
  rows_join (l:=192) (m:=194) (u:=196) blockA000W010I192B192T194 blockA000W010I192B194T196
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B196T200 : Rows grid tA000W010 0 10 196 200 :=
  rows_join (l:=196) (m:=198) (u:=200) blockA000W010I192B196T198 blockA000W010I192B198T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B200T204 : Rows grid tA000W010 0 10 200 204 :=
  rows_join (l:=200) (m:=202) (u:=204) blockA000W010I192B200T202 blockA000W010I192B202T204
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B204T208 : Rows grid tA000W010 0 10 204 208 :=
  rows_join (l:=204) (m:=206) (u:=208) blockA000W010I192B204T206 blockA000W010I192B206T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B192T200 : Rows grid tA000W010 0 10 192 200 :=
  rows_join (l:=192) (m:=196) (u:=200) blockA000W010I192B192T196 blockA000W010I192B196T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W010I192B200T208 : Rows grid tA000W010 0 10 200 208 :=
  rows_join (l:=200) (m:=204) (u:=208) blockA000W010I192B200T204 blockA000W010I192B204T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA000W010I192 : Rows grid tA000W010 0 10 192 208 :=
  rows_join (l:=192) (m:=200) (u:=208) blockA000W010I192B192T200 blockA000W010I192B200T208
end EHP.Certificates.SexticProjectedPhase.F575_675
end
