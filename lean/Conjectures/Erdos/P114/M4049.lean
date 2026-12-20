import Conjectures.Erdos.P114.M3901
section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I160Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I160 : Rows grid tA010W005 10 5 160 161 :=
  rows_single (checked_row grid tA010W005 10 5 160 ⟨1310720000,⟨-926860000,-856060000⟩,⟨926740000,992540000⟩,⟨146645700,175624200⟩,⟨-112260600,-85265600⟩,⟨-145916100,-116511100⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I160Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I161Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I161 : Rows grid tA010W005 10 5 161 162 :=
  rows_single (checked_row grid tA010W005 10 5 161 ⟨1310720000,⟨-856180000,-780720000⟩,⟨992420000,1052840000⟩,⟨144759700,174349800⟩,⟨-115584300,-88290100⟩,⟨-143415900,-114128300⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I161Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I162Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I162 : Rows grid tA010W005 10 5 162 163 :=
  rows_single (checked_row grid tA010W005 10 5 162 ⟨1310720000,⟨-780840000,-701160000⟩,⟨1052720000,1107420000⟩,⟨142526400,172654200⟩,⟨-118837800,-91261700⟩,⟨-140826600,-111676500⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I162Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I163Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I163 : Rows grid tA010W005 10 5 163 164 :=
  rows_single (checked_row grid tA010W005 10 5 163 ⟨1310720000,⟨-701280000,-617800000⟩,⟨1107300000,1156000000⟩,⟨139948100,170545500⟩,⟨-122018400,-94178100⟩,⟨-138156300,-109160300⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I163Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I164Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I164 : Rows grid tA010W005 10 5 164 165 :=
  rows_single (checked_row grid tA010W005 10 5 164 ⟨1310720000,⟨-617920000,-531080000⟩,⟨1155880000,1198320000⟩,⟨137034000,168023700⟩,⟨-125126100,-97039300⟩,⟨-135402300,-106575100⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I164Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I165Parts : Array SexticBands.Piece := #[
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
private theorem rA010W005I165 : Rows grid tA010W005 10 5 165 166 :=
  rows_single (checked_row grid tA010W005 10 5 165 ⟨1310720000,⟨-531200000,-441500000⟩,⟨1198200000,1234160000⟩,⟨133788700,165096900⟩,⟨-128160900,-99840700⟩,⟨-132564600,-103927800⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I165Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I166Parts : Array SexticBands.Piece := #[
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
private theorem rA010W005I166 : Rows grid tA010W005 10 5 166 167 :=
  rows_single (checked_row grid tA010W005 10 5 166 ⟨1310720000,⟨-441620000,-349520000⟩,⟨1234040000,1263300000⟩,⟨130221400,161773200⟩,⟨-131114700,-102580000⟩,⟨-129648600,-101218400⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I166Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I167Parts : Array SexticBands.Piece := #[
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
private theorem rA010W005I167 : Rows grid tA010W005 10 5 167 168 :=
  rows_single (checked_row grid tA010W005 10 5 167 ⟨1310720000,⟨-349640000,-255640000⟩,⟨1263180000,1285580000⟩,⟨126339000,158060700⟩,⟨-133992900,-105259500⟩,⟨-126654300,-98446900⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I167Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I168Parts : Array SexticBands.Piece := #[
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
private theorem rA010W005I168 : Rows grid tA010W005 10 5 168 169 :=
  rows_single (checked_row grid tA010W005 10 5 168 ⟨1310720000,⟨-255760000,-160380000⟩,⟨1285460000,1300920000⟩,⟨122155300,153967500⟩,⟨-136790100,-107876900⟩,⟨-123581700,-95615600⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I168Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I169Parts : Array SexticBands.Piece := #[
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
private theorem rA010W005I169 : Rows grid tA010W005 10 5 169 170 :=
  rows_single (checked_row grid tA010W005 10 5 169 ⟨1310720000,⟨-160500000,-64240000⟩,⟨1300800000,1309200000⟩,⟨117674900,149501700⟩,⟨-139503600,-110427600⟩,⟨-120436200,-92726800⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I169Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I170Parts : Array SexticBands.Piece := #[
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
private theorem rA010W005I170 : Rows grid tA010W005 10 5 170 171 :=
  rows_single (checked_row grid tA010W005 10 5 170 ⟨1310720000,⟨-64360000,32220000⟩,⟨1309080000,1310720000⟩,⟨112911600,144676800⟩,⟨-142133400,-112911600⟩,⟨-117220500,-89782800⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I170Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I171Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I171 : Rows grid tA010W005 10 5 171 172 :=
  rows_single (checked_row grid tA010W005 10 5 171 ⟨1310720000,⟨32100000,128520000⟩,⟨1304340000,1310380000⟩,⟨107876900,139503600⟩,⟨-144676800,-115328900⟩,⟨-113931900,-86785900⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I171Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I172Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I172 : Rows grid tA010W005 10 5 172 173 :=
  rows_single (checked_row grid tA010W005 10 5 172 ⟨1310720000,⟨128400000,224140000⟩,⟨1291360000,1304460000⟩,⟨102580000,133992900⟩,⟨-147133800,-117674900⟩,⟨-110573100,-83733800⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I172Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I173Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I173 : Rows grid tA010W005 10 5 173 174 :=
  rows_single (checked_row grid tA010W005 10 5 173 ⟨1310720000,⟨224020000,318520000⟩,⟨1271360000,1291480000⟩,⟨97039300,128160900⟩,⟨-149501700,-119949600⟩,⟨-107149500,-80633400⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I173Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I174Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I174 : Rows grid tA010W005 10 5 174 175 :=
  rows_single (checked_row grid tA010W005 10 5 174 ⟨1310720000,⟨318400000,411200000⟩,⟨1244500000,1271480000⟩,⟨91261700,122018400⟩,⟨-151780500,-122155300⟩,⟨-103661100,-77484700⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I174Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I175Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I175 : Rows grid tA010W005 10 5 175 176 :=
  rows_single (checked_row grid tA010W005 10 5 175 ⟨1310720000,⟨411080000,501640000⟩,⟨1210880000,1244620000⟩,⟨85265600,115584300⟩,⟨-153967500,-124285100⟩,⟨-100110600,-74287700⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I175Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B160T162 : Rows grid tA010W005 10 5 160 162 :=
  rows_join (l:=160) (m:=161) (u:=162) rA010W005I160 rA010W005I161
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B162T164 : Rows grid tA010W005 10 5 162 164 :=
  rows_join (l:=162) (m:=163) (u:=164) rA010W005I162 rA010W005I163
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B164T166 : Rows grid tA010W005 10 5 164 166 :=
  rows_join (l:=164) (m:=165) (u:=166) rA010W005I164 rA010W005I165
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B166T168 : Rows grid tA010W005 10 5 166 168 :=
  rows_join (l:=166) (m:=167) (u:=168) rA010W005I166 rA010W005I167
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B168T170 : Rows grid tA010W005 10 5 168 170 :=
  rows_join (l:=168) (m:=169) (u:=170) rA010W005I168 rA010W005I169
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B170T172 : Rows grid tA010W005 10 5 170 172 :=
  rows_join (l:=170) (m:=171) (u:=172) rA010W005I170 rA010W005I171
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B172T174 : Rows grid tA010W005 10 5 172 174 :=
  rows_join (l:=172) (m:=173) (u:=174) rA010W005I172 rA010W005I173
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B174T176 : Rows grid tA010W005 10 5 174 176 :=
  rows_join (l:=174) (m:=175) (u:=176) rA010W005I174 rA010W005I175
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B160T164 : Rows grid tA010W005 10 5 160 164 :=
  rows_join (l:=160) (m:=162) (u:=164) blockA010W005I160B160T162 blockA010W005I160B162T164
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B164T168 : Rows grid tA010W005 10 5 164 168 :=
  rows_join (l:=164) (m:=166) (u:=168) blockA010W005I160B164T166 blockA010W005I160B166T168
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B168T172 : Rows grid tA010W005 10 5 168 172 :=
  rows_join (l:=168) (m:=170) (u:=172) blockA010W005I160B168T170 blockA010W005I160B170T172
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B172T176 : Rows grid tA010W005 10 5 172 176 :=
  rows_join (l:=172) (m:=174) (u:=176) blockA010W005I160B172T174 blockA010W005I160B174T176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B160T168 : Rows grid tA010W005 10 5 160 168 :=
  rows_join (l:=160) (m:=164) (u:=168) blockA010W005I160B160T164 blockA010W005I160B164T168
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I160B168T176 : Rows grid tA010W005 10 5 168 176 :=
  rows_join (l:=168) (m:=172) (u:=176) blockA010W005I160B168T172 blockA010W005I160B172T176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA010W005I160 : Rows grid tA010W005 10 5 160 176 :=
  rows_join (l:=160) (m:=168) (u:=176) blockA010W005I160B160T168 blockA010W005I160B168T176
end EHP.Certificates.SexticProjectedPhase.F575_675
end
section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I192Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,23⟩,false,3276800⟩],[⟨⟨3,26⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,30⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,31⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I192 : Rows grid tA010W005 10 5 192 193 :=
  rows_single (checked_row grid tA010W005 10 5 192 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-96480000,60000⟩,⟨-40891500,-18443700⟩,⟨-176102100,-148177500⟩,⟨-32394600,-14766000⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I192Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I193Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,23⟩,false,3276800⟩],[⟨⟨4,26⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨1,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,34⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,38⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I193 : Rows grid tA010W005 10 5 193 194 :=
  rows_single (checked_row grid tA010W005 10 5 193 ⟨1310720000,⟨1296460000,1307220000⟩,⟨-192380000,-96360000⟩,⟨-49291200,-25762300⟩,⟨-176474700,-148810000⟩,⟨-28115100,-11081400⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I193Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I194Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,16⟩,false,3276800⟩,⟨⟨16,19⟩,false,3276800⟩,⟨⟨19,22⟩,false,3276800⟩],[⟨⟨5,26⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨2,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,29⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,36⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I194 : Rows grid tA010W005 10 5 194 195 :=
  rows_single (checked_row grid tA010W005 10 5 194 ⟨1310720000,⟨1278800000,1296580000⟩,⟨-287240000,-192260000⟩,⟨-57569400,-33018800⟩,⟨-176742000,-149352800⟩,⟨-23819400,-7387600⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I194Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I195Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨13,14⟩,false,3276800⟩,⟨⟨14,15⟩,false,3276800⟩,⟨⟨15,17⟩,false,3276800⟩,⟨⟨17,19⟩,false,3276800⟩,⟨⟨19,21⟩,false,3276800⟩],[⟨⟨6,26⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨3,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,29⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,26⟩,true,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,true,0⟩,⟨⟨32,33⟩,true,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,true,0⟩,⟨⟨32,37⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,true,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,39⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I195 : Rows grid tA010W005 10 5 195 196 :=
  rows_single (checked_row grid tA010W005 10 5 195 ⟨1310720000,⟨1254220000,1278920000⟩,⟨-380540000,-287120000⟩,⟨-65709900,-40194800⟩,⟨-176901300,-149805900⟩,⟨-19510200,-3691500⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I195Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I196Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨17,18⟩,false,3276800⟩],[⟨⟨7,25⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨4,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨1,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,29⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,31⟩,true,0⟩,⟨⟨31,33⟩,true,0⟩,⟨⟨33,34⟩,true,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,true,0⟩,⟨⟨34,35⟩,true,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,true,0⟩,⟨⟨35,36⟩,true,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,true,0⟩,⟨⟨34,36⟩,true,0⟩,⟨⟨36,37⟩,true,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,true,0⟩,⟨⟨35,37⟩,true,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I196 : Rows grid tA010W005 10 5 196 197 :=
  rows_single (checked_row grid tA010W005 10 5 196 ⟨1310720000,⟨1222820000,1254340000⟩,⟨-471780000,-380420000⟩,⟨-73693800,-47274200⟩,⟨-176947200,-150169300⟩,⟨-15187500,8100⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I196Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I197Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨9,25⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨5,16⟩,false,0⟩,⟨⟨16,21⟩,false,0⟩,⟨⟨21,27⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨2,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩,⟨⟨18,27⟩,true,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,28⟩,true,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,true,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,true,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I197 : Rows grid tA010W005 10 5 197 198 :=
  rows_single (checked_row grid tA010W005 10 5 197 ⟨1310720000,⟨1184800000,1222940000⟩,⟨-560460000,-471660000⟩,⟨-81496800,-54240900⟩,⟨-176947200,-150440700⟩,⟨-10856700,4349700⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I197Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I198Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨11,24⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨6,16⟩,false,0⟩,⟨⟨16,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨3,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I198 : Rows grid tA010W005 10 5 198 199 :=
  rows_single (checked_row grid tA010W005 10 5 198 ⟨1310720000,⟨1140380000,1184920000⟩,⟨-646100000,-560340000⟩,⟨-89105400,-61074200⟩,⟨-176947200,-150544200⟩,⟨-6520500,8688600⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I198Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I199Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨13,22⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨8,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,26⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨4,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨2,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,40⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I199 : Rows grid tA010W005 10 5 199 200 :=
  rows_single (checked_row grid tA010W005 10 5 199 ⟨1310720000,⟨1089760000,1140500000⟩,⟨-728240000,-645980000⟩,⟨-96500700,-67762600⟩,⟨-176947200,-150316500⟩,⟨-2178900,13024800⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I199Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I200Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨17,20⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨10,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨6,17⟩,false,0⟩,⟨⟨17,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨3,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,true,0⟩,⟨⟨1,2⟩,true,0⟩,⟨⟨2,3⟩,false,19660800⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I200 : Rows grid tA010W005 10 5 200 201 :=
  rows_single (checked_row grid tA010W005 10 5 200 ⟨1310720000,⟨1033240000,1089880000⟩,⟨-806440000,-728120000⟩,⟨-103661100,-74287700⟩,⟨-176941800,-149999100⟩,⟨1842300,17350200⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I200Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I201Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨7,17⟩,false,0⟩,⟨⟨17,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨4,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨2,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,false,19660800⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I201 : Rows grid tA010W005 10 5 201 202 :=
  rows_single (checked_row grid tA010W005 10 5 201 ⟨1310720000,⟨971100000,1033360000⟩,⟨-880280000,-806320000⟩,⟨-110573100,-80633400⟩,⟨-176833800,-149592000⟩,⟨5540700,21667500⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I201Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I202Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨14,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨9,18⟩,false,0⟩,⟨⟨18,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨6,17⟩,false,0⟩,⟨⟨17,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨3,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨1,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I202 : Rows grid tA010W005 10 5 202 203 :=
  rows_single (checked_row grid tA010W005 10 5 202 ⟨1310720000,⟨903720000,971220000⟩,⟨-949340000,-880160000⟩,⟨-117220500,-86785900⟩,⟨-176620500,-149092900⟩,⟨9234500,25971300⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I202Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I203Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨11,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨7,18⟩,false,0⟩,⟨⟨18,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨4,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨2,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I203 : Rows grid tA010W005 10 5 203 204 :=
  rows_single (checked_row grid tA010W005 10 5 203 ⟨1310720000,⟨831440000,903840000⟩,⟨-1013260000,-949220000⟩,⟨-123581700,-92726800⟩,⟨-176301900,-148506400⟩,⟨12923700,30258900⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I203Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I204Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨14,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨9,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨6,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨4,11⟩,false,0⟩,⟨⟨11,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨2,10⟩,false,0⟩,⟨⟨10,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[⟨⟨0,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,false,36044800⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I204 : Rows grid tA010W005 10 5 204 205 :=
  rows_single (checked_row grid tA010W005 10 5 204 ⟨1310720000,⟨754660000,831560000⟩,⟨-1071680000,-1013140000⟩,⟨-129648600,-98446900⟩,⟨-175875300,-147827900⟩,⟨16606000,34527600⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I204Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I205Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨12,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨8,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨5,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,18⟩,false,0⟩,⟨⟨18,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨3,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨1,5⟩,false,0⟩,⟨⟨5,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,26⟩,false,0⟩,⟨⟨26,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,18⟩,false,0⟩,⟨⟨18,27⟩,false,0⟩,⟨⟨27,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩,⟨⟨40,41⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I205 : Rows grid tA010W005 10 5 205 206 :=
  rows_single (checked_row grid tA010W005 10 5 205 ⟨1310720000,⟨673780000,754780000⟩,⟨-1124300000,-1071560000⟩,⟨-135402300,-103927800⟩,⟨-175343400,-147062000⟩,⟨20276800,38777400⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I205Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I206Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨5,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,19⟩,false,0⟩,⟨⟨19,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨3,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨1,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,32⟩,false,0⟩,⟨⟨32,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,28⟩,false,0⟩,⟨⟨28,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,19⟩,false,0⟩,⟨⟨19,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,40⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I206 : Rows grid tA010W005 10 5 206 207 :=
  rows_single (checked_row grid tA010W005 10 5 206 ⟨1310720000,⟨589240000,673900000⟩,⟨-1170820000,-1124180000⟩,⟨-140826600,-109160300⟩,⟨-174706200,-146206400⟩,⟨23936100,43000200⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I206Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA010W005I207Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,26⟩,false,0⟩,⟨⟨26,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,20⟩,false,0⟩,⟨⟨20,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,19⟩,false,0⟩,⟨⟨19,27⟩,false,0⟩,⟨⟨27,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩,⟨⟨34,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨2,6⟩,false,0⟩,⟨⟨6,11⟩,false,0⟩,⟨⟨11,20⟩,false,0⟩,⟨⟨20,29⟩,false,0⟩,⟨⟨29,33⟩,false,0⟩,⟨⟨33,35⟩,false,0⟩,⟨⟨35,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨1,5⟩,false,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,20⟩,false,0⟩,⟨⟨20,29⟩,false,0⟩,⟨⟨29,34⟩,false,0⟩,⟨⟨34,36⟩,false,0⟩,⟨⟨36,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,20⟩,false,0⟩,⟨⟨20,30⟩,false,0⟩,⟨⟨30,35⟩,false,0⟩,⟨⟨35,37⟩,false,0⟩,⟨⟨37,38⟩,false,0⟩,⟨⟨38,39⟩,false,0⟩,⟨⟨39,40⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA010W005I207 : Rows grid tA010W005 10 5 207 208 :=
  rows_single (checked_row grid tA010W005 10 5 207 ⟨1310720000,⟨501520000,589360000⟩,⟨-1211000000,-1170700000⟩,⟨-145916100,-114128300⟩,⟨-173963700,-145265700⟩,⟨27581600,47201400⟩,⟨0,0⟩⟩
    (by rfl) rA010W005I207Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B192T194 : Rows grid tA010W005 10 5 192 194 :=
  rows_join (l:=192) (m:=193) (u:=194) rA010W005I192 rA010W005I193
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B194T196 : Rows grid tA010W005 10 5 194 196 :=
  rows_join (l:=194) (m:=195) (u:=196) rA010W005I194 rA010W005I195
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B196T198 : Rows grid tA010W005 10 5 196 198 :=
  rows_join (l:=196) (m:=197) (u:=198) rA010W005I196 rA010W005I197
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B198T200 : Rows grid tA010W005 10 5 198 200 :=
  rows_join (l:=198) (m:=199) (u:=200) rA010W005I198 rA010W005I199
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B200T202 : Rows grid tA010W005 10 5 200 202 :=
  rows_join (l:=200) (m:=201) (u:=202) rA010W005I200 rA010W005I201
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B202T204 : Rows grid tA010W005 10 5 202 204 :=
  rows_join (l:=202) (m:=203) (u:=204) rA010W005I202 rA010W005I203
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B204T206 : Rows grid tA010W005 10 5 204 206 :=
  rows_join (l:=204) (m:=205) (u:=206) rA010W005I204 rA010W005I205
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B206T208 : Rows grid tA010W005 10 5 206 208 :=
  rows_join (l:=206) (m:=207) (u:=208) rA010W005I206 rA010W005I207
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B192T196 : Rows grid tA010W005 10 5 192 196 :=
  rows_join (l:=192) (m:=194) (u:=196) blockA010W005I192B192T194 blockA010W005I192B194T196
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B196T200 : Rows grid tA010W005 10 5 196 200 :=
  rows_join (l:=196) (m:=198) (u:=200) blockA010W005I192B196T198 blockA010W005I192B198T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B200T204 : Rows grid tA010W005 10 5 200 204 :=
  rows_join (l:=200) (m:=202) (u:=204) blockA010W005I192B200T202 blockA010W005I192B202T204
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B204T208 : Rows grid tA010W005 10 5 204 208 :=
  rows_join (l:=204) (m:=206) (u:=208) blockA010W005I192B204T206 blockA010W005I192B206T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B192T200 : Rows grid tA010W005 10 5 192 200 :=
  rows_join (l:=192) (m:=196) (u:=200) blockA010W005I192B192T196 blockA010W005I192B196T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA010W005I192B200T208 : Rows grid tA010W005 10 5 200 208 :=
  rows_join (l:=200) (m:=204) (u:=208) blockA010W005I192B200T204 blockA010W005I192B204T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA010W005I192 : Rows grid tA010W005 10 5 192 208 :=
  rows_join (l:=192) (m:=200) (u:=208) blockA010W005I192B192T200 blockA010W005I192B200T208
end EHP.Certificates.SexticProjectedPhase.F575_675
end
