import Conjectures.Erdos.P114.M3547
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I080Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I080 : Rows grid tA026W006 26 6 80 81 :=
  rows_single (checked_row grid tA026W006 26 6 80 ⟨1310720000,⟨-501640000,-411080000⟩,⟨1210880000,1244620000⟩,⟨-185124000,-158044500⟩,⟨176085900,196608000⟩,⟨-19278000,9000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I080Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I081Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I081 : Rows grid tA026W006 26 6 81 82 :=
  rows_single (checked_row grid tA026W006 26 6 81 ⟨1310720000,⟨-411200000,-318400000⟩,⟨1244500000,1271480000⟩,⟨-188151000,-161757000⟩,⟨175608000,196557000⟩,⟨-24075000,-4333500⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I081Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I082Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I082 : Rows grid tA026W006 26 6 82 83 :=
  rows_single (checked_row grid tA026W006 26 6 82 ⟨1310720000,⟨-318520000,-224020000⟩,⟨1271360000,1291480000⟩,⟨-190722000,-165080700⟩,⟨175022100,196380000⟩,⟨-28857000,-8672400⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I082Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I083Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I083 : Rows grid tA026W006 26 6 83 84 :=
  rows_single (checked_row grid tA026W006 26 6 83 ⟨1310720000,⟨-224140000,-128400000⟩,⟨1291360000,1304460000⟩,⟨-192837000,-168007500⟩,⟨174333600,196083000⟩,⟨-33621000,-13008600⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I083Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I084Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I084 : Rows grid tA026W006 26 6 84 85 :=
  rows_single (checked_row grid tA026W006 26 6 84 ⟨1310720000,⟨-128520000,-32100000⟩,⟨1304340000,1310380000⟩,⟨-194487000,-170529300⟩,⟨173537100,195669000⟩,⟨-38364000,-17334000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I084Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I085Parts : Array SexticBands.Piece := #[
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
private theorem rA026W006I085 : Rows grid tA026W006 26 6 85 86 :=
  rows_single (checked_row grid tA026W006 26 6 85 ⟨1310720000,⟨-32220000,64360000⟩,⟨1309080000,1310720000⟩,⟨-195669000,-172638000⟩,⟨172638000,195138000⟩,⟨-43086000,-21651300⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I085Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I086Parts : Array SexticBands.Piece := #[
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
private theorem rA026W006I086 : Rows grid tA026W006 26 6 86 87 :=
  rows_single (checked_row grid tA026W006 26 6 86 ⟨1310720000,⟨64240000,160500000⟩,⟨1300800000,1309200000⟩,⟨-196380000,-174333600⟩,⟨171633600,194487000⟩,⟨-47778000,-25955100⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I086Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I087Parts : Array SexticBands.Piece := #[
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
private theorem rA026W006I087 : Rows grid tA026W006 26 6 87 88 :=
  rows_single (checked_row grid tA026W006 26 6 87 ⟨1310720000,⟨160380000,255760000⟩,⟨1285460000,1300920000⟩,⟨-196608000,-175608000⟩,⟨170529300,193722000⟩,⟨-52446000,-30242700⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I087Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I088Parts : Array SexticBands.Piece := #[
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
private theorem rA026W006I088 : Rows grid tA026W006 26 6 88 89 :=
  rows_single (checked_row grid tA026W006 26 6 88 ⟨1310720000,⟨255640000,349640000⟩,⟨1263180000,1285580000⟩,⟨-196608000,-176458500⟩,⟨169319700,192837000⟩,⟨-57081000,-34511400⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I088Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I089Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I089 : Rows grid tA026W006 26 6 89 90 :=
  rows_single (checked_row grid tA026W006 26 6 89 ⟨1310720000,⟨349520000,441620000⟩,⟨1234040000,1263300000⟩,⟨-196608000,-176085900⟩,⟨168007500,191838000⟩,⟨-61680000,-38761200⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I089Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I090Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I090 : Rows grid tA026W006 26 6 90 91 :=
  rows_single (checked_row grid tA026W006 26 6 90 ⟨1310720000,⟨441500000,531200000⟩,⟨1198200000,1234160000⟩,⟨-196557000,-175022100⟩,⟨166595400,190722000⟩,⟨-66243000,-42984000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I090Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I091Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I091 : Rows grid tA026W006 26 6 91 92 :=
  rows_single (checked_row grid tA026W006 26 6 91 ⟨1310720000,⟨531080000,617920000⟩,⟨1155880000,1198320000⟩,⟨-196083000,-173537100⟩,⟨165080700,189495000⟩,⟨-70767000,-47185200⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I091Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I092Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I092 : Rows grid tA026W006 26 6 92 93 :=
  rows_single (checked_row grid tA026W006 26 6 92 ⟨1310720000,⟨617800000,701280000⟩,⟨1107300000,1156000000⟩,⟨-195138000,-171633600⟩,⟨163468800,188151000⟩,⟨-75246000,-51356700⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I092Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I093Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I093 : Rows grid tA026W006 26 6 93 94 :=
  rows_single (checked_row grid tA026W006 26 6 93 ⟨1310720000,⟨701160000,780840000⟩,⟨1052720000,1107420000⟩,⟨-193722000,-169319700⟩,⟨161757000,186693000⟩,⟨-79680000,-55495800⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I093Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I094Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨4,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨2,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I094 : Rows grid tA026W006 26 6 94 95 :=
  rows_single (checked_row grid tA026W006 26 6 94 ⟨1310720000,⟨780720000,856180000⟩,⟨992420000,1052840000⟩,⟨-191838000,-166595400⟩,⟨159948000,185124000⟩,⟨-84069000,-59602500⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I094Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I095Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,7⟩,false,0⟩,⟨⟨7,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I095 : Rows grid tA026W006 26 6 95 96 :=
  rows_single (checked_row grid tA026W006 26 6 95 ⟨1310720000,⟨856060000,926860000⟩,⟨926740000,992540000⟩,⟨-189495000,-163468800⟩,⟨158044500,183441000⟩,⟨-88404000,-63674100⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I095Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B080T082 : Rows grid tA026W006 26 6 80 82 :=
  rows_join (l:=80) (m:=81) (u:=82) rA026W006I080 rA026W006I081
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B082T084 : Rows grid tA026W006 26 6 82 84 :=
  rows_join (l:=82) (m:=83) (u:=84) rA026W006I082 rA026W006I083
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B084T086 : Rows grid tA026W006 26 6 84 86 :=
  rows_join (l:=84) (m:=85) (u:=86) rA026W006I084 rA026W006I085
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B086T088 : Rows grid tA026W006 26 6 86 88 :=
  rows_join (l:=86) (m:=87) (u:=88) rA026W006I086 rA026W006I087
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B088T090 : Rows grid tA026W006 26 6 88 90 :=
  rows_join (l:=88) (m:=89) (u:=90) rA026W006I088 rA026W006I089
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B090T092 : Rows grid tA026W006 26 6 90 92 :=
  rows_join (l:=90) (m:=91) (u:=92) rA026W006I090 rA026W006I091
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B092T094 : Rows grid tA026W006 26 6 92 94 :=
  rows_join (l:=92) (m:=93) (u:=94) rA026W006I092 rA026W006I093
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B094T096 : Rows grid tA026W006 26 6 94 96 :=
  rows_join (l:=94) (m:=95) (u:=96) rA026W006I094 rA026W006I095
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B080T084 : Rows grid tA026W006 26 6 80 84 :=
  rows_join (l:=80) (m:=82) (u:=84) blockA026W006I080B080T082 blockA026W006I080B082T084
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B084T088 : Rows grid tA026W006 26 6 84 88 :=
  rows_join (l:=84) (m:=86) (u:=88) blockA026W006I080B084T086 blockA026W006I080B086T088
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B088T092 : Rows grid tA026W006 26 6 88 92 :=
  rows_join (l:=88) (m:=90) (u:=92) blockA026W006I080B088T090 blockA026W006I080B090T092
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B092T096 : Rows grid tA026W006 26 6 92 96 :=
  rows_join (l:=92) (m:=94) (u:=96) blockA026W006I080B092T094 blockA026W006I080B094T096
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B080T088 : Rows grid tA026W006 26 6 80 88 :=
  rows_join (l:=80) (m:=84) (u:=88) blockA026W006I080B080T084 blockA026W006I080B084T088
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I080B088T096 : Rows grid tA026W006 26 6 88 96 :=
  rows_join (l:=88) (m:=92) (u:=96) blockA026W006I080B088T092 blockA026W006I080B092T096
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA026W006I080 : Rows grid tA026W006 26 6 80 96 :=
  rows_join (l:=80) (m:=88) (u:=96) blockA026W006I080B080T088 blockA026W006I080B088T096
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I112Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨4,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I112 : Rows grid tA026W006 26 6 112 113 :=
  rows_single (checked_row grid tA026W006 26 6 112 ⟨1310720000,⟨1170700000,1211000000⟩,⟨-589360000,-501520000⟩,⟨-88404000,-59602500⟩,⟨112244400,139029000⟩,⟨-151989000,-125109900⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I112Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I113Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨2,4⟩,false,0⟩,⟨⟨4,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,false,9830400⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,10⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I113 : Rows grid tA026W006 26 6 113 114 :=
  rows_single (checked_row grid tA026W006 26 6 113 ⟨1310720000,⟨1124180000,1170820000⟩,⟨-673900000,-589240000⟩,⟨-79680000,-51356700⟩,⟨108853200,135576000⟩,⟨-155004000,-128144700⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I113Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I114Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨6,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨1,7⟩,false,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I114 : Rows grid tA026W006 26 6 114 115 :=
  rows_single (checked_row grid tA026W006 26 6 114 ⟨1310720000,⟨1071560000,1124300000⟩,⟨-754780000,-673780000⟩,⟨-70767000,-42984000⟩,⟨105397200,132042000⟩,⟨-157926000,-131098500⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I114Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I115Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,22⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I115 : Rows grid tA026W006 26 6 115 116 :=
  rows_single (checked_row grid tA026W006 26 6 115 ⟨1310720000,⟨1013140000,1071680000⟩,⟨-831560000,-754660000⟩,⟨-61680000,-34511400⟩,⟨101879100,128427000⟩,⟨-160752000,-133976700⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I115Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I116Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨2,7⟩,false,0⟩,⟨⟨7,9⟩,true,0⟩,⟨⟨9,12⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,false,6553600⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,18⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,22⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I116 : Rows grid tA026W006 26 6 116 117 :=
  rows_single (checked_row grid tA026W006 26 6 116 ⟨1310720000,⟨949220000,1013260000⟩,⟨-903840000,-831440000⟩,⟨-52446000,-25955100⟩,⟨98296200,124734000⟩,⟨-163482000,-136773900⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I116Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I117Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨5,9⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨1,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I117 : Rows grid tA026W006 26 6 117 118 :=
  rows_single (checked_row grid tA026W006 26 6 117 ⟨1310720000,⟨880160000,949340000⟩,⟨-971220000,-903720000⟩,⟨-43086000,-17334000⟩,⟨94656600,120966000⟩,⟨-166113000,-139487400⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I117Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I118Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨3,10⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I118 : Rows grid tA026W006 26 6 118 119 :=
  rows_single (checked_row grid tA026W006 26 6 118 ⟨1310720000,⟨806320000,880280000⟩,⟨-1033360000,-971100000⟩,⟨-33621000,-8672400⟩,⟨90960300,117126000⟩,⟨-168645000,-142117200⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I118Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I119Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨2,10⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I119 : Rows grid tA026W006 26 6 119 120 :=
  rows_single (checked_row grid tA026W006 26 6 119 ⟨1310720000,⟨728120000,806440000⟩,⟨-1089880000,-1033240000⟩,⟨-24075000,9000⟩,⟨87207300,113217000⟩,⟨-171075000,-144660600⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I119Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I120Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨1,10⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,11⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I120 : Rows grid tA026W006 26 6 120 121 :=
  rows_single (checked_row grid tA026W006 26 6 120 ⟨1310720000,⟨645980000,728240000⟩,⟨-1140500000,-1089760000⟩,⟨-14472000,9654000⟩,⟨83403000,109236000⟩,⟨-173400000,-147117600⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I120Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I121Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨1,9⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,11⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I121 : Rows grid tA026W006 26 6 121 122 :=
  rows_single (checked_row grid tA026W006 26 6 121 ⟨1310720000,⟨560340000,646100000⟩,⟨-1184920000,-1140380000⟩,⟨-4833000,19278000⟩,⟨79547400,105192000⟩,⟨-175623000,-149485500⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I121Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I122Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,2⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,10⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,11⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I122 : Rows grid tA026W006 26 6 122 123 :=
  rows_single (checked_row grid tA026W006 26 6 122 ⟨1310720000,⟨471660000,560460000⟩,⟨-1222940000,-1184800000⟩,⟨4333500,28857000⟩,⟨75645900,101085000⟩,⟨-177738000,-151764300⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I122Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I123Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I123 : Rows grid tA026W006 26 6 123 124 :=
  rows_single (checked_row grid tA026W006 26 6 123 ⟨1310720000,⟨380420000,471780000⟩,⟨-1254340000,-1222820000⟩,⟨13008600,38364000⟩,⟨71695800,96915000⟩,⟨-179748000,-153951300⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I123Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I124Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I124 : Rows grid tA026W006 26 6 124 125 :=
  rows_single (checked_row grid tA026W006 26 6 124 ⟨1310720000,⟨287120000,380540000⟩,⟨-1278920000,-1254220000⟩,⟨21651300,47778000⟩,⟨67705200,92688000⟩,⟨-181650000,-156043800⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I124Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I125Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I125 : Rows grid tA026W006 26 6 125 126 :=
  rows_single (checked_row grid tA026W006 26 6 125 ⟨1310720000,⟨192260000,287240000⟩,⟨-1296580000,-1278800000⟩,⟨30242700,57081000⟩,⟨63674100,88404000⟩,⟨-183441000,-158044500⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I125Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I126Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I126 : Rows grid tA026W006 26 6 126 127 :=
  rows_single (checked_row grid tA026W006 26 6 126 ⟨1310720000,⟨96360000,192380000⟩,⟨-1307220000,-1296460000⟩,⟨38761200,66243000⟩,⟨59602500,84069000⟩,⟨-185124000,-159948000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I126Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I127Parts : Array SexticBands.Piece := #[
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
private theorem rA026W006I127 : Rows grid tA026W006 26 6 127 128 :=
  rows_single (checked_row grid tA026W006 26 6 127 ⟨1310720000,⟨-60000,96480000⟩,⟨-1310720000,-1307100000⟩,⟨47185200,75246000⟩,⟨55495800,79680000⟩,⟨-186693000,-161757000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I127Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B112T114 : Rows grid tA026W006 26 6 112 114 :=
  rows_join (l:=112) (m:=113) (u:=114) rA026W006I112 rA026W006I113
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B114T116 : Rows grid tA026W006 26 6 114 116 :=
  rows_join (l:=114) (m:=115) (u:=116) rA026W006I114 rA026W006I115
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B116T118 : Rows grid tA026W006 26 6 116 118 :=
  rows_join (l:=116) (m:=117) (u:=118) rA026W006I116 rA026W006I117
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B118T120 : Rows grid tA026W006 26 6 118 120 :=
  rows_join (l:=118) (m:=119) (u:=120) rA026W006I118 rA026W006I119
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B120T122 : Rows grid tA026W006 26 6 120 122 :=
  rows_join (l:=120) (m:=121) (u:=122) rA026W006I120 rA026W006I121
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B122T124 : Rows grid tA026W006 26 6 122 124 :=
  rows_join (l:=122) (m:=123) (u:=124) rA026W006I122 rA026W006I123
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B124T126 : Rows grid tA026W006 26 6 124 126 :=
  rows_join (l:=124) (m:=125) (u:=126) rA026W006I124 rA026W006I125
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B126T128 : Rows grid tA026W006 26 6 126 128 :=
  rows_join (l:=126) (m:=127) (u:=128) rA026W006I126 rA026W006I127
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B112T116 : Rows grid tA026W006 26 6 112 116 :=
  rows_join (l:=112) (m:=114) (u:=116) blockA026W006I112B112T114 blockA026W006I112B114T116
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B116T120 : Rows grid tA026W006 26 6 116 120 :=
  rows_join (l:=116) (m:=118) (u:=120) blockA026W006I112B116T118 blockA026W006I112B118T120
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B120T124 : Rows grid tA026W006 26 6 120 124 :=
  rows_join (l:=120) (m:=122) (u:=124) blockA026W006I112B120T122 blockA026W006I112B122T124
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B124T128 : Rows grid tA026W006 26 6 124 128 :=
  rows_join (l:=124) (m:=126) (u:=128) blockA026W006I112B124T126 blockA026W006I112B126T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B112T120 : Rows grid tA026W006 26 6 112 120 :=
  rows_join (l:=112) (m:=116) (u:=120) blockA026W006I112B112T116 blockA026W006I112B116T120
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I112B120T128 : Rows grid tA026W006 26 6 120 128 :=
  rows_join (l:=120) (m:=124) (u:=128) blockA026W006I112B120T124 blockA026W006I112B124T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA026W006I112 : Rows grid tA026W006 26 6 112 128 :=
  rows_join (l:=112) (m:=120) (u:=128) blockA026W006I112B112T120 blockA026W006I112B120T128
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I144Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[⟨⟨0,4⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,false,32768000⟩],[⟨⟨0,8⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,false,36044800⟩],[⟨⟨0,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I144 : Rows grid tA026W006 26 6 144 145 :=
  rows_single (checked_row grid tA026W006 26 6 144 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨-501640000,-411080000⟩,⟨158044500,185124000⟩,⟨-19278000,9000⟩,⟨-196608000,-176085900⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I144Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I145Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[⟨⟨0,4⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,false,32768000⟩],[⟨⟨0,8⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I145 : Rows grid tA026W006 26 6 145 146 :=
  rows_single (checked_row grid tA026W006 26 6 145 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨-411200000,-318400000⟩,⟨161757000,188151000⟩,⟨-24075000,-4333500⟩,⟨-196557000,-175608000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I145Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I146Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,4⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I146 : Rows grid tA026W006 26 6 146 147 :=
  rows_single (checked_row grid tA026W006 26 6 146 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨-318520000,-224020000⟩,⟨165080700,190722000⟩,⟨-28857000,-8672400⟩,⟨-196380000,-175022100⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I146Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I147Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,false,36044800⟩],[⟨⟨0,11⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I147 : Rows grid tA026W006 26 6 147 148 :=
  rows_single (checked_row grid tA026W006 26 6 147 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨-224140000,-128400000⟩,⟨168007500,192837000⟩,⟨-33621000,-13008600⟩,⟨-196083000,-174333600⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I147Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I148Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I148 : Rows grid tA026W006 26 6 148 149 :=
  rows_single (checked_row grid tA026W006 26 6 148 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨-128520000,-32100000⟩,⟨170529300,194487000⟩,⟨-38364000,-17334000⟩,⟨-195669000,-173537100⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I148Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I149Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I149 : Rows grid tA026W006 26 6 149 150 :=
  rows_single (checked_row grid tA026W006 26 6 149 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-32220000,64360000⟩,⟨172638000,195669000⟩,⟨-43086000,-21651300⟩,⟨-195138000,-172638000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I149Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I150Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨1,2⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I150 : Rows grid tA026W006 26 6 150 151 :=
  rows_single (checked_row grid tA026W006 26 6 150 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨64240000,160500000⟩,⟨174333600,196380000⟩,⟨-47778000,-25955100⟩,⟨-194487000,-171633600⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I150Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I151Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I151 : Rows grid tA026W006 26 6 151 152 :=
  rows_single (checked_row grid tA026W006 26 6 151 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨160380000,255760000⟩,⟨175608000,196608000⟩,⟨-52446000,-30242700⟩,⟨-193722000,-170529300⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I151Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I152Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I152 : Rows grid tA026W006 26 6 152 153 :=
  rows_single (checked_row grid tA026W006 26 6 152 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨255640000,349640000⟩,⟨176458500,196608000⟩,⟨-57081000,-34511400⟩,⟨-192837000,-169319700⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I152Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I153Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,false,36044800⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I153 : Rows grid tA026W006 26 6 153 154 :=
  rows_single (checked_row grid tA026W006 26 6 153 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨349520000,441620000⟩,⟨176085900,196608000⟩,⟨-61680000,-38761200⟩,⟨-191838000,-168007500⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I153Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I154Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I154 : Rows grid tA026W006 26 6 154 155 :=
  rows_single (checked_row grid tA026W006 26 6 154 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨441500000,531200000⟩,⟨175022100,196557000⟩,⟨-66243000,-42984000⟩,⟨-190722000,-166595400⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I154Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I155Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,false,36044800⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I155 : Rows grid tA026W006 26 6 155 156 :=
  rows_single (checked_row grid tA026W006 26 6 155 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨531080000,617920000⟩,⟨173537100,196083000⟩,⟨-70767000,-47185200⟩,⟨-189495000,-165080700⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I155Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I156Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I156 : Rows grid tA026W006 26 6 156 157 :=
  rows_single (checked_row grid tA026W006 26 6 156 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨617800000,701280000⟩,⟨171633600,195138000⟩,⟨-75246000,-51356700⟩,⟨-188151000,-163468800⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I156Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I157Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I157 : Rows grid tA026W006 26 6 157 158 :=
  rows_single (checked_row grid tA026W006 26 6 157 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨701160000,780840000⟩,⟨169319700,193722000⟩,⟨-79680000,-55495800⟩,⟨-186693000,-161757000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I157Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I158Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I158 : Rows grid tA026W006 26 6 158 159 :=
  rows_single (checked_row grid tA026W006 26 6 158 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨780720000,856180000⟩,⟨166595400,191838000⟩,⟨-84069000,-59602500⟩,⟨-185124000,-159948000⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I158Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA026W006I159Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA026W006I159 : Rows grid tA026W006 26 6 159 160 :=
  rows_single (checked_row grid tA026W006 26 6 159 ⟨1310720000,⟨-992540000,-926740000⟩,⟨856060000,926860000⟩,⟨163468800,189495000⟩,⟨-88404000,-63674100⟩,⟨-183441000,-158044500⟩,⟨0,0⟩⟩
    (by rfl) rA026W006I159Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B144T146 : Rows grid tA026W006 26 6 144 146 :=
  rows_join (l:=144) (m:=145) (u:=146) rA026W006I144 rA026W006I145
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B146T148 : Rows grid tA026W006 26 6 146 148 :=
  rows_join (l:=146) (m:=147) (u:=148) rA026W006I146 rA026W006I147
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B148T150 : Rows grid tA026W006 26 6 148 150 :=
  rows_join (l:=148) (m:=149) (u:=150) rA026W006I148 rA026W006I149
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B150T152 : Rows grid tA026W006 26 6 150 152 :=
  rows_join (l:=150) (m:=151) (u:=152) rA026W006I150 rA026W006I151
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B152T154 : Rows grid tA026W006 26 6 152 154 :=
  rows_join (l:=152) (m:=153) (u:=154) rA026W006I152 rA026W006I153
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B154T156 : Rows grid tA026W006 26 6 154 156 :=
  rows_join (l:=154) (m:=155) (u:=156) rA026W006I154 rA026W006I155
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B156T158 : Rows grid tA026W006 26 6 156 158 :=
  rows_join (l:=156) (m:=157) (u:=158) rA026W006I156 rA026W006I157
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B158T160 : Rows grid tA026W006 26 6 158 160 :=
  rows_join (l:=158) (m:=159) (u:=160) rA026W006I158 rA026W006I159
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B144T148 : Rows grid tA026W006 26 6 144 148 :=
  rows_join (l:=144) (m:=146) (u:=148) blockA026W006I144B144T146 blockA026W006I144B146T148
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B148T152 : Rows grid tA026W006 26 6 148 152 :=
  rows_join (l:=148) (m:=150) (u:=152) blockA026W006I144B148T150 blockA026W006I144B150T152
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B152T156 : Rows grid tA026W006 26 6 152 156 :=
  rows_join (l:=152) (m:=154) (u:=156) blockA026W006I144B152T154 blockA026W006I144B154T156
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B156T160 : Rows grid tA026W006 26 6 156 160 :=
  rows_join (l:=156) (m:=158) (u:=160) blockA026W006I144B156T158 blockA026W006I144B158T160
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B144T152 : Rows grid tA026W006 26 6 144 152 :=
  rows_join (l:=144) (m:=148) (u:=152) blockA026W006I144B144T148 blockA026W006I144B148T152
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA026W006I144B152T160 : Rows grid tA026W006 26 6 152 160 :=
  rows_join (l:=152) (m:=156) (u:=160) blockA026W006I144B152T156 blockA026W006I144B156T160
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA026W006I144 : Rows grid tA026W006 26 6 144 160 :=
  rows_join (l:=144) (m:=152) (u:=160) blockA026W006I144B144T152 blockA026W006I144B152T160
end EHP.Certificates.SexticProjectedPhase.F675_750
end
