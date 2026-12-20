import Conjectures.Erdos.P114.M3515
section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I080Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I080 : Rows grid tA021W005 21 5 80 81 :=
  rows_single (checked_row grid tA021W005 21 5 80 ⟨1310720000,⟨-501640000,-411080000⟩,⟨1210880000,1244620000⟩,⟨-161773200,-130221400⟩,⟨148810000,176474700⟩,⟨-28115100,-11081400⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I080Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I081Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I081 : Rows grid tA021W005 21 5 81 82 :=
  rows_single (checked_row grid tA021W005 21 5 81 ⟨1310720000,⟨-411200000,-318400000⟩,⟨1244500000,1271480000⟩,⟨-165096900,-133788700⟩,⟨148177500,176102100⟩,⟨-32394600,-14766000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I081Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I082Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I082 : Rows grid tA021W005 21 5 82 83 :=
  rows_single (checked_row grid tA021W005 21 5 82 ⟨1310720000,⟨-318520000,-224020000⟩,⟨1271360000,1291480000⟩,⟨-168023700,-137034000⟩,⟨147457600,175624200⟩,⟨-36655200,-18443700⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I082Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I083Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I083 : Rows grid tA021W005 21 5 83 84 :=
  rows_single (checked_row grid tA021W005 21 5 83 ⟨1310720000,⟨-224140000,-128400000⟩,⟨1291360000,1304460000⟩,⟨-170545500,-139948100⟩,⟨146645700,175038300⟩,⟨-40891500,-22109900⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I083Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I084Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I084 : Rows grid tA021W005 21 5 84 85 :=
  rows_single (checked_row grid tA021W005 21 5 84 ⟨1310720000,⟨-128520000,-32100000⟩,⟨1304340000,1310380000⟩,⟨-172654200,-142526400⟩,⟨145746400,174349800⟩,⟨-45103500,-25762300⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I084Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I085Parts : Array SexticBands.Piece := #[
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
private theorem rA021W005I085 : Rows grid tA021W005 21 5 85 86 :=
  rows_single (checked_row grid tA021W005 21 5 85 ⟨1310720000,⟨-32220000,64360000⟩,⟨1309080000,1310720000⟩,⟨-174349800,-144759700⟩,⟨144759700,173553300⟩,⟨-49291200,-29398600⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I085Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I086Parts : Array SexticBands.Piece := #[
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
private theorem rA021W005I086 : Rows grid tA021W005 21 5 86 87 :=
  rows_single (checked_row grid tA021W005 21 5 86 ⟨1310720000,⟨64240000,160500000⟩,⟨1300800000,1309200000⟩,⟨-175624200,-146645700⟩,⟨143685600,172654200⟩,⟨-53446500,-33018800⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I086Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I087Parts : Array SexticBands.Piece := #[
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
private theorem rA021W005I087 : Rows grid tA021W005 21 5 87 88 :=
  rows_single (checked_row grid tA021W005 21 5 87 ⟨1310720000,⟨160380000,255760000⟩,⟨1285460000,1300920000⟩,⟨-176474700,-148177500⟩,⟨142526400,171649800⟩,⟨-57569400,-36616000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I087Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I088Parts : Array SexticBands.Piece := #[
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
private theorem rA021W005I088 : Rows grid tA021W005 21 5 88 89 :=
  rows_single (checked_row grid tA021W005 21 5 88 ⟨1310720000,⟨255640000,349640000⟩,⟨1263180000,1285580000⟩,⟨-176901300,-149352800⟩,⟨141279800,170545500⟩,⟨-61657200,-40194800⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I088Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I089Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I089 : Rows grid tA021W005 21 5 89 90 :=
  rows_single (checked_row grid tA021W005 21 5 89 ⟨1310720000,⟨349520000,441620000⟩,⟨1234040000,1263300000⟩,⟨-176947200,-150169300⟩,⟨139948100,169335900⟩,⟨-65709900,-43748300⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I089Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I090Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I090 : Rows grid tA021W005 21 5 90 91 :=
  rows_single (checked_row grid tA021W005 21 5 90 ⟨1310720000,⟨441500000,531200000⟩,⟨1198200000,1234160000⟩,⟨-176947200,-150316500⟩,⟨138533600,168023700⟩,⟨-69722100,-47274200⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I090Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I091Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I091 : Rows grid tA021W005 21 5 91 92 :=
  rows_single (checked_row grid tA021W005 21 5 91 ⟨1310720000,⟨531080000,617920000⟩,⟨1155880000,1198320000⟩,⟨-176941800,-149592000⟩,⟨137034000,166611600⟩,⟨-73693800,-50772500⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I091Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I092Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨2,4⟩,false,0⟩,⟨⟨4,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I092 : Rows grid tA021W005 21 5 92 93 :=
  rows_single (checked_row grid tA021W005 21 5 92 ⟨1310720000,⟨617800000,701280000⟩,⟨1107300000,1156000000⟩,⟨-176620500,-148506400⟩,⟨135451600,165096900⟩,⟨-77619600,-54240900⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I092Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I093Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I093 : Rows grid tA021W005 21 5 93 94 :=
  rows_single (checked_row grid tA021W005 21 5 93 ⟨1310720000,⟨701160000,780840000⟩,⟨1052720000,1107420000⟩,⟨-175875300,-147062000⟩,⟨133788700,163485000⟩,⟨-81496800,-57674800⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I093Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I094Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨1,3⟩,false,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I094 : Rows grid tA021W005 21 5 94 95 :=
  rows_single (checked_row grid tA021W005 21 5 94 ⟨1310720000,⟨780720000,856180000⟩,⟨992420000,1052840000⟩,⟨-174706200,-145265700⟩,⟨132045300,161773200⟩,⟨-85328100,-61074200⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I094Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I095Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I095 : Rows grid tA021W005 21 5 95 96 :=
  rows_single (checked_row grid tA021W005 21 5 95 ⟨1310720000,⟨856060000,926860000⟩,⟨926740000,992540000⟩,⟨-173118600,-143117500⟩,⟨130221400,159964200⟩,⟨-89105400,-64439100⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I095Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B080T082 : Rows grid tA021W005 21 5 80 82 :=
  rows_join (l:=80) (m:=81) (u:=82) rA021W005I080 rA021W005I081
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B082T084 : Rows grid tA021W005 21 5 82 84 :=
  rows_join (l:=82) (m:=83) (u:=84) rA021W005I082 rA021W005I083
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B084T086 : Rows grid tA021W005 21 5 84 86 :=
  rows_join (l:=84) (m:=85) (u:=86) rA021W005I084 rA021W005I085
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B086T088 : Rows grid tA021W005 21 5 86 88 :=
  rows_join (l:=86) (m:=87) (u:=88) rA021W005I086 rA021W005I087
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B088T090 : Rows grid tA021W005 21 5 88 90 :=
  rows_join (l:=88) (m:=89) (u:=90) rA021W005I088 rA021W005I089
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B090T092 : Rows grid tA021W005 21 5 90 92 :=
  rows_join (l:=90) (m:=91) (u:=92) rA021W005I090 rA021W005I091
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B092T094 : Rows grid tA021W005 21 5 92 94 :=
  rows_join (l:=92) (m:=93) (u:=94) rA021W005I092 rA021W005I093
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B094T096 : Rows grid tA021W005 21 5 94 96 :=
  rows_join (l:=94) (m:=95) (u:=96) rA021W005I094 rA021W005I095
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B080T084 : Rows grid tA021W005 21 5 80 84 :=
  rows_join (l:=80) (m:=82) (u:=84) blockA021W005I080B080T082 blockA021W005I080B082T084
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B084T088 : Rows grid tA021W005 21 5 84 88 :=
  rows_join (l:=84) (m:=86) (u:=88) blockA021W005I080B084T086 blockA021W005I080B086T088
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B088T092 : Rows grid tA021W005 21 5 88 92 :=
  rows_join (l:=88) (m:=90) (u:=92) blockA021W005I080B088T090 blockA021W005I080B090T092
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B092T096 : Rows grid tA021W005 21 5 92 96 :=
  rows_join (l:=92) (m:=94) (u:=96) blockA021W005I080B092T094 blockA021W005I080B094T096
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B080T088 : Rows grid tA021W005 21 5 80 88 :=
  rows_join (l:=80) (m:=84) (u:=88) blockA021W005I080B080T084 blockA021W005I080B084T088
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I080B088T096 : Rows grid tA021W005 21 5 88 96 :=
  rows_join (l:=88) (m:=92) (u:=96) blockA021W005I080B088T092 blockA021W005I080B092T096
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA021W005I080 : Rows grid tA021W005 21 5 80 96 :=
  rows_join (l:=80) (m:=88) (u:=96) blockA021W005I080B080T088 blockA021W005I080B088T096
end EHP.Certificates.SexticProjectedPhase.F575_675
end
section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I112Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I112 : Rows grid tA021W005 21 5 112 113 :=
  rows_single (checked_row grid tA021W005 21 5 112 ⟨1310720000,⟨1170700000,1211000000⟩,⟨-589360000,-501520000⟩,⟨-89105400,-61074200⟩,⟨88290100,115584300⟩,⟨-143415900,-114128300⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I112Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I113Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,false,9830400⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,22⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I113 : Rows grid tA021W005 21 5 113 114 :=
  rows_single (checked_row grid tA021W005 21 5 113 ⟨1310720000,⟨1124180000,1170820000⟩,⟨-673900000,-589240000⟩,⟨-81496800,-54240900⟩,⟨85265600,112260600⟩,⟨-145916100,-116511100⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I113Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I114Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I114 : Rows grid tA021W005 21 5 114 115 :=
  rows_single (checked_row grid tA021W005 21 5 114 ⟨1310720000,⟨1071560000,1124300000⟩,⟨-754780000,-673780000⟩,⟨-73693800,-47274200⟩,⟨82190500,108869400⟩,⟨-148327200,-118822600⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I114Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I115Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨1,6⟩,false,0⟩,⟨⟨6,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I115 : Rows grid tA021W005 21 5 115 116 :=
  rows_single (checked_row grid tA021W005 21 5 115 ⟨1310720000,⟨1013140000,1071680000⟩,⟨-831560000,-754660000⟩,⟨-65709900,-40194800⟩,⟨79064800,105413400⟩,⟨-150651900,-121062800⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I115Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I116Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,19⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩],[⟨⟨0,20⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,21⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I116 : Rows grid tA021W005 21 5 116 117 :=
  rows_single (checked_row grid tA021W005 21 5 116 ⟨1310720000,⟨949220000,1013260000⟩,⟨-903840000,-831440000⟩,⟨-57569400,-33018800⟩,⟨75890800,101895300⟩,⟨-152884800,-123229400⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I116Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I117Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨2,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I117 : Rows grid tA021W005 21 5 117 118 :=
  rows_single (checked_row grid tA021W005 21 5 117 ⟨1310720000,⟨880160000,949340000⟩,⟨-971220000,-903720000⟩,⟨-49291200,-25762300⟩,⟨72673100,98312400⟩,⟨-155025900,-125322400⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I117Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I118Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨1,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,11⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I118 : Rows grid tA021W005 21 5 118 119 :=
  rows_single (checked_row grid tA021W005 21 5 118 ⟨1310720000,⟨806320000,880280000⟩,⟨-1033360000,-971100000⟩,⟨-40891500,-18443700⟩,⟨69409400,94672800⟩,⟨-157072500,-127339500⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I118Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I119Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨5,6⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I119 : Rows grid tA021W005 21 5 119 120 :=
  rows_single (checked_row grid tA021W005 21 5 119 ⟨1310720000,⟨728120000,806440000⟩,⟨-1089880000,-1033240000⟩,⟨-32394600,-11081400⟩,⟨66106600,90976500⟩,⟨-159024600,-129280700⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I119Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I120Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨3,7⟩,false,0⟩]⟩,
    ⟨6553600,[],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,9⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,10⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,11⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I120 : Rows grid tA021W005 21 5 120 121 :=
  rows_single (checked_row grid tA021W005 21 5 120 ⟨1310720000,⟨645980000,728240000⟩,⟨-1140500000,-1089760000⟩,⟨-23819400,-3691500⟩,⟨62762400,87223500⟩,⟨-160882200,-131143700⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I120Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I121Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨2,7⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I121 : Rows grid tA021W005 21 5 121 122 :=
  rows_single (checked_row grid tA021W005 21 5 121 ⟨1310720000,⟨560340000,646100000⟩,⟨-1184920000,-1140380000⟩,⟨-15187500,4349700⟩,⟨59379100,83419200⟩,⟨-162642600,-132926200⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I121Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I122Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[⟨⟨1,7⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,8⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,9⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,10⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I122 : Rows grid tA021W005 21 5 122 123 :=
  rows_single (checked_row grid tA021W005 21 5 122 ⟨1310720000,⟨471660000,560460000⟩,⟨-1222940000,-1184800000⟩,⟨-6520500,13024800⟩,⟨55961300,79563600⟩,⟨-164303100,-134630500⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I122Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I123Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,6⟩,false,0⟩]⟩,
    ⟨6553600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,7⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,8⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I123 : Rows grid tA021W005 21 5 123 124 :=
  rows_single (checked_row grid tA021W005 21 5 123 ⟨1310720000,⟨380420000,471780000⟩,⟨-1254340000,-1222820000⟩,⟨1842300,21667500⟩,⟨52509000,75662100⟩,⟨-165866400,-136252000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I123Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I124Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I124 : Rows grid tA021W005 21 5 124 125 :=
  rows_single (checked_row grid tA021W005 21 5 124 ⟨1310720000,⟨287120000,380540000⟩,⟨-1278920000,-1254220000⟩,⟨9234500,30258900⟩,⟨49026800,71712000⟩,⟨-167329800,-137793000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I124Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I125Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,4⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I125 : Rows grid tA021W005 21 5 125 126 :=
  rows_single (checked_row grid tA021W005 21 5 125 ⟨1310720000,⟨192260000,287240000⟩,⟨-1296580000,-1278800000⟩,⟨16606000,38777400⟩,⟨45514700,67721400⟩,⟨-168690600,-139251200⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I125Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I126Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,1⟩,true,0⟩,⟨⟨1,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I126 : Rows grid tA021W005 21 5 126 127 :=
  rows_single (checked_row grid tA021W005 21 5 126 ⟨1310720000,⟨96360000,192380000⟩,⟨-1307220000,-1296460000⟩,⟨23936100,47201400⟩,⟨41975000,63690300⟩,⟨-169951500,-140624300⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I126Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I127Parts : Array SexticBands.Piece := #[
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
private theorem rA021W005I127 : Rows grid tA021W005 21 5 127 128 :=
  rows_single (checked_row grid tA021W005 21 5 127 ⟨1310720000,⟨-60000,96480000⟩,⟨-1310720000,-1307100000⟩,⟨31211000,55512000⟩,⟨38407700,59618700⟩,⟨-171109800,-141914600⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I127Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B112T114 : Rows grid tA021W005 21 5 112 114 :=
  rows_join (l:=112) (m:=113) (u:=114) rA021W005I112 rA021W005I113
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B114T116 : Rows grid tA021W005 21 5 114 116 :=
  rows_join (l:=114) (m:=115) (u:=116) rA021W005I114 rA021W005I115
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B116T118 : Rows grid tA021W005 21 5 116 118 :=
  rows_join (l:=116) (m:=117) (u:=118) rA021W005I116 rA021W005I117
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B118T120 : Rows grid tA021W005 21 5 118 120 :=
  rows_join (l:=118) (m:=119) (u:=120) rA021W005I118 rA021W005I119
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B120T122 : Rows grid tA021W005 21 5 120 122 :=
  rows_join (l:=120) (m:=121) (u:=122) rA021W005I120 rA021W005I121
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B122T124 : Rows grid tA021W005 21 5 122 124 :=
  rows_join (l:=122) (m:=123) (u:=124) rA021W005I122 rA021W005I123
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B124T126 : Rows grid tA021W005 21 5 124 126 :=
  rows_join (l:=124) (m:=125) (u:=126) rA021W005I124 rA021W005I125
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B126T128 : Rows grid tA021W005 21 5 126 128 :=
  rows_join (l:=126) (m:=127) (u:=128) rA021W005I126 rA021W005I127
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B112T116 : Rows grid tA021W005 21 5 112 116 :=
  rows_join (l:=112) (m:=114) (u:=116) blockA021W005I112B112T114 blockA021W005I112B114T116
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B116T120 : Rows grid tA021W005 21 5 116 120 :=
  rows_join (l:=116) (m:=118) (u:=120) blockA021W005I112B116T118 blockA021W005I112B118T120
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B120T124 : Rows grid tA021W005 21 5 120 124 :=
  rows_join (l:=120) (m:=122) (u:=124) blockA021W005I112B120T122 blockA021W005I112B122T124
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B124T128 : Rows grid tA021W005 21 5 124 128 :=
  rows_join (l:=124) (m:=126) (u:=128) blockA021W005I112B124T126 blockA021W005I112B126T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B112T120 : Rows grid tA021W005 21 5 112 120 :=
  rows_join (l:=112) (m:=116) (u:=120) blockA021W005I112B112T116 blockA021W005I112B116T120
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I112B120T128 : Rows grid tA021W005 21 5 120 128 :=
  rows_join (l:=120) (m:=124) (u:=128) blockA021W005I112B120T124 blockA021W005I112B124T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA021W005I112 : Rows grid tA021W005 21 5 112 128 :=
  rows_join (l:=112) (m:=120) (u:=128) blockA021W005I112B112T120 blockA021W005I112B120T128
end EHP.Certificates.SexticProjectedPhase.F575_675
end
section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I144Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[⟨⟨0,5⟩,false,26214400⟩],[⟨⟨0,7⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,false,32768000⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,36044800⟩],[⟨⟨0,14⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I144 : Rows grid tA021W005 21 5 144 145 :=
  rows_single (checked_row grid tA021W005 21 5 144 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨-501640000,-411080000⟩,⟨130221400,161773200⟩,⟨-28115100,-11081400⟩,⟨-176474700,-148810000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I144Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I145Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[⟨⟨0,5⟩,false,26214400⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,false,29491200⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,false,36044800⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I145 : Rows grid tA021W005 21 5 145 146 :=
  rows_single (checked_row grid tA021W005 21 5 145 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨-411200000,-318400000⟩,⟨133788700,165096900⟩,⟨-32394600,-14766000⟩,⟨-176102100,-148177500⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I145Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I146Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,false,29491200⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I146 : Rows grid tA021W005 21 5 146 147 :=
  rows_single (checked_row grid tA021W005 21 5 146 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨-318520000,-224020000⟩,⟨137034000,168023700⟩,⟨-36655200,-18443700⟩,⟨-175624200,-147457600⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I146Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I147Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[⟨⟨0,4⟩,false,26214400⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,false,32768000⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I147 : Rows grid tA021W005 21 5 147 148 :=
  rows_single (checked_row grid tA021W005 21 5 147 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨-224140000,-128400000⟩,⟨139948100,170545500⟩,⟨-40891500,-22109900⟩,⟨-175038300,-146645700⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I147Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I148Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I148 : Rows grid tA021W005 21 5 148 149 :=
  rows_single (checked_row grid tA021W005 21 5 148 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨-128520000,-32100000⟩,⟨142526400,172654200⟩,⟨-45103500,-25762300⟩,⟨-174349800,-145746400⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I148Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I149Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I149 : Rows grid tA021W005 21 5 149 150 :=
  rows_single (checked_row grid tA021W005 21 5 149 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-32220000,64360000⟩,⟨144759700,174349800⟩,⟨-49291200,-29398600⟩,⟨-173553300,-144759700⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I149Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I150Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,false,29491200⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I150 : Rows grid tA021W005 21 5 150 151 :=
  rows_single (checked_row grid tA021W005 21 5 150 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨64240000,160500000⟩,⟨146645700,175624200⟩,⟨-53446500,-33018800⟩,⟨-172654200,-143685600⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I150Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I151Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,false,32768000⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I151 : Rows grid tA021W005 21 5 151 152 :=
  rows_single (checked_row grid tA021W005 21 5 151 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨160380000,255760000⟩,⟨148177500,176474700⟩,⟨-57569400,-36616000⟩,⟨-171649800,-142526400⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I151Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I152Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I152 : Rows grid tA021W005 21 5 152 153 :=
  rows_single (checked_row grid tA021W005 21 5 152 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨255640000,349640000⟩,⟨149352800,176901300⟩,⟨-61657200,-40194800⟩,⟨-170545500,-141279800⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I152Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I153Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,false,29491200⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I153 : Rows grid tA021W005 21 5 153 154 :=
  rows_single (checked_row grid tA021W005 21 5 153 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨349520000,441620000⟩,⟨150169300,176947200⟩,⟨-65709900,-43748300⟩,⟨-169335900,-139948100⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I153Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I154Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,false,32768000⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,false,36044800⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I154 : Rows grid tA021W005 21 5 154 155 :=
  rows_single (checked_row grid tA021W005 21 5 154 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨441500000,531200000⟩,⟨150316500,176947200⟩,⟨-69722100,-47274200⟩,⟨-168023700,-138533600⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I154Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I155Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,false,32768000⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,false,36044800⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I155 : Rows grid tA021W005 21 5 155 156 :=
  rows_single (checked_row grid tA021W005 21 5 155 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨531080000,617920000⟩,⟨149592000,176941800⟩,⟨-73693800,-50772500⟩,⟨-166611600,-137034000⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I155Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I156Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,false,36044800⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,16⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I156 : Rows grid tA021W005 21 5 156 157 :=
  rows_single (checked_row grid tA021W005 21 5 156 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨617800000,701280000⟩,⟨148506400,176620500⟩,⟨-77619600,-54240900⟩,⟨-165096900,-135451600⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I156Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I157Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I157 : Rows grid tA021W005 21 5 157 158 :=
  rows_single (checked_row grid tA021W005 21 5 157 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨701160000,780840000⟩,⟨147062000,175875300⟩,⟨-81496800,-57674800⟩,⟨-163485000,-133788700⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I157Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I158Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I158 : Rows grid tA021W005 21 5 158 159 :=
  rows_single (checked_row grid tA021W005 21 5 158 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨780720000,856180000⟩,⟨145265700,174706200⟩,⟨-85328100,-61074200⟩,⟨-161773200,-132045300⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I158Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA021W005I159Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,false,36044800⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA021W005I159 : Rows grid tA021W005 21 5 159 160 :=
  rows_single (checked_row grid tA021W005 21 5 159 ⟨1310720000,⟨-992540000,-926740000⟩,⟨856060000,926860000⟩,⟨143117500,173118600⟩,⟨-89105400,-64439100⟩,⟨-159964200,-130221400⟩,⟨0,0⟩⟩
    (by rfl) rA021W005I159Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B144T146 : Rows grid tA021W005 21 5 144 146 :=
  rows_join (l:=144) (m:=145) (u:=146) rA021W005I144 rA021W005I145
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B146T148 : Rows grid tA021W005 21 5 146 148 :=
  rows_join (l:=146) (m:=147) (u:=148) rA021W005I146 rA021W005I147
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B148T150 : Rows grid tA021W005 21 5 148 150 :=
  rows_join (l:=148) (m:=149) (u:=150) rA021W005I148 rA021W005I149
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B150T152 : Rows grid tA021W005 21 5 150 152 :=
  rows_join (l:=150) (m:=151) (u:=152) rA021W005I150 rA021W005I151
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B152T154 : Rows grid tA021W005 21 5 152 154 :=
  rows_join (l:=152) (m:=153) (u:=154) rA021W005I152 rA021W005I153
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B154T156 : Rows grid tA021W005 21 5 154 156 :=
  rows_join (l:=154) (m:=155) (u:=156) rA021W005I154 rA021W005I155
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B156T158 : Rows grid tA021W005 21 5 156 158 :=
  rows_join (l:=156) (m:=157) (u:=158) rA021W005I156 rA021W005I157
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B158T160 : Rows grid tA021W005 21 5 158 160 :=
  rows_join (l:=158) (m:=159) (u:=160) rA021W005I158 rA021W005I159
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B144T148 : Rows grid tA021W005 21 5 144 148 :=
  rows_join (l:=144) (m:=146) (u:=148) blockA021W005I144B144T146 blockA021W005I144B146T148
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B148T152 : Rows grid tA021W005 21 5 148 152 :=
  rows_join (l:=148) (m:=150) (u:=152) blockA021W005I144B148T150 blockA021W005I144B150T152
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B152T156 : Rows grid tA021W005 21 5 152 156 :=
  rows_join (l:=152) (m:=154) (u:=156) blockA021W005I144B152T154 blockA021W005I144B154T156
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B156T160 : Rows grid tA021W005 21 5 156 160 :=
  rows_join (l:=156) (m:=158) (u:=160) blockA021W005I144B156T158 blockA021W005I144B158T160
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B144T152 : Rows grid tA021W005 21 5 144 152 :=
  rows_join (l:=144) (m:=148) (u:=152) blockA021W005I144B144T148 blockA021W005I144B148T152
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA021W005I144B152T160 : Rows grid tA021W005 21 5 152 160 :=
  rows_join (l:=152) (m:=156) (u:=160) blockA021W005I144B152T156 blockA021W005I144B156T160
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA021W005I144 : Rows grid tA021W005 21 5 144 160 :=
  rows_join (l:=144) (m:=152) (u:=160) blockA021W005I144B144T152 blockA021W005I144B152T160
end EHP.Certificates.SexticProjectedPhase.F575_675
end
