import Conjectures.Erdos.P114.M3463
section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I080Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I080 : Rows grid tA000W021 0 21 80 81 :=
  rows_single (checked_row grid tA000W021 0 21 80 ⟨1310720000,⟨-501640000,-411080000⟩,⟨1210880000,1244620000⟩,⟨-81445000,-37069600⟩,⟨47928000,90918800⟩,⟨-37184000,-7052800⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I080Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I081Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I081 : Rows grid tA000W021 0 21 81 82 :=
  rows_single (checked_row grid tA000W021 0 21 81 ⟨1310720000,⟨-411200000,-318400000⟩,⟨1244500000,1271480000⟩,⟨-83420400,-38844000⟩,⟨47392000,90588400⟩,⟨-39232200,-8325600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I081Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I082Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I082 : Rows grid tA000W021 0 21 82 83 :=
  rows_single (checked_row grid tA000W021 0 21 82 ⟨1310720000,⟨-318520000,-224020000⟩,⟨1271360000,1291480000⟩,⟨-85194200,-40525600⟩,⟨46828000,90203400⟩,⟨-41255200,-9593600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I082Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I083Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I083 : Rows grid tA000W021 0 21 83 84 :=
  rows_single (checked_row grid tA000W021 0 21 83 ⟨1310720000,⟨-224140000,-128400000⟩,⟨1291360000,1304460000⟩,⟨-86763600,-42108800⟩,⟨46235200,89765200⟩,⟨-43254400,-10856000⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I083Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I084Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I084 : Rows grid tA000W021 0 21 84 85 :=
  rows_single (checked_row grid tA000W021 0 21 84 ⟨1310720000,⟨-128520000,-32100000⟩,⟨1304340000,1310380000⟩,⟨-88123000,-43590400⟩,⟨45615200,89271000⟩,⟨-45227000,-12111200⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I084Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I085Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I085 : Rows grid tA000W021 0 21 85 86 :=
  rows_single (checked_row grid tA000W021 0 21 85 ⟨1310720000,⟨-32220000,64360000⟩,⟨1309080000,1310720000⟩,⟨-89271000,-44967200⟩,⟨44967200,88723600⟩,⟨-47173000,-13359200⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I085Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I086Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I086 : Rows grid tA000W021 0 21 86 87 :=
  rows_single (checked_row grid tA000W021 0 21 86 ⟨1310720000,⟨64240000,160500000⟩,⟨1300800000,1309200000⟩,⟨-90203400,-46235200⟩,⟨44292000,88123000⟩,⟨-49089600,-14600000⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I086Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I087Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I087 : Rows grid tA000W021 0 21 87 88 :=
  rows_single (checked_row grid tA000W021 0 21 87 ⟨1310720000,⟨160380000,255760000⟩,⟨1285460000,1300920000⟩,⟨-90918800,-47392000⟩,⟨43590400,87469200⟩,⟨-50976800,-15831200⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I087Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I088Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I088 : Rows grid tA000W021 0 21 88 89 :=
  rows_single (checked_row grid tA000W021 0 21 88 ⟨1310720000,⟨255640000,349640000⟩,⟨1263180000,1285580000⟩,⟨-91415800,-48435200⟩,⟨42862400,86763600⟩,⟨-52834600,-17052800⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I088Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I089Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,false,29491200⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I089 : Rows grid tA000W021 0 21 89 90 :=
  rows_single (checked_row grid tA000W021 0 21 89 ⟨1310720000,⟨349520000,441620000⟩,⟨1234040000,1263300000⟩,⟨-91691600,-49361600⟩,⟨42108800,86004800⟩,⟨-54658800,-18264000⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I089Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I090Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,false,26214400⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,false,29491200⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I090 : Rows grid tA000W021 0 21 90 91 :=
  rows_single (checked_row grid tA000W021 0 21 90 ⟨1310720000,⟨441500000,531200000⟩,⟨1198200000,1234160000⟩,⟨-91750400,-50168800⟩,⟨41329600,85194200⟩,⟨-56450800,-19464800⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I090Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I091Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I091 : Rows grid tA000W021 0 21 91 92 :=
  rows_single (checked_row grid tA000W021 0 21 91 ⟨1310720000,⟨531080000,617920000⟩,⟨1155880000,1198320000⟩,⟨-91750400,-50854400⟩,⟨40525600,84333200⟩,⟨-58209200,-20653600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I091Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I092Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,false,19660800⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I092 : Rows grid tA000W021 0 21 92 93 :=
  rows_single (checked_row grid tA000W021 0 21 92 ⟨1310720000,⟨617800000,701280000⟩,⟨1107300000,1156000000⟩,⟨-91750400,-51418400⟩,⟨39696800,83420400⟩,⟨-59932600,-21830400⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I092Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I093Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,false,19660800⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I093 : Rows grid tA000W021 0 21 93 94 :=
  rows_single (checked_row grid tA000W021 0 21 93 ⟨1310720000,⟨701160000,780840000⟩,⟨1052720000,1107420000⟩,⟨-91750400,-51760000⟩,⟨38844000,82457200⟩,⟨-61619600,-22993600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I093Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I094Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,false,16384000⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,false,19660800⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I094 : Rows grid tA000W021 0 21 94 95 :=
  rows_single (checked_row grid tA000W021 0 21 94 ⟨1310720000,⟨780720000,856180000⟩,⟨992420000,1052840000⟩,⟨-91750400,-51289600⟩,⟨37968800,81445000⟩,⟨-63268800,-24142400⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I094Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I095Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,false,16384000⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I095 : Rows grid tA000W021 0 21 95 96 :=
  rows_single (checked_row grid tA000W021 0 21 95 ⟨1310720000,⟨856060000,926860000⟩,⟨926740000,992540000⟩,⟨-91750400,-50694400⟩,⟨37069600,80383800⟩,⟨-64880200,-25277600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I095Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B080T082 : Rows grid tA000W021 0 21 80 82 :=
  rows_join (l:=80) (m:=81) (u:=82) rA000W021I080 rA000W021I081
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B082T084 : Rows grid tA000W021 0 21 82 84 :=
  rows_join (l:=82) (m:=83) (u:=84) rA000W021I082 rA000W021I083
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B084T086 : Rows grid tA000W021 0 21 84 86 :=
  rows_join (l:=84) (m:=85) (u:=86) rA000W021I084 rA000W021I085
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B086T088 : Rows grid tA000W021 0 21 86 88 :=
  rows_join (l:=86) (m:=87) (u:=88) rA000W021I086 rA000W021I087
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B088T090 : Rows grid tA000W021 0 21 88 90 :=
  rows_join (l:=88) (m:=89) (u:=90) rA000W021I088 rA000W021I089
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B090T092 : Rows grid tA000W021 0 21 90 92 :=
  rows_join (l:=90) (m:=91) (u:=92) rA000W021I090 rA000W021I091
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B092T094 : Rows grid tA000W021 0 21 92 94 :=
  rows_join (l:=92) (m:=93) (u:=94) rA000W021I092 rA000W021I093
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B094T096 : Rows grid tA000W021 0 21 94 96 :=
  rows_join (l:=94) (m:=95) (u:=96) rA000W021I094 rA000W021I095
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B080T084 : Rows grid tA000W021 0 21 80 84 :=
  rows_join (l:=80) (m:=82) (u:=84) blockA000W021I080B080T082 blockA000W021I080B082T084
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B084T088 : Rows grid tA000W021 0 21 84 88 :=
  rows_join (l:=84) (m:=86) (u:=88) blockA000W021I080B084T086 blockA000W021I080B086T088
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B088T092 : Rows grid tA000W021 0 21 88 92 :=
  rows_join (l:=88) (m:=90) (u:=92) blockA000W021I080B088T090 blockA000W021I080B090T092
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B092T096 : Rows grid tA000W021 0 21 92 96 :=
  rows_join (l:=92) (m:=94) (u:=96) blockA000W021I080B092T094 blockA000W021I080B094T096
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B080T088 : Rows grid tA000W021 0 21 80 88 :=
  rows_join (l:=80) (m:=84) (u:=88) blockA000W021I080B080T084 blockA000W021I080B084T088
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I080B088T096 : Rows grid tA000W021 0 21 88 96 :=
  rows_join (l:=88) (m:=92) (u:=96) blockA000W021I080B088T092 blockA000W021I080B092T096
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA000W021I080 : Rows grid tA000W021 0 21 80 96 :=
  rows_join (l:=80) (m:=88) (u:=96) blockA000W021I080B080T088 blockA000W021I080B088T096
end EHP.Certificates.SexticProjectedPhase.F200_350
end
section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I112Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,1⟩,false,6553600⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,5⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,10⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I112 : Rows grid tA000W021 0 21 112 113 :=
  rows_single (checked_row grid tA000W021 0 21 112 ⟨1310720000,⟨1170700000,1211000000⟩,⟨-589360000,-501520000⟩,⟨-64880200,-24142400⟩,⟨18866400,55559000⟩,⟨-85605800,-41721600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I112Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I113Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,6⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,false,29491200⟩],[⟨⟨0,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,false,32768000⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I113 : Rows grid tA000W021 0 21 113 114 :=
  rows_single (checked_row grid tA000W021 0 21 113 ⟨1310720000,⟨1124180000,1170820000⟩,⟨-673900000,-589240000⟩,⟨-61619600,-21830400⟩,⟨17660000,53750200⟩,⟨-86391200,-42488800⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I113Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I114Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,6⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,false,26214400⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,true,0⟩],[⟨⟨0,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I114 : Rows grid tA000W021 0 21 114 115 :=
  rows_single (checked_row grid tA000W021 0 21 114 ⟨1310720000,⟨1071560000,1124300000⟩,⟨-754780000,-673780000⟩,⟨-58209200,-19464800⟩,⟨16443200,51909200⟩,⟨-87123400,-43229600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I114Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I115Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,2⟩,false,6553600⟩],[⟨⟨0,6⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,false,26214400⟩],[⟨⟨0,19⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,false,29491200⟩],[⟨⟨0,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,19⟩,false,32768000⟩],[⟨⟨0,21⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,19⟩,false,36044800⟩],[⟨⟨0,22⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I115 : Rows grid tA000W021 0 21 115 116 :=
  rows_single (checked_row grid tA000W021 0 21 115 ⟨1310720000,⟨1013140000,1071680000⟩,⟨-831560000,-754660000⟩,⟨-54658800,-17052800⟩,⟨15216800,50037400⟩,⟨-87803800,-43944000⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I115Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I116Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,false,19660800⟩],[⟨⟨0,16⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,false,22937600⟩],[⟨⟨0,17⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,16⟩,false,26214400⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,17⟩,false,29491200⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,18⟩,false,32768000⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I116 : Rows grid tA000W021 0 21 116 117 :=
  rows_single (checked_row grid tA000W021 0 21 116 ⟨1310720000,⟨949220000,1013260000⟩,⟨-903840000,-831440000⟩,⟨-50976800,-14600000⟩,⟨13980800,48134800⟩,⟨-88431000,-44632800⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I116Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I117Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,false,22937600⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,29491200⟩],[⟨⟨0,19⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,17⟩,false,32768000⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I117 : Rows grid tA000W021 0 21 117 118 :=
  rows_single (checked_row grid tA000W021 0 21 117 ⟨1310720000,⟨880160000,949340000⟩,⟨-971220000,-903720000⟩,⟨-47173000,-12111200⟩,⟨12736000,46202800⟩,⟨-89003600,-45294400⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I117Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I118Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,false,19660800⟩],[⟨⟨0,15⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,false,26214400⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,29491200⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,32768000⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I118 : Rows grid tA000W021 0 21 118 119 :=
  rows_single (checked_row grid tA000W021 0 21 118 ⟨1310720000,⟨806320000,880280000⟩,⟨-1033360000,-971100000⟩,⟨-43254400,-9593600⟩,⟨11484800,44244200⟩,⟨-89524400,-45928800⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I118Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I119Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩,⟨⟨1,2⟩,true,0⟩,⟨⟨2,3⟩,false,6553600⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,false,16384000⟩],[⟨⟨0,13⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,false,19660800⟩],[⟨⟨0,14⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,13⟩,false,22937600⟩],[⟨⟨0,15⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,32768000⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I119 : Rows grid tA000W021 0 21 119 120 :=
  rows_single (checked_row grid tA000W021 0 21 119 ⟨1310720000,⟨728120000,806440000⟩,⟨-1089880000,-1033240000⟩,⟨-39232200,-7052800⟩,⟨10225600,42257600⟩,⟨-89990600,-46535200⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I119Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I120Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩,⟨⟨1,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,false,16384000⟩],[⟨⟨0,12⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,19660800⟩],[⟨⟨0,13⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,false,22937600⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,false,29491200⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,false,36044800⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I120 : Rows grid tA000W021 0 21 120 121 :=
  rows_single (checked_row grid tA000W021 0 21 120 ⟨1310720000,⟨645980000,728240000⟩,⟨-1140500000,-1089760000⟩,⟨-35114800,-4495200⟩,⟨8960800,40247200⟩,⟨-90403600,-47113600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I120Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I121Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,false,16384000⟩],[⟨⟨0,11⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,false,19660800⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,22937600⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,false,29491200⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,false,36044800⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I121 : Rows grid tA000W021 0 21 121 122 :=
  rows_single (checked_row grid tA000W021 0 21 121 ⟨1310720000,⟨560340000,646100000⟩,⟨-1184920000,-1140380000⟩,⟨-30913400,-1927200⟩,⟨7690400,38211600⟩,⟨-90760600,-47664000⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I121Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I122Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨0,2⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,6⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,8⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,false,16384000⟩],[⟨⟨0,10⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,9⟩,false,19660800⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,10⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,false,32768000⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I122 : Rows grid tA000W021 0 21 122 123 :=
  rows_single (checked_row grid tA000W021 0 21 122 ⟨1310720000,⟨471660000,560460000⟩,⟨-1222940000,-1184800000⟩,⟨-26637800,1129800⟩,⟨6415200,36152200⟩,⟨-91064400,-48185600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I122Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I123Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨0,2⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,false,16384000⟩],[⟨⟨0,9⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,false,19660800⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,9⟩,false,26214400⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,false,36044800⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I123 : Rows grid tA000W021 0 21 123 124 :=
  rows_single (checked_row grid tA000W021 0 21 123 ⟨1310720000,⟨380420000,471780000⟩,⟨-1254340000,-1222820000⟩,⟨-22296400,5629400⟩,⟨5136000,34071800⟩,⟨-91312200,-48677600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I123Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I124Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨0,2⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,7⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,false,16384000⟩],[⟨⟨0,8⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,6⟩,false,19660800⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,false,22937600⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,false,32768000⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I124 : Rows grid tA000W021 0 21 124 125 :=
  rows_single (checked_row grid tA000W021 0 21 124 ⟨1310720000,⟨287120000,380540000⟩,⟨-1278920000,-1254220000⟩,⟨-17903200,10116400⟩,⟨3854400,31970400⟩,⟨-91505400,-49140800⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I124Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I125Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨0,2⟩,false,0⟩]⟩,
    ⟨9830400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,4⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,7⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,false,19660800⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,5⟩,false,22937600⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,6⟩,false,29491200⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,6⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I125 : Rows grid tA000W021 0 21 125 126 :=
  rows_single (checked_row grid tA000W021 0 21 125 ⟨1310720000,⟨192260000,287240000⟩,⟨-1296580000,-1278800000⟩,⟨-13466600,14578200⟩,⟨2569600,29850800⟩,⟨-91644000,-49574400⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I125Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I126Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨0,2⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,3⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,4⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,true,0⟩,⟨⟨1,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,false,36044800⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I126 : Rows grid tA000W021 0 21 126 127 :=
  rows_single (checked_row grid tA000W021 0 21 126 ⟨1310720000,⟨96360000,192380000⟩,⟨-1307220000,-1296460000⟩,⟨-8996400,19006400⟩,⟨1284000,27713000⟩,⟨-91726600,-49977600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I126Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I127Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I127 : Rows grid tA000W021 0 21 127 128 :=
  rows_single (checked_row grid tA000W021 0 21 127 ⟨1310720000,⟨-60000,96480000⟩,⟨-1310720000,-1307100000⟩,⟨-4505200,23387000⟩,⟨-4200,25558400⟩,⟨-91750400,-50351200⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I127Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B112T114 : Rows grid tA000W021 0 21 112 114 :=
  rows_join (l:=112) (m:=113) (u:=114) rA000W021I112 rA000W021I113
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B114T116 : Rows grid tA000W021 0 21 114 116 :=
  rows_join (l:=114) (m:=115) (u:=116) rA000W021I114 rA000W021I115
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B116T118 : Rows grid tA000W021 0 21 116 118 :=
  rows_join (l:=116) (m:=117) (u:=118) rA000W021I116 rA000W021I117
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B118T120 : Rows grid tA000W021 0 21 118 120 :=
  rows_join (l:=118) (m:=119) (u:=120) rA000W021I118 rA000W021I119
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B120T122 : Rows grid tA000W021 0 21 120 122 :=
  rows_join (l:=120) (m:=121) (u:=122) rA000W021I120 rA000W021I121
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B122T124 : Rows grid tA000W021 0 21 122 124 :=
  rows_join (l:=122) (m:=123) (u:=124) rA000W021I122 rA000W021I123
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B124T126 : Rows grid tA000W021 0 21 124 126 :=
  rows_join (l:=124) (m:=125) (u:=126) rA000W021I124 rA000W021I125
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B126T128 : Rows grid tA000W021 0 21 126 128 :=
  rows_join (l:=126) (m:=127) (u:=128) rA000W021I126 rA000W021I127
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B112T116 : Rows grid tA000W021 0 21 112 116 :=
  rows_join (l:=112) (m:=114) (u:=116) blockA000W021I112B112T114 blockA000W021I112B114T116
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B116T120 : Rows grid tA000W021 0 21 116 120 :=
  rows_join (l:=116) (m:=118) (u:=120) blockA000W021I112B116T118 blockA000W021I112B118T120
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B120T124 : Rows grid tA000W021 0 21 120 124 :=
  rows_join (l:=120) (m:=122) (u:=124) blockA000W021I112B120T122 blockA000W021I112B122T124
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B124T128 : Rows grid tA000W021 0 21 124 128 :=
  rows_join (l:=124) (m:=126) (u:=128) blockA000W021I112B124T126 blockA000W021I112B126T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B112T120 : Rows grid tA000W021 0 21 112 120 :=
  rows_join (l:=112) (m:=116) (u:=120) blockA000W021I112B112T116 blockA000W021I112B116T120
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I112B120T128 : Rows grid tA000W021 0 21 120 128 :=
  rows_join (l:=120) (m:=124) (u:=128) blockA000W021I112B120T124 blockA000W021I112B124T128
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA000W021I112 : Rows grid tA000W021 0 21 112 128 :=
  rows_join (l:=112) (m:=120) (u:=128) blockA000W021I112B112T120 blockA000W021I112B120T128
end EHP.Certificates.SexticProjectedPhase.F200_350
end
section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I144Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,6⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,15⟩,false,22937600⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,false,26214400⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,false,29491200⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,32768000⟩],[⟨⟨0,22⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,false,36044800⟩],[⟨⟨0,23⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I144 : Rows grid tA000W021 0 21 144 145 :=
  rows_single (checked_row grid tA000W021 0 21 144 ⟨1310720000,⟨-1244620000,-1210880000⟩,⟨-501640000,-411080000⟩,⟨37069600,81445000⟩,⟨-37184000,-7052800⟩,⟨-90918800,-47928000⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I144Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I145Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[⟨⟨0,3⟩,false,9830400⟩],[⟨⟨0,6⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩,⟨⟨9,18⟩,true,0⟩],[⟨⟨0,20⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I145 : Rows grid tA000W021 0 21 145 146 :=
  rows_single (checked_row grid tA000W021 0 21 145 ⟨1310720000,⟨-1271480000,-1244500000⟩,⟨-411200000,-318400000⟩,⟨38844000,83420400⟩,⟨-39232200,-8325600⟩,⟨-90588400,-47392000⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I145Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I146Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,6⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I146 : Rows grid tA000W021 0 21 146 147 :=
  rows_single (checked_row grid tA000W021 0 21 146 ⟨1310720000,⟨-1291480000,-1271360000⟩,⟨-318520000,-224020000⟩,⟨40525600,85194200⟩,⟨-41255200,-9593600⟩,⟨-90203400,-46828000⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I146Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I147Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,6⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,19⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,true,0⟩],[⟨⟨0,23⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I147 : Rows grid tA000W021 0 21 147 148 :=
  rows_single (checked_row grid tA000W021 0 21 147 ⟨1310720000,⟨-1304460000,-1291360000⟩,⟨-224140000,-128400000⟩,⟨42108800,86763600⟩,⟨-43254400,-10856000⟩,⟨-89765200,-46235200⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I147Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I148Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,6⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,21⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,22⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,24⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I148 : Rows grid tA000W021 0 21 148 149 :=
  rows_single (checked_row grid tA000W021 0 21 148 ⟨1310720000,⟨-1310380000,-1304340000⟩,⟨-128520000,-32100000⟩,⟨43590400,88123000⟩,⟨-45227000,-12111200⟩,⟨-89271000,-45615200⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I148Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I149Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,18⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,20⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,20⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I149 : Rows grid tA000W021 0 21 149 150 :=
  rows_single (checked_row grid tA000W021 0 21 149 ⟨1310720000,⟨-1310720000,-1309080000⟩,⟨-32220000,64360000⟩,⟨44967200,89271000⟩,⟨-47173000,-13359200⟩,⟨-88723600,-44967200⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I149Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I150Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,20⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,23⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,24⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I150 : Rows grid tA000W021 0 21 150 151 :=
  rows_single (checked_row grid tA000W021 0 21 150 ⟨1310720000,⟨-1309200000,-1300800000⟩,⟨64240000,160500000⟩,⟨46235200,90203400⟩,⟨-49089600,-14600000⟩,⟨-88123000,-44292000⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I150Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I151Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[⟨⟨0,1⟩,false,9830400⟩],[⟨⟨0,2⟩,true,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,11⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,19⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I151 : Rows grid tA000W021 0 21 151 152 :=
  rows_single (checked_row grid tA000W021 0 21 151 ⟨1310720000,⟨-1300920000,-1285460000⟩,⟨160380000,255760000⟩,⟨47392000,90918800⟩,⟨-50976800,-15831200⟩,⟨-87469200,-43590400⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I151Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I152Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,4⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,22⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,18⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I152 : Rows grid tA000W021 0 21 152 153 :=
  rows_single (checked_row grid tA000W021 0 21 152 ⟨1310720000,⟨-1285580000,-1263180000⟩,⟨255640000,349640000⟩,⟨48435200,91415800⟩,⟨-52834600,-17052800⟩,⟨-86763600,-42862400⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I152Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I153Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,17⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I153 : Rows grid tA000W021 0 21 153 154 :=
  rows_single (checked_row grid tA000W021 0 21 153 ⟨1310720000,⟨-1263300000,-1234040000⟩,⟨349520000,441620000⟩,⟨49361600,91691600⟩,⟨-54658800,-18264000⟩,⟨-86004800,-42108800⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I153Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I154Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,25⟩,true,0⟩,⟨⟨25,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I154 : Rows grid tA000W021 0 21 154 155 :=
  rows_single (checked_row grid tA000W021 0 21 154 ⟨1310720000,⟨-1234160000,-1198200000⟩,⟨441500000,531200000⟩,⟨50168800,91750400⟩,⟨-56450800,-19464800⟩,⟨-85194200,-41329600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I154Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I155Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,16⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I155 : Rows grid tA000W021 0 21 155 156 :=
  rows_single (checked_row grid tA000W021 0 21 155 ⟨1310720000,⟨-1198320000,-1155880000⟩,⟨531080000,617920000⟩,⟨50854400,91750400⟩,⟨-58209200,-20653600⟩,⟨-84333200,-40525600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I155Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I156Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,true,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,15⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I156 : Rows grid tA000W021 0 21 156 157 :=
  rows_single (checked_row grid tA000W021 0 21 156 ⟨1310720000,⟨-1156000000,-1107300000⟩,⟨617800000,701280000⟩,⟨51418400,91750400⟩,⟨-59932600,-21830400⟩,⟨-83420400,-39696800⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I156Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I157Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I157 : Rows grid tA000W021 0 21 157 158 :=
  rows_single (checked_row grid tA000W021 0 21 157 ⟨1310720000,⟨-1107420000,-1052720000⟩,⟨701160000,780840000⟩,⟨51760000,91750400⟩,⟨-61619600,-22993600⟩,⟨-82457200,-38844000⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I157Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I158Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[⟨⟨0,2⟩,false,13107200⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I158 : Rows grid tA000W021 0 21 158 159 :=
  rows_single (checked_row grid tA000W021 0 21 158 ⟨1310720000,⟨-1052840000,-992420000⟩,⟨780720000,856180000⟩,⟨51289600,91750400⟩,⟨-63268800,-24142400⟩,⟨-81445000,-37968800⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I158Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA000W021I159Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[⟨⟨0,1⟩,false,13107200⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,false,16384000⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,false,19660800⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,12⟩,true,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩,⟨⟨9,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA000W021I159 : Rows grid tA000W021 0 21 159 160 :=
  rows_single (checked_row grid tA000W021 0 21 159 ⟨1310720000,⟨-992540000,-926740000⟩,⟨856060000,926860000⟩,⟨50694400,91750400⟩,⟨-64880200,-25277600⟩,⟨-80383800,-37069600⟩,⟨0,0⟩⟩
    (by rfl) rA000W021I159Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B144T146 : Rows grid tA000W021 0 21 144 146 :=
  rows_join (l:=144) (m:=145) (u:=146) rA000W021I144 rA000W021I145
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B146T148 : Rows grid tA000W021 0 21 146 148 :=
  rows_join (l:=146) (m:=147) (u:=148) rA000W021I146 rA000W021I147
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B148T150 : Rows grid tA000W021 0 21 148 150 :=
  rows_join (l:=148) (m:=149) (u:=150) rA000W021I148 rA000W021I149
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B150T152 : Rows grid tA000W021 0 21 150 152 :=
  rows_join (l:=150) (m:=151) (u:=152) rA000W021I150 rA000W021I151
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B152T154 : Rows grid tA000W021 0 21 152 154 :=
  rows_join (l:=152) (m:=153) (u:=154) rA000W021I152 rA000W021I153
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B154T156 : Rows grid tA000W021 0 21 154 156 :=
  rows_join (l:=154) (m:=155) (u:=156) rA000W021I154 rA000W021I155
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B156T158 : Rows grid tA000W021 0 21 156 158 :=
  rows_join (l:=156) (m:=157) (u:=158) rA000W021I156 rA000W021I157
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B158T160 : Rows grid tA000W021 0 21 158 160 :=
  rows_join (l:=158) (m:=159) (u:=160) rA000W021I158 rA000W021I159
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B144T148 : Rows grid tA000W021 0 21 144 148 :=
  rows_join (l:=144) (m:=146) (u:=148) blockA000W021I144B144T146 blockA000W021I144B146T148
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B148T152 : Rows grid tA000W021 0 21 148 152 :=
  rows_join (l:=148) (m:=150) (u:=152) blockA000W021I144B148T150 blockA000W021I144B150T152
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B152T156 : Rows grid tA000W021 0 21 152 156 :=
  rows_join (l:=152) (m:=154) (u:=156) blockA000W021I144B152T154 blockA000W021I144B154T156
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B156T160 : Rows grid tA000W021 0 21 156 160 :=
  rows_join (l:=156) (m:=158) (u:=160) blockA000W021I144B156T158 blockA000W021I144B158T160
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B144T152 : Rows grid tA000W021 0 21 144 152 :=
  rows_join (l:=144) (m:=148) (u:=152) blockA000W021I144B144T148 blockA000W021I144B148T152
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA000W021I144B152T160 : Rows grid tA000W021 0 21 152 160 :=
  rows_join (l:=152) (m:=156) (u:=160) blockA000W021I144B152T156 blockA000W021I144B156T160
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA000W021I144 : Rows grid tA000W021 0 21 144 160 :=
  rows_join (l:=144) (m:=152) (u:=160) blockA000W021I144B144T152 blockA000W021I144B152T160
end EHP.Certificates.SexticProjectedPhase.F200_350
end
