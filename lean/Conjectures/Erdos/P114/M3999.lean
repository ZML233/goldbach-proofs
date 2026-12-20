import Conjectures.Erdos.P114.M3694
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I096Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨5,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I096 : Rows grid tA032W005 32 5 96 97 :=
  rows_single (checked_row grid tA032W005 32 5 96 ⟨1310720000,⟨926740000,992540000⟩,⟨856060000,926860000⟩,⟨-181650000,-155009700⟩,⟨161757000,185922000⟩,⟨-79680000,-57553200⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I096Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I097Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨1,4⟩,false,0⟩,⟨⟨4,7⟩,true,0⟩,⟨⟨7,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I097 : Rows grid tA032W005 32 5 97 98 :=
  rows_single (checked_row grid tA032W005 32 5 97 ⟨1310720000,⟨992420000,1052840000⟩,⟨780720000,856180000⟩,⟨-177738000,-150635700⟩,⟨159948000,184296000⟩,⟨-84069000,-61641000⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I097Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I098Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨2,7⟩,false,0⟩,⟨⟨7,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I098 : Rows grid tA032W005 32 5 98 99 :=
  rows_single (checked_row grid tA032W005 32 5 98 ⟨1310720000,⟨1052720000,1107420000⟩,⟨701160000,780840000⟩,⟨-173400000,-145899900⟩,⟨158044500,182559000⟩,⟨-88404000,-65693700⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I098Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I099Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I099 : Rows grid tA032W005 32 5 99 100 :=
  rows_single (checked_row grid tA032W005 32 5 99 ⟨1310720000,⟨1107300000,1156000000⟩,⟨617800000,701280000⟩,⟨-168645000,-140810400⟩,⟨156043800,180714000⟩,⟨-92688000,-69705900⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I099Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I100Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨5,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,6⟩,false,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I100 : Rows grid tA032W005 32 5 100 101 :=
  rows_single (checked_row grid tA032W005 32 5 100 ⟨1310720000,⟨1155880000,1198320000⟩,⟨531080000,617920000⟩,⟨-163482000,-135386100⟩,⟨153951300,178758000⟩,⟨-96915000,-73677600⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I100Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I101Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,12⟩,false,0⟩,⟨⟨12,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,false,26214400⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,13⟩,true,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I101 : Rows grid tA032W005 32 5 101 102 :=
  rows_single (checked_row grid tA032W005 32 5 101 ⟨1310720000,⟨1198200000,1234160000⟩,⟨441500000,531200000⟩,⟨-157926000,-129632400⟩,⟨151764300,176694000⟩,⟨-101085000,-77603400⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I101Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I102Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,true,0⟩,⟨⟨3,6⟩,true,0⟩,⟨⟨6,11⟩,false,0⟩,⟨⟨11,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,12⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I102 : Rows grid tA032W005 32 5 102 103 :=
  rows_single (checked_row grid tA032W005 32 5 102 ⟨1310720000,⟨1234040000,1263300000⟩,⟨349520000,441620000⟩,⟨-151989000,-123565500⟩,⟨149485500,174525000⟩,⟨-105192000,-81480600⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I102Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I103Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,11⟩,false,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I103 : Rows grid tA032W005 32 5 103 104 :=
  rows_single (checked_row grid tA032W005 32 5 103 ⟨1310720000,⟨1263180000,1285580000⟩,⟨255640000,349640000⟩,⟨-145683000,-117204300⟩,⟨147117600,172251000⟩,⟨-109236000,-85311900⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I103Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I104Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨6,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨2,6⟩,false,0⟩,⟨⟨6,11⟩,false,0⟩,⟨⟨11,16⟩,false,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I104 : Rows grid tA032W005 32 5 104 105 :=
  rows_single (checked_row grid tA032W005 32 5 104 ⟨1310720000,⟨1285460000,1300920000⟩,⟨160380000,255760000⟩,⟨-139029000,-110556900⟩,⟨144660600,169872000⟩,⟨-113217000,-89089200⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I104Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I105Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,5⟩,true,0⟩,⟨⟨5,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,18⟩,true,0⟩,⟨⟨18,21⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I105 : Rows grid tA032W005 32 5 105 106 :=
  rows_single (checked_row grid tA032W005 32 5 105 ⟨1310720000,⟨1300800000,1309200000⟩,⟨64240000,160500000⟩,⟨-132042000,-103644900⟩,⟨142117200,167391000⟩,⟨-117126000,-92815200⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I105Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I106Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨7,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨2,6⟩,false,0⟩,⟨⟨6,10⟩,true,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,19⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I106 : Rows grid tA032W005 32 5 106 107 :=
  rows_single (checked_row grid tA032W005 32 5 106 ⟨1310720000,⟨1309080000,1310720000⟩,⟨-32220000,64360000⟩,⟨-124734000,-96484500⟩,⟨139487400,164808000⟩,⟨-120966000,-96484500⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I106Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I107Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨5,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,15⟩,true,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨1,5⟩,false,0⟩,⟨⟨5,10⟩,true,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,true,0⟩,⟨⟨29,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I107 : Rows grid tA032W005 32 5 107 108 :=
  rows_single (checked_row grid tA032W005 32 5 107 ⟨1310720000,⟨1304340000,1310380000⟩,⟨-128520000,-32100000⟩,⟨-117126000,-89089200⟩,⟨136773900,162129000⟩,⟨-124734000,-100094400⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I107Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I108Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨3,6⟩,false,0⟩,⟨⟨6,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,17⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I108 : Rows grid tA032W005 32 5 108 109 :=
  rows_single (checked_row grid tA032W005 32 5 108 ⟨1310720000,⟨1291360000,1304460000⟩,⟨-224140000,-128400000⟩,⟨-109236000,-81480600⟩,⟨133976700,159351000⟩,⟨-128427000,-103644900⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I108Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I109Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨6,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨2,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,18⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I109 : Rows grid tA032W005 32 5 109 110 :=
  rows_single (checked_row grid tA032W005 32 5 109 ⟨1310720000,⟨1271360000,1291480000⟩,⟨-318520000,-224020000⟩,⟨-101085000,-73677600⟩,⟨131098500,156474000⟩,⟨-132042000,-107133300⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I109Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I110Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨4,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨1,9⟩,false,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I110 : Rows grid tA032W005 32 5 110 111 :=
  rows_single (checked_row grid tA032W005 32 5 110 ⟨1310720000,⟨1244500000,1271480000⟩,⟨-411200000,-318400000⟩,⟨-92688000,-65693700⟩,⟨128144700,153507000⟩,⟨-135576000,-110556900⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I110Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I111Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨3,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,9⟩,false,0⟩,⟨⟨9,13⟩,true,0⟩,⟨⟨13,15⟩,true,0⟩,⟨⟨15,18⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,21⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,10⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩,⟨⟨7,14⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,27⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I111 : Rows grid tA032W005 32 5 111 112 :=
  rows_single (checked_row grid tA032W005 32 5 111 ⟨1310720000,⟨1210880000,1244620000⟩,⟨-501640000,-411080000⟩,⟨-84069000,-57553200⟩,⟨125109900,150447000⟩,⟨-139029000,-113915700⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I111Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B096T098 : Rows grid tA032W005 32 5 96 98 :=
  rows_join (l:=96) (m:=97) (u:=98) rA032W005I096 rA032W005I097
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B098T100 : Rows grid tA032W005 32 5 98 100 :=
  rows_join (l:=98) (m:=99) (u:=100) rA032W005I098 rA032W005I099
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B100T102 : Rows grid tA032W005 32 5 100 102 :=
  rows_join (l:=100) (m:=101) (u:=102) rA032W005I100 rA032W005I101
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B102T104 : Rows grid tA032W005 32 5 102 104 :=
  rows_join (l:=102) (m:=103) (u:=104) rA032W005I102 rA032W005I103
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B104T106 : Rows grid tA032W005 32 5 104 106 :=
  rows_join (l:=104) (m:=105) (u:=106) rA032W005I104 rA032W005I105
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B106T108 : Rows grid tA032W005 32 5 106 108 :=
  rows_join (l:=106) (m:=107) (u:=108) rA032W005I106 rA032W005I107
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B108T110 : Rows grid tA032W005 32 5 108 110 :=
  rows_join (l:=108) (m:=109) (u:=110) rA032W005I108 rA032W005I109
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B110T112 : Rows grid tA032W005 32 5 110 112 :=
  rows_join (l:=110) (m:=111) (u:=112) rA032W005I110 rA032W005I111
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B096T100 : Rows grid tA032W005 32 5 96 100 :=
  rows_join (l:=96) (m:=98) (u:=100) blockA032W005I096B096T098 blockA032W005I096B098T100
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B100T104 : Rows grid tA032W005 32 5 100 104 :=
  rows_join (l:=100) (m:=102) (u:=104) blockA032W005I096B100T102 blockA032W005I096B102T104
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B104T108 : Rows grid tA032W005 32 5 104 108 :=
  rows_join (l:=104) (m:=106) (u:=108) blockA032W005I096B104T106 blockA032W005I096B106T108
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B108T112 : Rows grid tA032W005 32 5 108 112 :=
  rows_join (l:=108) (m:=110) (u:=112) blockA032W005I096B108T110 blockA032W005I096B110T112
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B096T104 : Rows grid tA032W005 32 5 96 104 :=
  rows_join (l:=96) (m:=100) (u:=104) blockA032W005I096B096T100 blockA032W005I096B100T104
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I096B104T112 : Rows grid tA032W005 32 5 104 112 :=
  rows_join (l:=104) (m:=108) (u:=112) blockA032W005I096B104T108 blockA032W005I096B108T112
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA032W005I096 : Rows grid tA032W005 32 5 96 112 :=
  rows_join (l:=96) (m:=104) (u:=112) blockA032W005I096B096T104 blockA032W005I096B104T112
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I128Parts : Array SexticBands.Piece := #[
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
private theorem rA032W005I128 : Rows grid tA032W005 32 5 128 129 :=
  rows_single (checked_row grid tA032W005 32 5 128 ⟨1310720000,⟨-96480000,60000⟩,⟨-1310720000,-1307100000⟩,⟨67705200,94809000⟩,⟨63674100,86244000⟩,⟨-183441000,-159008400⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I128Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I129Parts : Array SexticBands.Piece := #[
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
private theorem rA032W005I129 : Rows grid tA032W005 32 5 129 130 :=
  rows_single (checked_row grid tA032W005 32 5 129 ⟨1310720000,⟨-192380000,-96360000⟩,⟨-1307220000,-1296460000⟩,⟨75645900,103146000⟩,⟨59602500,81882000⟩,⟨-185124000,-160866000⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I129Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I130Parts : Array SexticBands.Piece := #[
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
private theorem rA032W005I130 : Rows grid tA032W005 32 5 130 131 :=
  rows_single (checked_row grid tA032W005 32 5 130 ⟨1310720000,⟨-287240000,-192260000⟩,⟨-1296580000,-1278800000⟩,⟨83403000,111234000⟩,⟨55495800,77469000⟩,⟨-186693000,-162626400⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I130Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I131Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I131 : Rows grid tA032W005 32 5 131 132 :=
  rows_single (checked_row grid tA032W005 32 5 131 ⟨1310720000,⟨-380540000,-287120000⟩,⟨-1278920000,-1254220000⟩,⟨90960300,119055000⟩,⟨51356700,73011000⟩,⟨-188151000,-164286900⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I131Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I132Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I132 : Rows grid tA032W005 32 5 132 133 :=
  rows_single (checked_row grid tA032W005 32 5 132 ⟨1310720000,⟨-471780000,-380420000⟩,⟨-1254340000,-1222820000⟩,⟨98296200,126591000⟩,⟨47185200,68508000⟩,⟨-189495000,-165850200⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I132Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I133Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I133 : Rows grid tA032W005 32 5 133 134 :=
  rows_single (checked_row grid tA032W005 32 5 133 ⟨1310720000,⟨-560460000,-471660000⟩,⟨-1222940000,-1184800000⟩,⟨105397200,133818000⟩,⟨42984000,63966000⟩,⟨-190722000,-167313600⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I133Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I134Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I134 : Rows grid tA032W005 32 5 134 135 :=
  rows_single (checked_row grid tA032W005 32 5 134 ⟨1310720000,⟨-646100000,-560340000⟩,⟨-1184920000,-1140380000⟩,⟨112244400,140727000⟩,⟨38761200,59385000⟩,⟨-191838000,-168674400⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I134Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I135Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I135 : Rows grid tA032W005 32 5 135 136 :=
  rows_single (checked_row grid tA032W005 32 5 135 ⟨1310720000,⟨-728240000,-645980000⟩,⟨-1140500000,-1089760000⟩,⟨118821600,147294000⟩,⟨34511400,54768000⟩,⟨-192837000,-169935300⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I135Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I136Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I136 : Rows grid tA032W005 32 5 136 137 :=
  rows_single (checked_row grid tA032W005 32 5 136 ⟨1310720000,⟨-806440000,-728120000⟩,⟨-1089880000,-1033240000⟩,⟨125109900,153507000⟩,⟨30242700,50115000⟩,⟨-193722000,-171093600⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I136Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I137Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I137 : Rows grid tA032W005 32 5 137 138 :=
  rows_single (checked_row grid tA032W005 32 5 137 ⟨1310720000,⟨-880280000,-806320000⟩,⟨-1033360000,-971100000⟩,⟨131098500,159351000⟩,⟨25955100,45435000⟩,⟨-194487000,-172149300⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I137Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I138Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I138 : Rows grid tA032W005 32 5 138 139 :=
  rows_single (checked_row grid tA032W005 32 5 138 ⟨1310720000,⟨-949340000,-880160000⟩,⟨-971220000,-903720000⟩,⟨136773900,164808000⟩,⟨21651300,40728000⟩,⟨-195138000,-173102400⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I138Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I139Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I139 : Rows grid tA032W005 32 5 139 140 :=
  rows_single (checked_row grid tA032W005 32 5 139 ⟨1310720000,⟨-1013260000,-949220000⟩,⟨-903840000,-831440000⟩,⟨142117200,169872000⟩,⟨17334000,35994000⟩,⟨-195669000,-173947500⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I139Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I140Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,false,32768000⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I140 : Rows grid tA032W005 32 5 140 141 :=
  rows_single (checked_row grid tA032W005 32 5 140 ⟨1310720000,⟨-1071680000,-1013140000⟩,⟨-831560000,-754660000⟩,⟨147117600,174525000⟩,⟨13008600,31239000⟩,⟨-196083000,-174690000⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I140Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I141Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,3⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,false,32768000⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I141 : Rows grid tA032W005 32 5 141 142 :=
  rows_single (checked_row grid tA032W005 32 5 141 ⟨1310720000,⟨-1124300000,-1071560000⟩,⟨-754780000,-673780000⟩,⟨151764300,178758000⟩,⟨8672400,26466000⟩,⟨-196380000,-175327200⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I141Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I142Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,3⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,false,32768000⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I142 : Rows grid tA032W005 32 5 142 143 :=
  rows_single (checked_row grid tA032W005 32 5 142 ⟨1310720000,⟨-1170820000,-1124180000⟩,⟨-673900000,-589240000⟩,⟨156043800,182559000⟩,⟨4333500,21678000⟩,⟨-196557000,-175859100⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I142Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I143Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,2⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,false,32768000⟩],[⟨⟨0,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I143 : Rows grid tA032W005 32 5 143 144 :=
  rows_single (checked_row grid tA032W005 32 5 143 ⟨1310720000,⟨-1211000000,-1170700000⟩,⟨-589360000,-501520000⟩,⟨159948000,185922000⟩,⟨-9000,16875000⟩,⟨-196608000,-176285700⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I143Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B128T130 : Rows grid tA032W005 32 5 128 130 :=
  rows_join (l:=128) (m:=129) (u:=130) rA032W005I128 rA032W005I129
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B130T132 : Rows grid tA032W005 32 5 130 132 :=
  rows_join (l:=130) (m:=131) (u:=132) rA032W005I130 rA032W005I131
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B132T134 : Rows grid tA032W005 32 5 132 134 :=
  rows_join (l:=132) (m:=133) (u:=134) rA032W005I132 rA032W005I133
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B134T136 : Rows grid tA032W005 32 5 134 136 :=
  rows_join (l:=134) (m:=135) (u:=136) rA032W005I134 rA032W005I135
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B136T138 : Rows grid tA032W005 32 5 136 138 :=
  rows_join (l:=136) (m:=137) (u:=138) rA032W005I136 rA032W005I137
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B138T140 : Rows grid tA032W005 32 5 138 140 :=
  rows_join (l:=138) (m:=139) (u:=140) rA032W005I138 rA032W005I139
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B140T142 : Rows grid tA032W005 32 5 140 142 :=
  rows_join (l:=140) (m:=141) (u:=142) rA032W005I140 rA032W005I141
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B142T144 : Rows grid tA032W005 32 5 142 144 :=
  rows_join (l:=142) (m:=143) (u:=144) rA032W005I142 rA032W005I143
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B128T132 : Rows grid tA032W005 32 5 128 132 :=
  rows_join (l:=128) (m:=130) (u:=132) blockA032W005I128B128T130 blockA032W005I128B130T132
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B132T136 : Rows grid tA032W005 32 5 132 136 :=
  rows_join (l:=132) (m:=134) (u:=136) blockA032W005I128B132T134 blockA032W005I128B134T136
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B136T140 : Rows grid tA032W005 32 5 136 140 :=
  rows_join (l:=136) (m:=138) (u:=140) blockA032W005I128B136T138 blockA032W005I128B138T140
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B140T144 : Rows grid tA032W005 32 5 140 144 :=
  rows_join (l:=140) (m:=142) (u:=144) blockA032W005I128B140T142 blockA032W005I128B142T144
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B128T136 : Rows grid tA032W005 32 5 128 136 :=
  rows_join (l:=128) (m:=132) (u:=136) blockA032W005I128B128T132 blockA032W005I128B132T136
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I128B136T144 : Rows grid tA032W005 32 5 136 144 :=
  rows_join (l:=136) (m:=140) (u:=144) blockA032W005I128B136T140 blockA032W005I128B140T144
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA032W005I128 : Rows grid tA032W005 32 5 128 144 :=
  rows_join (l:=128) (m:=136) (u:=144) blockA032W005I128B128T136 blockA032W005I128B136T144
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I160Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I160 : Rows grid tA032W005 32 5 160 161 :=
  rows_single (checked_row grid tA032W005 32 5 160 ⟨1310720000,⟨-926860000,-856060000⟩,⟨926740000,992540000⟩,⟨155009700,181650000⟩,⟨-79680000,-57553200⟩,⟨-185922000,-161757000⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I160Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I161Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I161 : Rows grid tA032W005 32 5 161 162 :=
  rows_single (checked_row grid tA032W005 32 5 161 ⟨1310720000,⟨-856180000,-780720000⟩,⟨992420000,1052840000⟩,⟨150635700,177738000⟩,⟨-84069000,-61641000⟩,⟨-184296000,-159948000⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I161Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I162Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I162 : Rows grid tA032W005 32 5 162 163 :=
  rows_single (checked_row grid tA032W005 32 5 162 ⟨1310720000,⟨-780840000,-701160000⟩,⟨1052720000,1107420000⟩,⟨145899900,173400000⟩,⟨-88404000,-65693700⟩,⟨-182559000,-158044500⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I162Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I163Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨1,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I163 : Rows grid tA032W005 32 5 163 164 :=
  rows_single (checked_row grid tA032W005 32 5 163 ⟨1310720000,⟨-701280000,-617800000⟩,⟨1107300000,1156000000⟩,⟨140810400,168645000⟩,⟨-92688000,-69705900⟩,⟨-180714000,-156043800⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I163Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I164Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I164 : Rows grid tA032W005 32 5 164 165 :=
  rows_single (checked_row grid tA032W005 32 5 164 ⟨1310720000,⟨-617920000,-531080000⟩,⟨1155880000,1198320000⟩,⟨135386100,163482000⟩,⟨-96915000,-73677600⟩,⟨-178758000,-153951300⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I164Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I165Parts : Array SexticBands.Piece := #[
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
private theorem rA032W005I165 : Rows grid tA032W005 32 5 165 166 :=
  rows_single (checked_row grid tA032W005 32 5 165 ⟨1310720000,⟨-531200000,-441500000⟩,⟨1198200000,1234160000⟩,⟨129632400,157926000⟩,⟨-101085000,-77603400⟩,⟨-176694000,-151764300⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I165Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I166Parts : Array SexticBands.Piece := #[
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
private theorem rA032W005I166 : Rows grid tA032W005 32 5 166 167 :=
  rows_single (checked_row grid tA032W005 32 5 166 ⟨1310720000,⟨-441620000,-349520000⟩,⟨1234040000,1263300000⟩,⟨123565500,151989000⟩,⟨-105192000,-81480600⟩,⟨-174525000,-149485500⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I166Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I167Parts : Array SexticBands.Piece := #[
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
private theorem rA032W005I167 : Rows grid tA032W005 32 5 167 168 :=
  rows_single (checked_row grid tA032W005 32 5 167 ⟨1310720000,⟨-349640000,-255640000⟩,⟨1263180000,1285580000⟩,⟨117204300,145683000⟩,⟨-109236000,-85311900⟩,⟨-172251000,-147117600⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I167Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I168Parts : Array SexticBands.Piece := #[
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
private theorem rA032W005I168 : Rows grid tA032W005 32 5 168 169 :=
  rows_single (checked_row grid tA032W005 32 5 168 ⟨1310720000,⟨-255760000,-160380000⟩,⟨1285460000,1300920000⟩,⟨110556900,139029000⟩,⟨-113217000,-89089200⟩,⟨-169872000,-144660600⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I168Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I169Parts : Array SexticBands.Piece := #[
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
private theorem rA032W005I169 : Rows grid tA032W005 32 5 169 170 :=
  rows_single (checked_row grid tA032W005 32 5 169 ⟨1310720000,⟨-160500000,-64240000⟩,⟨1300800000,1309200000⟩,⟨103644900,132042000⟩,⟨-117126000,-92815200⟩,⟨-167391000,-142117200⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I169Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I170Parts : Array SexticBands.Piece := #[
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
private theorem rA032W005I170 : Rows grid tA032W005 32 5 170 171 :=
  rows_single (checked_row grid tA032W005 32 5 170 ⟨1310720000,⟨-64360000,32220000⟩,⟨1309080000,1310720000⟩,⟨96484500,124734000⟩,⟨-120966000,-96484500⟩,⟨-164808000,-139487400⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I170Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I171Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I171 : Rows grid tA032W005 32 5 171 172 :=
  rows_single (checked_row grid tA032W005 32 5 171 ⟨1310720000,⟨32100000,128520000⟩,⟨1304340000,1310380000⟩,⟨89089200,117126000⟩,⟨-124734000,-100094400⟩,⟨-162129000,-136773900⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I171Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I172Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I172 : Rows grid tA032W005 32 5 172 173 :=
  rows_single (checked_row grid tA032W005 32 5 172 ⟨1310720000,⟨128400000,224140000⟩,⟨1291360000,1304460000⟩,⟨81480600,109236000⟩,⟨-128427000,-103644900⟩,⟨-159351000,-133976700⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I172Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I173Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,9⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I173 : Rows grid tA032W005 32 5 173 174 :=
  rows_single (checked_row grid tA032W005 32 5 173 ⟨1310720000,⟨224020000,318520000⟩,⟨1271360000,1291480000⟩,⟨73677600,101085000⟩,⟨-132042000,-107133300⟩,⟨-156474000,-131098500⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I173Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I174Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I174 : Rows grid tA032W005 32 5 174 175 :=
  rows_single (checked_row grid tA032W005 32 5 174 ⟨1310720000,⟨318400000,411200000⟩,⟨1244500000,1271480000⟩,⟨65693700,92688000⟩,⟨-135576000,-110556900⟩,⟨-153507000,-128144700⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I174Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA032W005I175Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩,⟨⟨13,14⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩,⟨⟨12,14⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA032W005I175 : Rows grid tA032W005 32 5 175 176 :=
  rows_single (checked_row grid tA032W005 32 5 175 ⟨1310720000,⟨411080000,501640000⟩,⟨1210880000,1244620000⟩,⟨57553200,84069000⟩,⟨-139029000,-113915700⟩,⟨-150447000,-125109900⟩,⟨0,0⟩⟩
    (by rfl) rA032W005I175Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B160T162 : Rows grid tA032W005 32 5 160 162 :=
  rows_join (l:=160) (m:=161) (u:=162) rA032W005I160 rA032W005I161
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B162T164 : Rows grid tA032W005 32 5 162 164 :=
  rows_join (l:=162) (m:=163) (u:=164) rA032W005I162 rA032W005I163
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B164T166 : Rows grid tA032W005 32 5 164 166 :=
  rows_join (l:=164) (m:=165) (u:=166) rA032W005I164 rA032W005I165
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B166T168 : Rows grid tA032W005 32 5 166 168 :=
  rows_join (l:=166) (m:=167) (u:=168) rA032W005I166 rA032W005I167
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B168T170 : Rows grid tA032W005 32 5 168 170 :=
  rows_join (l:=168) (m:=169) (u:=170) rA032W005I168 rA032W005I169
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B170T172 : Rows grid tA032W005 32 5 170 172 :=
  rows_join (l:=170) (m:=171) (u:=172) rA032W005I170 rA032W005I171
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B172T174 : Rows grid tA032W005 32 5 172 174 :=
  rows_join (l:=172) (m:=173) (u:=174) rA032W005I172 rA032W005I173
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B174T176 : Rows grid tA032W005 32 5 174 176 :=
  rows_join (l:=174) (m:=175) (u:=176) rA032W005I174 rA032W005I175
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B160T164 : Rows grid tA032W005 32 5 160 164 :=
  rows_join (l:=160) (m:=162) (u:=164) blockA032W005I160B160T162 blockA032W005I160B162T164
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B164T168 : Rows grid tA032W005 32 5 164 168 :=
  rows_join (l:=164) (m:=166) (u:=168) blockA032W005I160B164T166 blockA032W005I160B166T168
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B168T172 : Rows grid tA032W005 32 5 168 172 :=
  rows_join (l:=168) (m:=170) (u:=172) blockA032W005I160B168T170 blockA032W005I160B170T172
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B172T176 : Rows grid tA032W005 32 5 172 176 :=
  rows_join (l:=172) (m:=174) (u:=176) blockA032W005I160B172T174 blockA032W005I160B174T176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B160T168 : Rows grid tA032W005 32 5 160 168 :=
  rows_join (l:=160) (m:=164) (u:=168) blockA032W005I160B160T164 blockA032W005I160B164T168
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA032W005I160B168T176 : Rows grid tA032W005 32 5 168 176 :=
  rows_join (l:=168) (m:=172) (u:=176) blockA032W005I160B168T172 blockA032W005I160B172T176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA032W005I160 : Rows grid tA032W005 32 5 160 176 :=
  rows_join (l:=160) (m:=168) (u:=176) blockA032W005I160B160T168 blockA032W005I160B168T176
end EHP.Certificates.SexticProjectedPhase.F675_750
end
