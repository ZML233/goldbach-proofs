import Conjectures.Erdos.P114.M3698
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I096Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨1,4⟩,false,0⟩,⟨⟨4,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I096 : Rows grid tA037W006 37 6 96 97 :=
  rows_single (checked_row grid tA037W006 37 6 96 ⟨1310720000,⟨926740000,992540000⟩,⟨856060000,926860000⟩,⟨-176694000,-148311000⟩,⟨165850200,190122000⟩,⟨-68508000,-45087300⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I096Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I097Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨5,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨2,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,7⟩,true,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,8⟩,true,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I097 : Rows grid tA037W006 37 6 97 98 :=
  rows_single (checked_row grid tA037W006 37 6 97 ⟨1310720000,⟨992420000,1052840000⟩,⟨780720000,856180000⟩,⟨-172251000,-143399700⟩,⟨164286900,188835000⟩,⟨-73011000,-49275000⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I097Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I098Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨1,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,false,29491200⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,false,36044800⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I098 : Rows grid tA037W006 37 6 98 99 :=
  rows_single (checked_row grid tA037W006 37 6 98 ⟨1310720000,⟨1052720000,1107420000⟩,⟨701160000,780840000⟩,⟨-167391000,-138140100⟩,⟨162626400,187434000⟩,⟨-77469000,-53430300⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I098Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I099Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨9,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨2,7⟩,false,0⟩,⟨⟨7,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I099 : Rows grid tA037W006 37 6 99 100 :=
  rows_single (checked_row grid tA037W006 37 6 99 ⟨1310720000,⟨1107300000,1156000000⟩,⟨617800000,701280000⟩,⟨-162129000,-132548400⟩,⟨160866000,185922000⟩,⟨-81882000,-57553200⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I099Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I100Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,14⟩,true,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I100 : Rows grid tA037W006 37 6 100 101 :=
  rows_single (checked_row grid tA037W006 37 6 100 ⟨1310720000,⟨1155880000,1198320000⟩,⟨531080000,617920000⟩,⟨-156474000,-126638100⟩,⟨159008400,184296000⟩,⟨-86244000,-61641000⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I100Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I101Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨1,3⟩,false,0⟩,⟨⟨3,6⟩,true,0⟩,⟨⟨6,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,false,22937600⟩],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I101 : Rows grid tA037W006 37 6 101 102 :=
  rows_single (checked_row grid tA037W006 37 6 101 ⟨1310720000,⟨1198200000,1234160000⟩,⟨441500000,531200000⟩,⟨-150447000,-120420000⟩,⟨157056300,182559000⟩,⟨-90552000,-65693700⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I101Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I102Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨3,7⟩,false,0⟩,⟨⟨7,12⟩,false,0⟩,⟨⟨12,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,12⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I102 : Rows grid tA037W006 37 6 102 103 :=
  rows_single (checked_row grid tA037W006 37 6 102 ⟨1310720000,⟨1234040000,1263300000⟩,⟨349520000,441620000⟩,⟨-144054000,-113915700⟩,⟨155009700,180714000⟩,⟨-94809000,-69705900⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I102Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I103Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨5,8⟩,false,0⟩,⟨⟨8,12⟩,false,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨2,7⟩,false,0⟩,⟨⟨7,12⟩,false,0⟩,⟨⟨12,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I103 : Rows grid tA037W006 37 6 103 104 :=
  rows_single (checked_row grid tA037W006 37 6 103 ⟨1310720000,⟨1263180000,1285580000⟩,⟨255640000,349640000⟩,⟨-137313000,-107133300⟩,⟨152868600,178758000⟩,⟨-99006000,-73677600⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I103Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I104Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨8,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨3,7⟩,false,0⟩,⟨⟨7,12⟩,false,0⟩,⟨⟨12,16⟩,false,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,19⟩,true,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,11⟩,true,0⟩,⟨⟨11,17⟩,false,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I104 : Rows grid tA037W006 37 6 104 105 :=
  rows_single (checked_row grid tA037W006 37 6 104 ⟨1310720000,⟨1285460000,1300920000⟩,⟨160380000,255760000⟩,⟨-130245000,-100094400⟩,⟨150635700,176694000⟩,⟨-103146000,-77603400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I104Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I105Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨2,11⟩,false,0⟩,⟨⟨11,16⟩,false,0⟩,⟨⟨16,18⟩,true,0⟩,⟨⟨18,21⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,30⟩,true,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I105 : Rows grid tA037W006 37 6 105 106 :=
  rows_single (checked_row grid tA037W006 37 6 105 ⟨1310720000,⟨1300800000,1309200000⟩,⟨64240000,160500000⟩,⟨-122859000,-92815200⟩,⟨148311000,174525000⟩,⟨-107223000,-81480600⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I105Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I106Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨4,11⟩,false,0⟩,⟨⟨11,15⟩,false,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,19⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨1,11⟩,false,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I106 : Rows grid tA037W006 37 6 106 107 :=
  rows_single (checked_row grid tA037W006 37 6 106 ⟨1310720000,⟨1309080000,1310720000⟩,⟨-32220000,64360000⟩,⟨-115179000,-85311900⟩,⟨145899900,172251000⟩,⟨-111234000,-85311900⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I106Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I107Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨7,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,14⟩,true,0⟩,⟨⟨14,16⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨2,11⟩,false,0⟩,⟨⟨11,15⟩,false,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,20⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I107 : Rows grid tA037W006 37 6 107 108 :=
  rows_single (checked_row grid tA037W006 37 6 107 ⟨1310720000,⟨1304340000,1310380000⟩,⟨-128520000,-32100000⟩,⟨-107223000,-77603400⟩,⟨143399700,169872000⟩,⟨-115179000,-89089200⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I107Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I108Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨5,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨1,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I108 : Rows grid tA037W006 37 6 108 109 :=
  rows_single (checked_row grid tA037W006 37 6 108 ⟨1310720000,⟨1291360000,1304460000⟩,⟨-224140000,-128400000⟩,⟨-99006000,-69705900⟩,⟨140810400,167391000⟩,⟨-119055000,-92815200⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I108Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I109Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨8,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨3,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,17⟩,true,0⟩,⟨⟨17,20⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,true,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I109 : Rows grid tA037W006 37 6 109 110 :=
  rows_single (checked_row grid tA037W006 37 6 109 ⟨1310720000,⟨1271360000,1291480000⟩,⟨-318520000,-224020000⟩,⟨-90552000,-61641000⟩,⟨138140100,164808000⟩,⟨-122859000,-96484500⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I109Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I110Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨6,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨2,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,11⟩,false,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,true,0⟩,⟨⟨23,24⟩,true,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,26⟩,true,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,27⟩,true,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩,⟨⟨12,13⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I110 : Rows grid tA037W006 37 6 110 111 :=
  rows_single (checked_row grid tA037W006 37 6 110 ⟨1310720000,⟨1244500000,1271480000⟩,⟨-411200000,-318400000⟩,⟨-81882000,-53430300⟩,⟨135386100,162129000⟩,⟨-126591000,-100094400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I110Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I111Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[⟨⟨4,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩]⟩,
    ⟨9830400,[],[⟨⟨1,10⟩,false,0⟩,⟨⟨10,14⟩,true,0⟩,⟨⟨14,16⟩,true,0⟩,⟨⟨16,17⟩,true,0⟩,⟨⟨17,18⟩,true,0⟩,⟨⟨18,19⟩,false,0⟩]⟩,
    ⟨13107200,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,10⟩,false,0⟩,⟨⟨10,15⟩,true,0⟩,⟨⟨15,20⟩,false,0⟩]⟩,
    ⟨16384000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,16⟩,true,0⟩,⟨⟨16,19⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩,⟨⟨11,17⟩,true,0⟩,⟨⟨17,20⟩,true,0⟩,⟨⟨20,23⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,13⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,24⟩,true,0⟩,⟨⟨24,26⟩,true,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,14⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,28⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I111 : Rows grid tA037W006 37 6 111 112 :=
  rows_single (checked_row grid tA037W006 37 6 111 ⟨1310720000,⟨1210880000,1244620000⟩,⟨-501640000,-411080000⟩,⟨-73011000,-45087300⟩,⟨132548400,159351000⟩,⟨-130245000,-103644900⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I111Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B096T098 : Rows grid tA037W006 37 6 96 98 :=
  rows_join (l:=96) (m:=97) (u:=98) rA037W006I096 rA037W006I097
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B098T100 : Rows grid tA037W006 37 6 98 100 :=
  rows_join (l:=98) (m:=99) (u:=100) rA037W006I098 rA037W006I099
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B100T102 : Rows grid tA037W006 37 6 100 102 :=
  rows_join (l:=100) (m:=101) (u:=102) rA037W006I100 rA037W006I101
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B102T104 : Rows grid tA037W006 37 6 102 104 :=
  rows_join (l:=102) (m:=103) (u:=104) rA037W006I102 rA037W006I103
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B104T106 : Rows grid tA037W006 37 6 104 106 :=
  rows_join (l:=104) (m:=105) (u:=106) rA037W006I104 rA037W006I105
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B106T108 : Rows grid tA037W006 37 6 106 108 :=
  rows_join (l:=106) (m:=107) (u:=108) rA037W006I106 rA037W006I107
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B108T110 : Rows grid tA037W006 37 6 108 110 :=
  rows_join (l:=108) (m:=109) (u:=110) rA037W006I108 rA037W006I109
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B110T112 : Rows grid tA037W006 37 6 110 112 :=
  rows_join (l:=110) (m:=111) (u:=112) rA037W006I110 rA037W006I111
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B096T100 : Rows grid tA037W006 37 6 96 100 :=
  rows_join (l:=96) (m:=98) (u:=100) blockA037W006I096B096T098 blockA037W006I096B098T100
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B100T104 : Rows grid tA037W006 37 6 100 104 :=
  rows_join (l:=100) (m:=102) (u:=104) blockA037W006I096B100T102 blockA037W006I096B102T104
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B104T108 : Rows grid tA037W006 37 6 104 108 :=
  rows_join (l:=104) (m:=106) (u:=108) blockA037W006I096B104T106 blockA037W006I096B106T108
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B108T112 : Rows grid tA037W006 37 6 108 112 :=
  rows_join (l:=108) (m:=110) (u:=112) blockA037W006I096B108T110 blockA037W006I096B110T112
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B096T104 : Rows grid tA037W006 37 6 96 104 :=
  rows_join (l:=96) (m:=100) (u:=104) blockA037W006I096B096T100 blockA037W006I096B100T104
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I096B104T112 : Rows grid tA037W006 37 6 104 112 :=
  rows_join (l:=104) (m:=108) (u:=112) blockA037W006I096B104T108 blockA037W006I096B108T112
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA037W006I096 : Rows grid tA037W006 37 6 96 112 :=
  rows_join (l:=96) (m:=104) (u:=112) blockA037W006I096B096T104 blockA037W006I096B104T112
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I128Parts : Array SexticBands.Piece := #[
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
private theorem rA037W006I128 : Rows grid tA037W006 37 6 128 129 :=
  rows_single (checked_row grid tA037W006 37 6 128 ⟨1310720000,⟨-96480000,60000⟩,⟨-1310720000,-1307100000⟩,⟨77603400,107223000⟩,⟨73677600,99006000⟩,⟨-178758000,-152868600⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I128Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I129Parts : Array SexticBands.Piece := #[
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
private theorem rA037W006I129 : Rows grid tA037W006 37 6 129 130 :=
  rows_single (checked_row grid tA037W006 37 6 129 ⟨1310720000,⟨-192380000,-96360000⟩,⟨-1307220000,-1296460000⟩,⟨85311900,115179000⟩,⟨69705900,94809000⟩,⟨-180714000,-155009700⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I129Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I130Parts : Array SexticBands.Piece := #[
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
private theorem rA037W006I130 : Rows grid tA037W006 37 6 130 131 :=
  rows_single (checked_row grid tA037W006 37 6 130 ⟨1310720000,⟨-287240000,-192260000⟩,⟨-1296580000,-1278800000⟩,⟨92815200,122859000⟩,⟨65693700,90552000⟩,⟨-182559000,-157056300⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I130Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I131Parts : Array SexticBands.Piece := #[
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
private theorem rA037W006I131 : Rows grid tA037W006 37 6 131 132 :=
  rows_single (checked_row grid tA037W006 37 6 131 ⟨1310720000,⟨-380540000,-287120000⟩,⟨-1278920000,-1254220000⟩,⟨100094400,130245000⟩,⟨61641000,86244000⟩,⟨-184296000,-159008400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I131Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I132Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I132 : Rows grid tA037W006 37 6 132 133 :=
  rows_single (checked_row grid tA037W006 37 6 132 ⟨1310720000,⟨-471780000,-380420000⟩,⟨-1254340000,-1222820000⟩,⟨107133300,137313000⟩,⟨57553200,81882000⟩,⟨-185922000,-160866000⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I132Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I133Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I133 : Rows grid tA037W006 37 6 133 134 :=
  rows_single (checked_row grid tA037W006 37 6 133 ⟨1310720000,⟨-560460000,-471660000⟩,⟨-1222940000,-1184800000⟩,⟨113915700,144054000⟩,⟨53430300,77469000⟩,⟨-187434000,-162626400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I133Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I134Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I134 : Rows grid tA037W006 37 6 134 135 :=
  rows_single (checked_row grid tA037W006 37 6 134 ⟨1310720000,⟨-646100000,-560340000⟩,⟨-1184920000,-1140380000⟩,⟨120420000,150447000⟩,⟨49275000,73011000⟩,⟨-188835000,-164286900⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I134Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I135Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I135 : Rows grid tA037W006 37 6 135 136 :=
  rows_single (checked_row grid tA037W006 37 6 135 ⟨1310720000,⟨-728240000,-645980000⟩,⟨-1140500000,-1089760000⟩,⟨126638100,156474000⟩,⟨45087300,68508000⟩,⟨-190122000,-165850200⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I135Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I136Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I136 : Rows grid tA037W006 37 6 136 137 :=
  rows_single (checked_row grid tA037W006 37 6 136 ⟨1310720000,⟨-806440000,-728120000⟩,⟨-1089880000,-1033240000⟩,⟨132548400,162129000⟩,⟨40875300,63966000⟩,⟨-191295000,-167313600⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I136Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I137Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I137 : Rows grid tA037W006 37 6 137 138 :=
  rows_single (checked_row grid tA037W006 37 6 137 ⟨1310720000,⟨-880280000,-806320000⟩,⟨-1033360000,-971100000⟩,⟨138140100,167391000⟩,⟨36639000,59385000⟩,⟨-192354000,-168674400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I137Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I138Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I138 : Rows grid tA037W006 37 6 138 139 :=
  rows_single (checked_row grid tA037W006 37 6 138 ⟨1310720000,⟨-949340000,-880160000⟩,⟨-971220000,-903720000⟩,⟨143399700,172251000⟩,⟨32378400,54768000⟩,⟨-193293000,-169935300⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I138Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I139Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,3⟩,false,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I139 : Rows grid tA037W006 37 6 139 140 :=
  rows_single (checked_row grid tA037W006 37 6 139 ⟨1310720000,⟨-1013260000,-949220000⟩,⟨-903840000,-831440000⟩,⟨148311000,176694000⟩,⟨28098900,50115000⟩,⟨-194118000,-171093600⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I139Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I140Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I140 : Rows grid tA037W006 37 6 140 141 :=
  rows_single (checked_row grid tA037W006 37 6 140 ⟨1310720000,⟨-1071680000,-1013140000⟩,⟨-831560000,-754660000⟩,⟨152868600,180714000⟩,⟨23803200,45435000⟩,⟨-194826000,-172149300⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I140Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I141Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I141 : Rows grid tA037W006 37 6 141 142 :=
  rows_single (checked_row grid tA037W006 37 6 141 ⟨1310720000,⟨-1124300000,-1071560000⟩,⟨-754780000,-673780000⟩,⟨157056300,184296000⟩,⟨19494000,40728000⟩,⟨-195417000,-173102400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I141Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I142Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I142 : Rows grid tA037W006 37 6 142 143 :=
  rows_single (checked_row grid tA037W006 37 6 142 ⟨1310720000,⟨-1170820000,-1124180000⟩,⟨-673900000,-589240000⟩,⟨160866000,187434000⟩,⟨15171300,35994000⟩,⟨-195891000,-173947500⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I142Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I143Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,7⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,false,36044800⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I143 : Rows grid tA037W006 37 6 143 144 :=
  rows_single (checked_row grid tA037W006 37 6 143 ⟨1310720000,⟨-1211000000,-1170700000⟩,⟨-589360000,-501520000⟩,⟨164286900,190122000⟩,⟨10840500,31239000⟩,⟨-196245000,-174690000⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I143Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B128T130 : Rows grid tA037W006 37 6 128 130 :=
  rows_join (l:=128) (m:=129) (u:=130) rA037W006I128 rA037W006I129
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B130T132 : Rows grid tA037W006 37 6 130 132 :=
  rows_join (l:=130) (m:=131) (u:=132) rA037W006I130 rA037W006I131
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B132T134 : Rows grid tA037W006 37 6 132 134 :=
  rows_join (l:=132) (m:=133) (u:=134) rA037W006I132 rA037W006I133
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B134T136 : Rows grid tA037W006 37 6 134 136 :=
  rows_join (l:=134) (m:=135) (u:=136) rA037W006I134 rA037W006I135
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B136T138 : Rows grid tA037W006 37 6 136 138 :=
  rows_join (l:=136) (m:=137) (u:=138) rA037W006I136 rA037W006I137
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B138T140 : Rows grid tA037W006 37 6 138 140 :=
  rows_join (l:=138) (m:=139) (u:=140) rA037W006I138 rA037W006I139
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B140T142 : Rows grid tA037W006 37 6 140 142 :=
  rows_join (l:=140) (m:=141) (u:=142) rA037W006I140 rA037W006I141
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B142T144 : Rows grid tA037W006 37 6 142 144 :=
  rows_join (l:=142) (m:=143) (u:=144) rA037W006I142 rA037W006I143
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B128T132 : Rows grid tA037W006 37 6 128 132 :=
  rows_join (l:=128) (m:=130) (u:=132) blockA037W006I128B128T130 blockA037W006I128B130T132
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B132T136 : Rows grid tA037W006 37 6 132 136 :=
  rows_join (l:=132) (m:=134) (u:=136) blockA037W006I128B132T134 blockA037W006I128B134T136
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B136T140 : Rows grid tA037W006 37 6 136 140 :=
  rows_join (l:=136) (m:=138) (u:=140) blockA037W006I128B136T138 blockA037W006I128B138T140
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B140T144 : Rows grid tA037W006 37 6 140 144 :=
  rows_join (l:=140) (m:=142) (u:=144) blockA037W006I128B140T142 blockA037W006I128B142T144
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B128T136 : Rows grid tA037W006 37 6 128 136 :=
  rows_join (l:=128) (m:=132) (u:=136) blockA037W006I128B128T132 blockA037W006I128B132T136
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I128B136T144 : Rows grid tA037W006 37 6 136 144 :=
  rows_join (l:=136) (m:=140) (u:=144) blockA037W006I128B136T140 blockA037W006I128B140T144
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA037W006I128 : Rows grid tA037W006 37 6 128 144 :=
  rows_join (l:=128) (m:=136) (u:=144) blockA037W006I128B128T136 blockA037W006I128B136T144
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I160Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I160 : Rows grid tA037W006 37 6 160 161 :=
  rows_single (checked_row grid tA037W006 37 6 160 ⟨1310720000,⟨-926860000,-856060000⟩,⟨926740000,992540000⟩,⟨148311000,176694000⟩,⟨-68508000,-45087300⟩,⟨-190122000,-165850200⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I160Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I161Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩,⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I161 : Rows grid tA037W006 37 6 161 162 :=
  rows_single (checked_row grid tA037W006 37 6 161 ⟨1310720000,⟨-856180000,-780720000⟩,⟨992420000,1052840000⟩,⟨143399700,172251000⟩,⟨-73011000,-49275000⟩,⟨-188835000,-164286900⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I161Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I162Parts : Array SexticBands.Piece := #[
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
    ⟨36044800,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I162 : Rows grid tA037W006 37 6 162 163 :=
  rows_single (checked_row grid tA037W006 37 6 162 ⟨1310720000,⟨-780840000,-701160000⟩,⟨1052720000,1107420000⟩,⟨138140100,167391000⟩,⟨-77469000,-53430300⟩,⟨-187434000,-162626400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I162Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I163Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I163 : Rows grid tA037W006 37 6 163 164 :=
  rows_single (checked_row grid tA037W006 37 6 163 ⟨1310720000,⟨-701280000,-617800000⟩,⟨1107300000,1156000000⟩,⟨132548400,162129000⟩,⟨-81882000,-57553200⟩,⟨-185922000,-160866000⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I163Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I164Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,6⟩,false,0⟩,⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I164 : Rows grid tA037W006 37 6 164 165 :=
  rows_single (checked_row grid tA037W006 37 6 164 ⟨1310720000,⟨-617920000,-531080000⟩,⟨1155880000,1198320000⟩,⟨126638100,156474000⟩,⟨-86244000,-61641000⟩,⟨-184296000,-159008400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I164Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I165Parts : Array SexticBands.Piece := #[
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
    ⟨39321600,[],[⟨⟨2,3⟩,false,0⟩,⟨⟨3,4⟩,false,0⟩,⟨⟨4,5⟩,false,0⟩,⟨⟨5,6⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I165 : Rows grid tA037W006 37 6 165 166 :=
  rows_single (checked_row grid tA037W006 37 6 165 ⟨1310720000,⟨-531200000,-441500000⟩,⟨1198200000,1234160000⟩,⟨120420000,150447000⟩,⟨-90552000,-65693700⟩,⟨-182559000,-157056300⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I165Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I166Parts : Array SexticBands.Piece := #[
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
private theorem rA037W006I166 : Rows grid tA037W006 37 6 166 167 :=
  rows_single (checked_row grid tA037W006 37 6 166 ⟨1310720000,⟨-441620000,-349520000⟩,⟨1234040000,1263300000⟩,⟨113915700,144054000⟩,⟨-94809000,-69705900⟩,⟨-180714000,-155009700⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I166Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I167Parts : Array SexticBands.Piece := #[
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
private theorem rA037W006I167 : Rows grid tA037W006 37 6 167 168 :=
  rows_single (checked_row grid tA037W006 37 6 167 ⟨1310720000,⟨-349640000,-255640000⟩,⟨1263180000,1285580000⟩,⟨107133300,137313000⟩,⟨-99006000,-73677600⟩,⟨-178758000,-152868600⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I167Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I168Parts : Array SexticBands.Piece := #[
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
private theorem rA037W006I168 : Rows grid tA037W006 37 6 168 169 :=
  rows_single (checked_row grid tA037W006 37 6 168 ⟨1310720000,⟨-255760000,-160380000⟩,⟨1285460000,1300920000⟩,⟨100094400,130245000⟩,⟨-103146000,-77603400⟩,⟨-176694000,-150635700⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I168Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I169Parts : Array SexticBands.Piece := #[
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
private theorem rA037W006I169 : Rows grid tA037W006 37 6 169 170 :=
  rows_single (checked_row grid tA037W006 37 6 169 ⟨1310720000,⟨-160500000,-64240000⟩,⟨1300800000,1309200000⟩,⟨92815200,122859000⟩,⟨-107223000,-81480600⟩,⟨-174525000,-148311000⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I169Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I170Parts : Array SexticBands.Piece := #[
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
private theorem rA037W006I170 : Rows grid tA037W006 37 6 170 171 :=
  rows_single (checked_row grid tA037W006 37 6 170 ⟨1310720000,⟨-64360000,32220000⟩,⟨1309080000,1310720000⟩,⟨85311900,115179000⟩,⟨-111234000,-85311900⟩,⟨-172251000,-145899900⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I170Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I171Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,2⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I171 : Rows grid tA037W006 37 6 171 172 :=
  rows_single (checked_row grid tA037W006 37 6 171 ⟨1310720000,⟨32100000,128520000⟩,⟨1304340000,1310380000⟩,⟨77603400,107223000⟩,⟨-115179000,-89089200⟩,⟨-169872000,-143399700⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I171Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I172Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,3⟩,true,0⟩,⟨⟨3,4⟩,true,0⟩,⟨⟨4,5⟩,true,0⟩,⟨⟨5,6⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,7⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,8⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I172 : Rows grid tA037W006 37 6 172 173 :=
  rows_single (checked_row grid tA037W006 37 6 172 ⟨1310720000,⟨128400000,224140000⟩,⟨1291360000,1304460000⟩,⟨69705900,99006000⟩,⟨-119055000,-92815200⟩,⟨-167391000,-140810400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I172Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I173Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,3⟩,true,0⟩,⟨⟨3,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,9⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,10⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I173 : Rows grid tA037W006 37 6 173 174 :=
  rows_single (checked_row grid tA037W006 37 6 173 ⟨1310720000,⟨224020000,318520000⟩,⟨1271360000,1291480000⟩,⟨61641000,90552000⟩,⟨-122859000,-96484500⟩,⟨-164808000,-138140100⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I173Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I174Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,10⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,11⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,12⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I174 : Rows grid tA037W006 37 6 174 175 :=
  rows_single (checked_row grid tA037W006 37 6 174 ⟨1310720000,⟨318400000,411200000⟩,⟨1244500000,1271480000⟩,⟨53430300,81882000⟩,⟨-126591000,-100094400⟩,⟨-162129000,-135386100⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I174Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I175Parts : Array SexticBands.Piece := #[
    ⟨3276800,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,10⟩,true,0⟩],[⟨⟨0,5⟩,true,0⟩,⟨⟨5,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩]⟩,
    ⟨6553600,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,11⟩,true,0⟩,⟨⟨11,12⟩,true,0⟩]⟩,
    ⟨9830400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩,⟨⟨10,12⟩,true,0⟩]⟩,
    ⟨13107200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,12⟩,true,0⟩]⟩,
    ⟨16384000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,6⟩,true,0⟩,⟨⟨6,9⟩,true,0⟩,⟨⟨9,11⟩,true,0⟩,⟨⟨11,13⟩,true,0⟩]⟩,
    ⟨19660800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨22937600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩]⟩,
    ⟨26214400,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,8⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,true,0⟩,⟨⟨4,6⟩,true,0⟩,⟨⟨6,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩,⟨⟨5,7⟩,true,0⟩,⟨⟨7,8⟩,true,0⟩,⟨⟨8,9⟩,true,0⟩,⟨⟨9,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I175 : Rows grid tA037W006 37 6 175 176 :=
  rows_single (checked_row grid tA037W006 37 6 175 ⟨1310720000,⟨411080000,501640000⟩,⟨1210880000,1244620000⟩,⟨45087300,73011000⟩,⟨-130245000,-103644900⟩,⟨-159351000,-132548400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I175Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B160T162 : Rows grid tA037W006 37 6 160 162 :=
  rows_join (l:=160) (m:=161) (u:=162) rA037W006I160 rA037W006I161
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B162T164 : Rows grid tA037W006 37 6 162 164 :=
  rows_join (l:=162) (m:=163) (u:=164) rA037W006I162 rA037W006I163
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B164T166 : Rows grid tA037W006 37 6 164 166 :=
  rows_join (l:=164) (m:=165) (u:=166) rA037W006I164 rA037W006I165
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B166T168 : Rows grid tA037W006 37 6 166 168 :=
  rows_join (l:=166) (m:=167) (u:=168) rA037W006I166 rA037W006I167
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B168T170 : Rows grid tA037W006 37 6 168 170 :=
  rows_join (l:=168) (m:=169) (u:=170) rA037W006I168 rA037W006I169
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B170T172 : Rows grid tA037W006 37 6 170 172 :=
  rows_join (l:=170) (m:=171) (u:=172) rA037W006I170 rA037W006I171
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B172T174 : Rows grid tA037W006 37 6 172 174 :=
  rows_join (l:=172) (m:=173) (u:=174) rA037W006I172 rA037W006I173
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B174T176 : Rows grid tA037W006 37 6 174 176 :=
  rows_join (l:=174) (m:=175) (u:=176) rA037W006I174 rA037W006I175
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B160T164 : Rows grid tA037W006 37 6 160 164 :=
  rows_join (l:=160) (m:=162) (u:=164) blockA037W006I160B160T162 blockA037W006I160B162T164
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B164T168 : Rows grid tA037W006 37 6 164 168 :=
  rows_join (l:=164) (m:=166) (u:=168) blockA037W006I160B164T166 blockA037W006I160B166T168
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B168T172 : Rows grid tA037W006 37 6 168 172 :=
  rows_join (l:=168) (m:=170) (u:=172) blockA037W006I160B168T170 blockA037W006I160B170T172
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B172T176 : Rows grid tA037W006 37 6 172 176 :=
  rows_join (l:=172) (m:=174) (u:=176) blockA037W006I160B172T174 blockA037W006I160B174T176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B160T168 : Rows grid tA037W006 37 6 160 168 :=
  rows_join (l:=160) (m:=164) (u:=168) blockA037W006I160B160T164 blockA037W006I160B164T168
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I160B168T176 : Rows grid tA037W006 37 6 168 176 :=
  rows_join (l:=168) (m:=172) (u:=176) blockA037W006I160B168T172 blockA037W006I160B172T176
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA037W006I160 : Rows grid tA037W006 37 6 160 176 :=
  rows_join (l:=160) (m:=168) (u:=176) blockA037W006I160B160T168 blockA037W006I160B168T176
end EHP.Certificates.SexticProjectedPhase.F675_750
end
section
namespace EHP.Certificates.SexticProjectedPhase.F675_750
open EHP.Certificates.SexticPhase
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I192Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨6,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨2,12⟩,false,0⟩,⟨⟨12,17⟩,false,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,22⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨0,12⟩,false,0⟩,⟨⟨12,18⟩,true,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,24⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,13⟩,true,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,12⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I192 : Rows grid tA037W006 37 6 192 193 :=
  rows_single (checked_row grid tA037W006 37 6 192 ⟨1310720000,⟨1307100000,1310720000⟩,⟨-96480000,60000⟩,⟨-107223000,-77603400⟩,⟨-178758000,-152868600⟩,⟨-99006000,-73677600⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I192Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I193Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨8,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨4,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,19⟩,true,0⟩,⟨⟨19,20⟩,true,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨1,12⟩,false,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,19⟩,true,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,true,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,27⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,14⟩,true,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,true,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,11⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I193 : Rows grid tA037W006 37 6 193 194 :=
  rows_single (checked_row grid tA037W006 37 6 193 ⟨1310720000,⟨1296460000,1307220000⟩,⟨-192380000,-96360000⟩,⟨-115179000,-85311900⟩,⟨-180714000,-155009700⟩,⟨-94809000,-69705900⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I193Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I194Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩]⟩,
    ⟨13107200,[],[⟨⟨5,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨2,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,22⟩,true,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨19660800,[⟨⟨0,1⟩,false,16384000⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,true,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,true,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,true,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,true,0⟩,⟨⟨25,27⟩,true,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,10⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I194 : Rows grid tA037W006 37 6 194 195 :=
  rows_single (checked_row grid tA037W006 37 6 194 ⟨1310720000,⟨1278800000,1296580000⟩,⟨-287240000,-192260000⟩,⟨-122859000,-92815200⟩,⟨-182559000,-157056300⟩,⟨-90552000,-65693700⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I194Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I195Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨7,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨3,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨0,6⟩,false,0⟩,⟨⟨6,12⟩,true,0⟩,⟨⟨12,18⟩,false,0⟩,⟨⟨18,21⟩,true,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,true,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,true,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,true,0⟩,⟨⟨26,28⟩,true,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,15⟩,true,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,true,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,9⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I195 : Rows grid tA037W006 37 6 195 196 :=
  rows_single (checked_row grid tA037W006 37 6 195 ⟨1310720000,⟨1254220000,1278920000⟩,⟨-380540000,-287120000⟩,⟨-130245000,-100094400⟩,⟨-184296000,-159008400⟩,⟨-86244000,-61641000⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I195Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I196Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨16384000,[],[⟨⟨5,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨2,7⟩,false,0⟩,⟨⟨7,13⟩,false,0⟩,⟨⟨13,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩]⟩,
    ⟨22937600,[⟨⟨0,1⟩,false,19660800⟩],[⟨⟨0,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,true,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,true,0⟩,⟨⟨23,27⟩,true,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,16⟩,true,0⟩,⟨⟨16,24⟩,true,0⟩,⟨⟨24,28⟩,true,0⟩,⟨⟨28,30⟩,true,0⟩,⟨⟨30,31⟩,true,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,8⟩,true,0⟩],[⟨⟨0,17⟩,true,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,true,0⟩,⟨⟨29,31⟩,true,0⟩,⟨⟨31,32⟩,true,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I196 : Rows grid tA037W006 37 6 196 197 :=
  rows_single (checked_row grid tA037W006 37 6 196 ⟨1310720000,⟨1222820000,1254340000⟩,⟨-471780000,-380420000⟩,⟨-137313000,-107133300⟩,⟨-185922000,-160866000⟩,⟨-81882000,-57553200⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I196Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I197Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,13⟩,false,0⟩,⟨⟨13,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨3,8⟩,false,0⟩,⟨⟨8,13⟩,false,0⟩,⟨⟨13,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,3⟩,true,0⟩,⟨⟨3,6⟩,true,0⟩,⟨⟨6,13⟩,false,0⟩,⟨⟨13,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨26214400,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,7⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,true,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I197 : Rows grid tA037W006 37 6 197 198 :=
  rows_single (checked_row grid tA037W006 37 6 197 ⟨1310720000,⟨1184800000,1222940000⟩,⟨-560460000,-471660000⟩,⟨-144054000,-113915700⟩,⟨-187434000,-162626400⟩,⟨-77469000,-53430300⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I197Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I198Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨9,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨5,9⟩,false,0⟩,⟨⟨9,14⟩,false,0⟩,⟨⟨14,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨2,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,3⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,6⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I198 : Rows grid tA037W006 37 6 198 199 :=
  rows_single (checked_row grid tA037W006 37 6 198 ⟨1310720000,⟨1140380000,1184920000⟩,⟨-646100000,-560340000⟩,⟨-150447000,-120420000⟩,⟨-188835000,-164286900⟩,⟨-73011000,-49275000⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I198Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I199Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩]⟩,
    ⟨19660800,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,14⟩,false,0⟩,⟨⟨14,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨3,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨1,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨29491200,[⟨⟨0,1⟩,false,26214400⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,2⟩,true,0⟩],[⟨⟨0,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,4⟩,false,32768000⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,5⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I199 : Rows grid tA037W006 37 6 199 200 :=
  rows_single (checked_row grid tA037W006 37 6 199 ⟨1310720000,⟨1089760000,1140500000⟩,⟨-728240000,-645980000⟩,⟨-156474000,-126638100⟩,⟨-190122000,-165850200⟩,⟨-68508000,-45087300⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I199Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I200Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨5,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨2,5⟩,false,0⟩,⟨⟨5,8⟩,false,0⟩,⟨⟨8,14⟩,false,0⟩,⟨⟨14,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,14⟩,false,0⟩,⟨⟨14,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩]⟩,
    ⟨32768000,[⟨⟨0,1⟩,true,0⟩],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,3⟩,false,32768000⟩],[⟨⟨0,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,4⟩,true,0⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I200 : Rows grid tA037W006 37 6 200 201 :=
  rows_single (checked_row grid tA037W006 37 6 200 ⟨1310720000,⟨1033240000,1089880000⟩,⟨-806440000,-728120000⟩,⟨-162129000,-132548400⟩,⟨-191295000,-167313600⟩,⟨-63966000,-40875300⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I200Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I201Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩]⟩,
    ⟨22937600,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,8⟩,false,0⟩,⟨⟨8,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨4,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨1,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨0,7⟩,false,0⟩,⟨⟨7,15⟩,false,0⟩,⟨⟨15,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,2⟩,false,32768000⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,3⟩,false,36044800⟩],[⟨⟨0,17⟩,false,0⟩,⟨⟨17,25⟩,false,0⟩,⟨⟨25,29⟩,false,0⟩,⟨⟨29,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩,⟨⟨33,34⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I201 : Rows grid tA037W006 37 6 201 202 :=
  rows_single (checked_row grid tA037W006 37 6 201 ⟨1310720000,⟨971100000,1033360000⟩,⟨-880280000,-806320000⟩,⟨-167391000,-138140100⟩,⟨-192354000,-168674400⟩,⟨-59385000,-36639000⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I201Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I202Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨5,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,15⟩,false,0⟩,⟨⟨15,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨3,6⟩,false,0⟩,⟨⟨6,9⟩,false,0⟩,⟨⟨9,15⟩,false,0⟩,⟨⟨15,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨1,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,15⟩,false,0⟩,⟨⟨15,22⟩,false,0⟩,⟨⟨22,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨36044800,[⟨⟨0,1⟩,false,32768000⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,2⟩,false,36044800⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I202 : Rows grid tA037W006 37 6 202 203 :=
  rows_single (checked_row grid tA037W006 37 6 202 ⟨1310720000,⟨903720000,971220000⟩,⟨-949340000,-880160000⟩,⟨-172251000,-143399700⟩,⟨-193293000,-169935300⟩,⟨-54768000,-32378400⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I202Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I203Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩]⟩,
    ⟨26214400,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,11⟩,false,0⟩,⟨⟨11,13⟩,false,0⟩,⟨⟨13,16⟩,false,0⟩,⟨⟨16,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨4,5⟩,false,0⟩,⟨⟨5,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,16⟩,false,0⟩,⟨⟨16,19⟩,false,0⟩,⟨⟨19,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨2,5⟩,false,0⟩,⟨⟨5,9⟩,false,0⟩,⟨⟨9,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨0,1⟩,false,0⟩,⟨⟨1,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩,
    ⟨39321600,[⟨⟨0,1⟩,false,36044800⟩],[⟨⟨0,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I203 : Rows grid tA037W006 37 6 203 204 :=
  rows_single (checked_row grid tA037W006 37 6 203 ⟨1310720000,⟨831440000,903840000⟩,⟨-1013260000,-949220000⟩,⟨-176694000,-148311000⟩,⟨-194118000,-171093600⟩,⟨-50115000,-28098900⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I203Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I204Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨6,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,16⟩,false,0⟩,⟨⟨16,22⟩,false,0⟩,⟨⟨22,25⟩,false,0⟩,⟨⟨25,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨2,5⟩,false,0⟩,⟨⟨5,9⟩,false,0⟩,⟨⟨9,16⟩,false,0⟩,⟨⟨16,23⟩,false,0⟩,⟨⟨23,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨0,2⟩,false,0⟩,⟨⟨2,4⟩,false,0⟩,⟨⟨4,8⟩,false,0⟩,⟨⟨8,16⟩,false,0⟩,⟨⟨16,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩,⟨⟨32,33⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I204 : Rows grid tA037W006 37 6 204 205 :=
  rows_single (checked_row grid tA037W006 37 6 204 ⟨1310720000,⟨754660000,831560000⟩,⟨-1071680000,-1013140000⟩,⟨-180714000,-152868600⟩,⟨-194826000,-172149300⟩,⟨-45435000,-23803200⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I204Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I205Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[⟨⟨12,13⟩,false,0⟩,⟨⟨13,14⟩,false,0⟩,⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩]⟩,
    ⟨29491200,[],[⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,10⟩,false,0⟩,⟨⟨10,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨2,5⟩,false,0⟩,⟨⟨5,9⟩,false,0⟩,⟨⟨9,17⟩,false,0⟩,⟨⟨17,24⟩,false,0⟩,⟨⟨24,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I205 : Rows grid tA037W006 37 6 205 206 :=
  rows_single (checked_row grid tA037W006 37 6 205 ⟨1310720000,⟨673780000,754780000⟩,⟨-1124300000,-1071560000⟩,⟨-184296000,-157056300⟩,⟨-195417000,-173102400⟩,⟨-40728000,-19494000⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I205Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I206Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨8,10⟩,false,0⟩,⟨⟨10,13⟩,false,0⟩,⟨⟨13,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨5,6⟩,false,0⟩,⟨⟨6,8⟩,false,0⟩,⟨⟨8,11⟩,false,0⟩,⟨⟨11,14⟩,false,0⟩,⟨⟨14,17⟩,false,0⟩,⟨⟨17,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,26⟩,false,0⟩,⟨⟨26,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨4,7⟩,false,0⟩,⟨⟨7,11⟩,false,0⟩,⟨⟨11,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,25⟩,false,0⟩,⟨⟨25,28⟩,false,0⟩,⟨⟨28,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩,⟨⟨31,32⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I206 : Rows grid tA037W006 37 6 206 207 :=
  rows_single (checked_row grid tA037W006 37 6 206 ⟨1310720000,⟨589240000,673900000⟩,⟨-1170820000,-1124180000⟩,⟨-187434000,-160866000⟩,⟨-195891000,-173947500⟩,⟨-35994000,-15171300⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I206Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private def rA037W006I207Parts : Array SexticBands.Piece := #[
    ⟨3276800,[],[]⟩,
    ⟨6553600,[],[]⟩,
    ⟨9830400,[],[]⟩,
    ⟨13107200,[],[]⟩,
    ⟨16384000,[],[]⟩,
    ⟨19660800,[],[]⟩,
    ⟨22937600,[],[]⟩,
    ⟨26214400,[],[]⟩,
    ⟨29491200,[],[⟨⟨14,15⟩,false,0⟩,⟨⟨15,16⟩,false,0⟩,⟨⟨16,17⟩,false,0⟩,⟨⟨17,18⟩,false,0⟩,⟨⟨18,19⟩,false,0⟩,⟨⟨19,20⟩,false,0⟩,⟨⟨20,21⟩,false,0⟩,⟨⟨21,22⟩,false,0⟩,⟨⟨22,23⟩,false,0⟩]⟩,
    ⟨32768000,[],[⟨⟨10,11⟩,false,0⟩,⟨⟨11,12⟩,false,0⟩,⟨⟨12,14⟩,false,0⟩,⟨⟨14,16⟩,false,0⟩,⟨⟨16,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,22⟩,false,0⟩,⟨⟨22,24⟩,false,0⟩,⟨⟨24,25⟩,false,0⟩,⟨⟨25,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩]⟩,
    ⟨36044800,[],[⟨⟨7,8⟩,false,0⟩,⟨⟨8,9⟩,false,0⟩,⟨⟨9,10⟩,false,0⟩,⟨⟨10,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,20⟩,false,0⟩,⟨⟨20,23⟩,false,0⟩,⟨⟨23,24⟩,false,0⟩,⟨⟨24,26⟩,false,0⟩,⟨⟨26,27⟩,false,0⟩,⟨⟨27,28⟩,false,0⟩,⟨⟨28,29⟩,false,0⟩]⟩,
    ⟨39321600,[],[⟨⟨6,7⟩,false,0⟩,⟨⟨7,9⟩,false,0⟩,⟨⟨9,12⟩,false,0⟩,⟨⟨12,15⟩,false,0⟩,⟨⟨15,18⟩,false,0⟩,⟨⟨18,21⟩,false,0⟩,⟨⟨21,24⟩,false,0⟩,⟨⟨24,27⟩,false,0⟩,⟨⟨27,29⟩,false,0⟩,⟨⟨29,30⟩,false,0⟩,⟨⟨30,31⟩,false,0⟩]⟩]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem rA037W006I207 : Rows grid tA037W006 37 6 207 208 :=
  rows_single (checked_row grid tA037W006 37 6 207 ⟨1310720000,⟨501520000,589360000⟩,⟨-1211000000,-1170700000⟩,⟨-190122000,-164286900⟩,⟨-196245000,-174690000⟩,⟨-31239000,-10840500⟩,⟨0,0⟩⟩
    (by rfl) rA037W006I207Parts (by decide +kernel))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B192T194 : Rows grid tA037W006 37 6 192 194 :=
  rows_join (l:=192) (m:=193) (u:=194) rA037W006I192 rA037W006I193
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B194T196 : Rows grid tA037W006 37 6 194 196 :=
  rows_join (l:=194) (m:=195) (u:=196) rA037W006I194 rA037W006I195
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B196T198 : Rows grid tA037W006 37 6 196 198 :=
  rows_join (l:=196) (m:=197) (u:=198) rA037W006I196 rA037W006I197
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B198T200 : Rows grid tA037W006 37 6 198 200 :=
  rows_join (l:=198) (m:=199) (u:=200) rA037W006I198 rA037W006I199
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B200T202 : Rows grid tA037W006 37 6 200 202 :=
  rows_join (l:=200) (m:=201) (u:=202) rA037W006I200 rA037W006I201
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B202T204 : Rows grid tA037W006 37 6 202 204 :=
  rows_join (l:=202) (m:=203) (u:=204) rA037W006I202 rA037W006I203
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B204T206 : Rows grid tA037W006 37 6 204 206 :=
  rows_join (l:=204) (m:=205) (u:=206) rA037W006I204 rA037W006I205
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B206T208 : Rows grid tA037W006 37 6 206 208 :=
  rows_join (l:=206) (m:=207) (u:=208) rA037W006I206 rA037W006I207
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B192T196 : Rows grid tA037W006 37 6 192 196 :=
  rows_join (l:=192) (m:=194) (u:=196) blockA037W006I192B192T194 blockA037W006I192B194T196
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B196T200 : Rows grid tA037W006 37 6 196 200 :=
  rows_join (l:=196) (m:=198) (u:=200) blockA037W006I192B196T198 blockA037W006I192B198T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B200T204 : Rows grid tA037W006 37 6 200 204 :=
  rows_join (l:=200) (m:=202) (u:=204) blockA037W006I192B200T202 blockA037W006I192B202T204
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B204T208 : Rows grid tA037W006 37 6 204 208 :=
  rows_join (l:=204) (m:=206) (u:=208) blockA037W006I192B204T206 blockA037W006I192B206T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B192T200 : Rows grid tA037W006 37 6 192 200 :=
  rows_join (l:=192) (m:=196) (u:=200) blockA037W006I192B192T196 blockA037W006I192B196T200
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
private theorem blockA037W006I192B200T208 : Rows grid tA037W006 37 6 200 208 :=
  rows_join (l:=200) (m:=204) (u:=208) blockA037W006I192B200T204 blockA037W006I192B204T208
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 60000 in
theorem blockA037W006I192 : Rows grid tA037W006 37 6 192 208 :=
  rows_join (l:=192) (m:=200) (u:=208) blockA037W006I192B192T200 blockA037W006I192B200T208
end EHP.Certificates.SexticProjectedPhase.F675_750
end
